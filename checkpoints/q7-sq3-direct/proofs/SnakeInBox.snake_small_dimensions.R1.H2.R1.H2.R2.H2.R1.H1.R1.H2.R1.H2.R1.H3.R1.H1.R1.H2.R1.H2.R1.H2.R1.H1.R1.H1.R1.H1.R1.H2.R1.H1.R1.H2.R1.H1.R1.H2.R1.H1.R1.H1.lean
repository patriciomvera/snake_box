import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 2348867587)))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 40133315338247) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 110512261111943) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 113810124955783)) (.fork (leaf 120294539230241169366663302) (.fork (leaf 1187857) (leaf 44531361898509)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 125905692565637)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))) (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 24741897609229) (.fork (leaf 33538124898317) (leaf 33538124849165)))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 25841409253391) (leaf 34637770743823)))) (.fork (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751766697)))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607913)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (.fork (leaf 134702859460773) (leaf 134702322458773)))))) (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 101717107859607) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 136902151184565)) (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805)))) (.fork (.fork (leaf 55530236715013) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 1630279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 127007083520135)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319)))) (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933703852101)))))) (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 120410416455883) (.fork (leaf 113813212455051) (leaf 138430640403998419151503498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 121509793849541) (leaf 121509793849485))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 131405532717199)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 44535523123217)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 132506252353741) (.fork (leaf 132506252353737) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 64327135158341)) (.fork (leaf 64327403610181) (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804250415303) (leaf 135804250415255)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 142662397308512430324252824)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 52232641437727)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579599)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212113)) (.fork (leaf 123710025212065) (.fork (leaf 123710025179297) (leaf 123709890961569)))))) (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523))) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))) (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100627510491568734376) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 61029808201775))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 140203907735759)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192074417)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (leaf 136905641238745)) (.fork (leaf 136905641107641) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615675)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)))) (.fork (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304224686273))) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4276487) (leaf 4309255)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4227345) (leaf 4260113)))))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4260137))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4325719) (.fork (leaf 4243805) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4276583)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4292989)))) (.fork (.fork (leaf 4260223) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4465183) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4497955) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077))) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4456863) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4506061) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4407791)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4489711)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))))) (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214951990) (leaf 483339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825064971))))) (.fork (.fork (.fork (leaf 13825564750) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))))) (.fork (.fork (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825064995))))) (.fork (.fork (.fork (leaf 13825761358) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))) (.fork (leaf 113260972589096) (.fork (leaf 11275034664) (leaf 14698217512))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272)))) (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396)))) (.fork (.fork (leaf 113261241024556) (leaf 11543470124)) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 131952938975276)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (leaf 11677425710)) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 113261375242286)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092)))) (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 12214558774) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 745539) (leaf 1794115)))) (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))))) (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 16107044931) (leaf 16107724912)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 123158993305676)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 16309420144)))) (.fork (.fork (leaf 136355548954736) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffc0ffe07ff93e74affacbd603f881fc81fcc8fe703fa01cb00e5a0e9e074f81db00eda0f7b03df01f381f3c0fcf03f457dd83ff03ff8afec57f143b101ef9af021f0a0ffc0ffe03b501fa1af021fb20ffc0ffe07ff93e74afb607f103f903f991fce07f4039601cb41d3c0e9f03b601db41ef607ce07cf03f3c1f6ec1d30feb5784021a95f511ffe07666bc021626be741ff81ffe54a22b5223eed163f5e02080085b543ff03ffc9f3a0936049b81270093a07150717039bc0e72076103b101d900ecc876903b503b780ee2840203bb215d80b204e350767a15c4af34579b03ad214280be804e52bd48623c4dd33c5a0e048e06435b035b81b9c0dc6037501c400abc4f1117caa14480a522e0666ab09c6af2b0531024c8be7116bc14c03b6d0fff05038261957648cff434021a0509a20cc60332019980cda0670033a8229908e288b7110d07fe077383fdd086b528a0ffc577c476f152887f741ff89f3a576a449b038b80e72076203b201da80ee287766b70015d870e255a40edb018e514bebef60b6c8c7643ff15288ad488ff6039881cc81d4e075403b901f040f840fa607d383f5c0fd807f62b7015c510ae04bd1266a81f91ae7c84e00271027180f228f064285156750be405ee05cb21be10df486b6035c01c201c3e070d0637b5c553d9c16d50ffc224e10eb156f8ae5c84fe028501424141e0f0643d4a3d9943ae3b096b014c30ab9521ff80c52571b1ecd05b643ff031bd0e1086b6037c157001e0cd71a05cb217b8ab3a89c703c8b57b43cf427fdfa2c16d50ffc0b9702e03075c3cf42cde18dce1c4ab4807fe2b84213f80a140509050783c190f528f6644e3400482db231d90ffc06394637a17940bbc0b9642f903c19138c56f342970be090d8486c5435b035d81c3e0e1e2618a7b383ff15b95166e1bf2428c014680f528791428082518098a86814333019d4dc8431d9adc49636327b07fe2adf87e48200216d50ffc0ffe27ce95ad9126c0937024e012781c5c073903b101d900ed8877143bb215d8ab483871211c876d8311e38b7075d29ba431a6afbd435c0297c09ca06384c5e01d690c3c1918512d03afd13fc051d04c325c2c4f7c3ff8ad48d6a86a5101fc41fce072c039683a781d3e076d07bd81ef80f9d5a520ffc0ff607d301fdab4fc1ff81ffc4f9d03fe352883fac1ff81ffc569207f321cb00e5a0e9e074f81db41ef607be07cf03f3e0e9c16d90ffc54a2039881cc81d4e075403b901f040f840fa707eb81538ac0285e5063382e98acac84e00271027180f228f0642f702e590df086f9437d237d970e286b606b701ae00d724cd50363036980dc406e9037281bc01b0e0dcf0386837780abc2f8202bc0239918ecd63c42d6816940b4c06494487a32787a0a844508e8c1d482db231d90ffc563b0783217b8172c86f9437d237d970e28d6e035c01ae499aa06e5037801c341bbc07e442bc158f10b4a0649430c093183d4d0894200c16d90982562005cb21760177c562857c1236191b0e8d6e035c01bc00ddc07fe02bc01630571e42910fc907fe2adf81f9199aa18d3435c01bb80de30a4a0b6a85b6463b21ff80df086f9437d237d970e286b606b701ae00d724cd5037f01bc00e1a0dde03f2217d943ac55be02ec02ef80b80d60203d4a18600af042220c93050164d707fe2ae9157790ae04cd503f2357e5138d57060b6a87fe078321428ab6284e004e38893843ac079143cf3075eaf5c16d50bb005c042daa1630371c3f441fa5b00a57e7e854202e6014900a4c09ff810f07fe2aed03c190a1556f20ffc09c62ade213f80a120a0f03d4b00107b3414c00a6207fe2ad883c19138c07fe058f957180c72d5a4666ad5c283ff156e85f0455b203f22875843ae058c982d0cfe4d7f4c33aad20e1c6ad041b091b0e86c5435b01ae01aec0708037d55a2a66acc0a826082c7c99d4559d1c38956900c7286386acfabe090d8a8d76070f559983842bf0438543878ab3218e20c70cd464ca0d59983ff015c099aa55940fc905b6463b2313c0c4c3fa9172d040142db22278aaf0af8242d801b091b0e86c4435b01ae00d7206bc036681ba40e1006fa0374018e50c70855e062782e590baa05d604cb21335991e159211cc85b6463b3545caaa80b966aab018e50e108709438521ad81adc06b8036101bb41bbe0e17038801bd8aab08c860312955650b3805ad02bc0243d0a4416ce42f0058482d285b2863b3530c324c18480b19554a0b6c85c1a9e505b542db21ff8172c85d82a99154d50c94061803d4a140811761b9046732339d371cd4b7033083318149c0698035081a301a6c0d3e0276a2bbc0b8085d295930c764324b51f470bc23990b6c8c764643018940c7087084384a1c291c2c86b606b701ae00d7206c20383036fc0dec0d9f030eb2f9c0b64859c0487a148814ccad712d9d06f8437d21ad80d700da6037a01c201b0e070d031ca18e10c2408e6463b21ff80c4c06290324a3d99166e061804ff816c90f529b9042d3022ec19ce9b8e4487a331809c40a4e034601e4509da84a27a0b07fe05cb952f40b1854d84309018640f528502045d86e4119cc8ce74dc721984198c04e2052701a6019f4068c069b013b515de04a8453b8afb8200a31d90c7287084384a1c290d6c0d6e035c01b080dc806ed06ef8385c0e2006f602bc1530c0c92862602d2c225847322cdc0b64865042d3028d8487c1500162c07fe2a5b87fa5149f52b619cc86754330819980cc00d2e069781a840d2a2fc5a9572b99602a079e8200216d50ae2054002a8a2a9d7e960a7729a985c087ff93e74a59c84c102729506d0ae00576057381f681f6c07dc07dd01f781f7c0726072701d200e920ece03dc81ee81f1e07c807dfa1f650a1405f4058f816d9a88e85c11d8e088aca89a1ba72a3da1ad80e10ed3218ec86b503610377c1c2e2f820324a6e38459687094385235b80d7006ca0388036fc1c0e402a428e15164181c840142db22efc0bc205e01d5581331a7168416430c021580ca085ad161f0fff0268830390bfc19d543cc2337908980661068303438133c26fa0c4a0602031c21c290d700e07181d05b6463b350bd0e048e07438221ad80d7006b9036101be01c2e070a03700be08172c8639431c230bc0c928caf1c5ca2999149cbc4a374e21d602daa3ffc181cd42645cb817010a834d420b6c8c7645cb262990df086b8035b01c040e100638432b0604847323ffc9f3a53572a061500110ec0485024301c501c9c8e5f039801cd4a6d639ba11cc8fff27ce8229c120e0484071381d250ea40ea6075794dac3acc3ffc9f3a53f429f02391c0e8c07b803e421f340fa20fae29b587d882db231d91ffe4f9d02e402fbc17ee0c8f0324039780ea207d002e203ee90ff4cbde694f814280be84cd6718f08e6463b33e74a6c6d380448702858143c0510028881c801d0c0ec707b783de80f8007c403e2812040c880f8e4285017d07322538629881182c30c607894befb4e4d0c14840142db21c091c0c8e07435b035b80d7006b506eb81be00db006ea06cf01c28172c8639698909e940baa061203d122659099a8502042b8163011761b90420b2339919ce88370330833180aca8698069b016640b5c159e457d217f820aad33f15df0f7742b886e380c148e07435c01c28a71218e275560967132d062903d6a27fdf9fd4e081eeebab113068638860301690ae8c31d99f3a5376432303fed0a1405f40c46a1c290d713252a6e45370439c01d3267e41c580e5533f29f3a536a476b83b7c1ddc85f461a34f9d29b2a17d0204487f070e34cfc4c474d2f87ff81f681f6c07dc03ef03ef80e4c0748076701ee40f740f8f3baf0fff27ce81624a69e7faa0bb2040942250acfa02a0798a7ce8eab011cccf9d29a2212141cbe0730039a839b90b21159a9f3a5341458f87faa7ce93f0a983c16d50b6c8702470321ad81adc06f8036c02e59172e531203d12140811760a260ff4a339919ce8674433aa1984198c06640333019800cd20cee068701a840d60067a0342835380ce006950c1501701150c53150553229dc9660ccb60b6a85da0c23992c830c812b4278c16d9311e8702470321ad81adc06f806d38e3cc5cb53e74a5fc88a7071381d481d5e075942fa01641c7ad3e7457b24f9d297193f049f3a52e4058f83ebc0f8c0fdf03ec03fec1ff40eee25f13089c0b6acf9d22aea15c4449c21d602f28b95c2e3415529f3aa73609c204e2071b81e709f3a52da42c8017d41ff6e8369f3a07a042db231d90a1405f41c7aa3078183e0f26463726914c47c3ffc9f3a4fbf295ba1380138c0e7603c083c1c0f040eff073b81e101df68eb6038c03be81dee071903be03bd80aec4af998f905b6463b23ffc9f3a529045f782fdc191e0648072f01cc00ea20ea607bf81f400ff00fba43fd21e090aec529f058f94a64a53a3f1e0a6210875f052eeb03c8213909a4c1822997c188965ef21e750bca04e403c82281c667345d2080285b647ff93e74a4888415049f012800e2c0e2f039c01ce81d8c0ec703b283b391dae0edf03ba01dd4171c0eee475b215d8140e0b1f211c94948311e31e743ae214c414be18d3475da1ae00e140639431c21848a4b0993d437a21ad81c2e0c764314818980ec08649425a818601d7c89460513022ecc68d35190c4c06f4435b037fc0c08181a0bca0be729270fd283b453e74a494853102c64c2da615131940eb8858c075dacce68b9c16d918ec8fff27ce94881182c0c1e060f81918191c0e67039a81d581d5e0f8703ea83fbc1f7c8ffb43c2215d8140e0b1f2914214c05f048c6f4c4286c2a910b31bc18de8509050783d5980081ed27e941f9a1ffe521207db01f700fbc0726072701d200e9207b903dd03e3c0f90225b1df70400423933e740aec4fea28f2a203c114e0455022b01c501d0c074603a601d400eaa0758473b2e1c484721db6073dae2dc31a686b80385147980c708639430f062f03230a25a03a02147413fc04b5027c21a350d1c86610663033f80d44ec2614beb8460b6c8c7667ce946d514ce0e46039203a380f6c0f6f07cb83e7c0fa80faf43be2e1c48472516e0edb01f2563ce988f02988297c0f148f2e4c69a11300d70070a031c218e50c3c18bc0c8c213a40c32225a05cb21eb90c4a051d04ff012d40c92994c4c3da1990c9ac16d99f3a51a203c081e151e0e0eff073b81c601df40ef7038c83bd898f8b871211c814c414be1db69f4d4f9d28b881f180fe0073603ec039b80eb20f8e03fc83fe870e242390503945ed0bca104b28c78fd287e753e740b18518942989332d180f168a9f3a193d437aa1e811adc333928b981c4037200f2747aba1390145c4dcc98574f9d0c4783c9d0f40ab931ddf131e00b180471684a047082a71453c0b1944ea9f3a5168211c8e1c43b6c505f63cf08e642db231d90b2c0b2e02cc023f809044d2f437a21bd51bdc86b606b701ae41afc0dd7037c01af80dd407040edb0623c9fdc394a172d0876071381c801c8e072a0397039982fc8c2391c38833790ce08a070edb019840cc8188f035081a000e34bbb81c6f0472431d33e74a2288a160286014340a1c0721074383db80f780f7e211c8e1c4a0c81db607bb2dfc50f2a8531052f8113031a686b80385018e50c7098bc030f0646144b407ac44ff012d413de89ba54a88d1e82daa18e99f3a510042fc817e817ec0e5f03a901f000fa20fd6031e108e470e21db603ce2a8745f7ad05f1f8d04004200a11c911cc8fff28061438908220826024281cd0140e50ee03942893843ac05711e545037a833a76d90df086fa435b01ae00de8070d2835a14c48b608c078b6f5045686ea3ab80f8807d6a0c908e6463b34241143c0a1f0288014440e8807b805039429c0f2cb3390238a11c1118c50ca284a0621a85fc2f3c43aebd3a2673931e00f5a87894507818a4311eaccc09f90401684a01e25311e8702470321ad81adc06b506d381365135e887f022201288082c84c54212033f90d008661033212c550ce05fe20bca1db6437c21ad81b4c0796599c811c508e0d09403c4a1390135e84a20262a33f90cc2066006774c989f68aeef819fc9afe99310401447334154a0c888af022c02078140e506742f282f5c3b6c86f8437ca1be90d6c0d6e035c01bd00d980db60386941ad14ae0530039f225fc667209f70238a11c10e8284b50232011980988993f962b0c7642da22d9d166e42126fe28531052fcc0aa7ce908e470e21db61bf8a14c414ac0a5f0c69a64f598de06b8037a21ad81c2f318e080285b6463b229b814de05380747930019918053117c132fc80d8a908746bb0301e5e4d4104a05887d619ac87ca8200211c91ffe07c407bbabbac140e224e10eb015c4371c21d718c6a11c50aa88664020c819b80ce008a642448886a7e3140990bca1db65c38b305874b4dfc50a620a5f0272016d9140e5011074b01e310f32b8710c69aae4c777c06b80dc80ef350e1407a542ec0661c31cc87585dd6057118c6aaf4c3c3423990b6c8c7642cb02cb80b300e5703e683f7811fc04822697a1bd10dea8dee435b035b80d720d7e06eb81be00d7c06ea0382076d8311e078e67f702e597294eaca113c05614563a14f822353e740b123aac27ce8af640b6a863a67eba2de816f6064003970397c0ea407c003e8816e80c784bf50f034f9d27ea22c7c73753e749fa28b1f0fb14f9d166293e749f824f9d160413e7495d44f9d27e202c7e7e041f95140efd2a9f3a4e35458f8f8e858f8736a6020fce87ff93e740b240729072b03a5c0e9a0ed607bd01f300fd207ea03f701f691fbe8576058f816d99f3a3871211c876d863ce8531052f8634d0d70070a031ca18e131781918430c8313c5cb411c90c7487fe07ff03ffc0c5c4f7642c902c9c0b2a0729072b03a5c0e9a0769076b03de81f2c07cc07e7a1fa40fd40fd743f681fb80fb48435065f815d89ef48589271a81f81595805716eb5387126a183bf9138d3016080085b543ff03ff81ffe4ef4449b024dc0938049d038a838b81cde073903b081d880ec8076643b501db10edc0ede03b8a3b981dce0807065f815d89e3c3871211c93d459ea62fbd48114f528272810d83ad53d14311e26e917dea13940eb4850404c3233f90cc20d0e05eb4f2382f2840880eb489c602820261919fc86804340a19840cc806660677034380d600670034803578301e4f23058b818c99e580ecf42b8cf01a761016d9327a86f4475d21ad8999a0eb765ccc81c827203ae990388896028f09ba82c4938d41d9e8571021a93c5d09c23aea0a0b3c4e0c128eba42ff23ad857f93c3875d416d9166e2b549da9044c0229233790ce086610332019c41a1c067404dd211c10a3a051e11ad098645eb033f90d0086814330819900ccc06b006af0603c18cc8c27429d05b5431d21ff81ffc0fff275c22de816f60bef02fc017e417ec064003970397c0ea00752076f81f000fa20fd603fb23fbc16de07f143ee210d4197e0576028293b4909c21e729c24c54797e54eba1c38908e49d942fbd427281e0517ad31420bca1022082581e0598a04ec326298fc6a75f2be09999686c246039086a615064f598baaa1c0de94e351fa50fc682daa18e90ffc0ffe07ff939d916fc0c16060b8183018fc0e66039a01d541d5c077403e201f581fbc07f802dc02dd81fec8fe743ef210d4197e0576273b814149d2084e5027203c1d1e7c879242c68100117ac4c2392b34e7c02002e1c463cecd4302f283c1d0b1c06314356235791abe866103330333c0cc00681033b05b8d990413160b124c1c673c02c79c7ac17955dac138479f411c90c7487fe07ff03ffc9b928a16050b814300a1c0e3f039081d081d0e0ec603db03db80f7287bc07bda3dfc0f828f87023a011d818ee0c7b065f815d8086a4e20271a1395109c0e8369c9e31e742c4938d49c603dda09ca04e4271703bd90f2a87884cbca19900d0c068806a781aa820908441271e8fb4519fc86619bf907fe07ff82f380bd2060105fd026ed098413560b1331f609fc05041d0b2139477b538b8163d14a2080084e5027203bd90f2a87884226065e50cc8068603440353c1374ab85209105e5058b9384598fa0f7642b89385509ca10225a918d49e65643bd9138c0504580b0b37844d38712646108e49a860ef644e3014109bf484e403caa1e217da2c84e467f219900cc2068603440353c209084410803212da487c31d99bd4852e17c121b090d8a86b606bb0387c1c3c4dcc0324a76201eec85711a938608a6f083dd90ae22152433201a200c1085fe1d09079582db264f598568795437aa2cdc1adc0608438802eec9b988b96428c01468174e07a143c421595909c8946043fc6b082db330c4991a1822080085b543ff03ff81ffe4d414533814d00a6a0e46039201d141d1c076507b783e3d1f2e07ce43e803e990faa08060202016e416ee0cbf02bb135f10b12043502a7014149b4237f142700139409c8077c43c522f5a6bb41794154c8d264693a1a550d2c8661066301998199e06b0067d019d41abc06820c07811c518cccd8a03be22718098acd769a8f102242f881be10df486b6035c01b880dd206f4070f8361c1b9e070d17c14bf09c38810d49a86077c44e3014126b2c2a991a4c8694434b32c410cc206640667833b819f60d0e0358019c00d2006820c07926f0b71c163817ac0aa646932349d0d288695434b32c410cc20cc6033201998199e0cee067d834380d600cfa033801a400cea0d5e03410603c08e296e34262a3199937804ea09530b6742da2169a695413942044c3460800847266982115008aa04350282811b919cc867643308333c0d4206b006af8603c305b31fa0a0b34ae11cc8c7642cb02cb82d8c163669042cdc0b3808e666178c76847321c090e08ccb3435b01ae666c4100108e487fe07ff03ffc99d68876043b810f01c4e071603900391c0e4c872a0396239780e628e67021a832fc0aec4cfa038c2139499f8cbf142b88114519bc86704330819900d4206b0035742019c38840897dec16d5138c0bd60bf2233790ce0c5464330819900d4206b0034001ab8301e4c85098941ff994b4bd11c389333a668c1a851a8c86a4433081990199e0ce6033c0333808e084714200211c908c80466962306c206f738bb8270879d83ff03ff80ae40ae61fcd4c92435c0361d7df52f802db532290ba932fe0b6c8c7642970be090d8486c5435b035d81c3e0e1e0324b30c43002182211cc87024382332cd0d6c06b905a781b081bdc090f57c1185e838121c110d6c06b90361037b85f042d9e0df086fa435b01ae00e04070d1f0d8608a198a60b50d428d464352219840cc80ccf0673019e0199c047142382100108e488b7045d393386c38be0a5edc35bc0dcc11ba97c30857041b843985dd8b968374a603a11bc1b080da02f820268130aa632c3199176e37c10b8104704238a213808301026162eda6a0acd2f36984431e75c38876d83c2c100143ae85ea05e781a850d448d4643522875a60ac23990e10870a435b01ae00d8406f605b3a16d1169e61d209c84011985705b6431ca62f05d4e191854ea198782db21e7109a04bb5078fa182117762ea74de6a1752008c15c4449c0b17989f04e4914305544553a15000a840400423923ffc14ee04094330219950cc206660336033780cf80cfe034d01a64098a8aef04532fd10110c84a9445f8245c185c2bea0d008664445b0b37269504b80b81090f4c3dcbd9a2d12301e303cba9c304436991b4e86b606b701b081c2e06f520332e57577d0e7703c203be81dee0719077f431a860b01cd01d5c077403eb12f343f2cb95d5c7c1984198c06640667833780d080d1f03530343c0d520cce929905a405b3a58e92c3c8c4f364d0b17921d056602b88893843accf2e18ec993d437a21bd50d6c0d6e06eb8385c0dd44bf21753908882c48a740979a3f1a166e1586979a393e0c748c7643090309c5f328b3721132194153b4157a11cc8c7642d4019688664243e979a3f3a97a616da17cc0bde172d05b6463b22fdc304423991b0ee3260c9286c242d296cb83ff032f8197e1ff2156ca84c716507fe07ff82bb80ae83eee958684e00272813925e443878324c16d50c74843525d922dec0b7c05f802fc82fd818fe0640039701d400f028a07078fa1e71976a8bd6539b484e644c8199244dc10010b6acb904204024dc0938076103b483b98100e05bc03ad2281c130c8cfe4340a1a090cc20666066781a440d60067506af01a5a5cc41478c0d411c1163e077645eb0603c90388c664232ca618239218e996dc8a170286014381c7e074203db03e1818ee0ef643c421e55140e3339023832df530a2b0220800c84e5f68a199019fc868603440353c0cc2104843300110408128449042709ba82daa18e9967e8b7e060b818300c7c0e6603aa816e016ec0f07479f21e4908008a0725a7011c5163e0ffa45eb022e8909c8631433201ab10ce00688034801aa80cc23c0938af040046732339d0ce886610663019900cc00cee068701aa00d0a0d4e033801a424a64100108e4cb354407811501cec873c473da281c572611c696628f96077f22c7e48752ca258dc1001112c051e0232826fd11bc89760d7f8ce68200210180e30871a471ba281c2fc88cde4338219840cc806a103403bb8a58703bbd0f140b1f0793a2f5a198c100108e4866006770f9a4204c3499743c1a5696140f2e257c02c7c3d052bcc080085b5657c12be5140e2b931ddf0ef3508e0847145b702f3c117447d45f13a231cd8042c7c3c2c14148662982d4350adf3cd65410010b6a8534029a82ddc0ef88a072574a2f58163e3ebe08e487fe0553234990d288695434b219840cc806660667833b81a1c06a8033801a400cea06820238a1315116e08f7444b0147808a084d204d382c7c137c852847d7a32dc300c11c91ffc0fff057da2bdd09142cda912c04350200216d594bc8408024e039bc0ec2076903b703b980804080702de129e122821143089d018255f3817f7080881c091c0c8704435b035b80d7206c206c78365c1b7406f806fd8385c0d7c0d8e037501c400dc04a8503bb214140b6c8c76457f81690890443f948dc219256d220599029102e5966b892f2062b81d790a104216746104014285128d4890411b85d150eadd0924041642890eaad5f50898e2d89075a44e302c7c0c748776428202f582dc68cfe4340a1a090cc20666066781a440d60067506af01a58301e0c6643192ef5c0a8a0aa6457b0471a5212138409c409c6252903bf81dec0781073b01c601ddec9b593f5079c058f0100108e4ca4824f72101808f2047a073345b08200211c9101e08ef023c01d562d8416d50c74c9ed250522de816f60c7f03a801e0522821143089d02c7e515423990b6c8c7645a782d38121e8649451b02999745e3b28172d07f94282818255f3817f7038121c110d6c06b903610363c0df00e170370016d918ec8aff02d2112082370c3f94324ada440b3238b605cb24bc81e9e84ad0284108582d7c265a080084726501127f5101e08ef023c01d564d4c100108e48406023c811ea4d5527bc1dfc0ef693ed452864f71156d0ef927c693e00b1e2294327b88ab68f078a93077c6113844ea294410010b6a84c124d8214d00a6a0e4603a281ed81f2c0f9f03ea02018080805b905bb9265c1f5e8504058f114a10bca0aa646932349d0d288695434b21984198c066403330333c19dc0cfb068701ac019f406700348035780d04180f0b71a13150c648c6664de030b8254d26dc0978981a428f01370af54188009ed14ae93248b3702d602d7c92190fce08e4c9a824cfa11e408f4072e073302c7a2d84100108e48454022a823bc08f0075003aa8eaf22d8526650bca0b1f058f114a117ac1fe691c6499542c8115622945252c921c0b1e930b06085f1101c091c0cc3f9435b035b816bc06c206c701b281b4e0710915f45284503926058ad30fee0800847242daa18e90ffc4964450b814300a1c0f86023b031ec0f1087955f68b24ad909c8cfe45b7012900cc80661034301aa80cc004d443008110456c50082080085b5431d316c1182e060c02dc02dd81ff48f3e43c9218c5909c86ac4332019840ce00678034301a200d200d4f0355019807dbcf0d20b6c8c76459b816b016be43f3424912430921c0b1e229431620210a84d0030421ad81c0c870443610385c1adc06b90324a369c0dc005220b6721778379a8b9723d68281c08e4863a43ff03ffc8b608a1702860143808e80c7703c421e55909cbed14332033f90d0c068806a78198417f4066003508135909aa844110c504019089226ea0c7486418fb5040142db231d9113c06084381238191c0e8704435b035b80d7006b9035a81b081b1e06d006eb81be01c2e0da706bd01b981bdc04d00324b1ef10a4416ce64720e3d591d00b965bce21074238010e2080285b644af82eb9d0cc48442db416d50c748c7642fc017e417ec0c7f03200281c914007f96450a18210e048e06438221ad81adc06b9035a81b081b1e06d006eb8385c1b1c06ca06d381c401bdc2f822457a2cdc0b5843f34324a13400a4447bc4b67212880c3c04c54340a19981abc06314854230b8157e0f4f451704d98473216d918ecc3f945a782d38121e86495e82a1464088a065042eb04745d19d227c78fc18b94e6d2268913686642427079ca428047283ce321390a3c089652a50c7642ff0301c180c488c630581925166e473f62e31db68239223990b6a85b6431d231d98f0c0649470ba1c310e1a870e470f2868d0d6c0d6e035c01ae41aec05e506d301b780dd206f4036401bb01ade06fa036901b14172c902202680be08172e0ba702ea010d48f7826e9237621670121e8492242422dec0b7c05f805fb031fc0c80072e03a803c7d0f02879c43fca1410909c8664033c088ba425c1001198e06806d1b0472433c01a18c97520f80eb4077c077f03c1c1dec0e76038c01e158879090a080085b5640e120750a680535072301d140f6c0f9603ea020180808078a47d7a3cb9154c8504069321a510d2c866103320333c0d601006434801a08301e05140262257a909b814a28f5b201e0800847242daa24dc0938049d038a839bc0ec20769075ba261d19fc8cff43308331819dc0685047ba11080a2813528ffe8736471ba1c690a0819634332019c0bf2411c90c7487fe07ff91f91142e050c028701d0818ee0788450381e550f8c99795f68a199019fc868603440353c0cc209bb45fd019800d42218a09ab0400423931f6d08a80455023c01d610a0837ae11bf47d847efa1411c58d0cc40f408f274503811c90c7487fe07ff8eef87da288f7467f233fd0d0085140330833180cc806600358019e80d0a0d4e0348060a880388528464b0bfa8200a23997a0a04d844d7a1110121e8529020b22d3c089a0b66424c22afc086015b6080085b5431d22dfc182e060c031f031f81ccc075507fd23cf90a080631435621ab50d5c8d5e4330833180cc806660330033b80d0a0d4e033801a400d0204c54262212d4096c0f674204afb78094a07925bd207aa82db21928166e4647239fa17948d202f8223791196c16cc86f4437aa1ad81adc06d0037c0369c0dd40710026802e5920440ba702ea04d297168056560088144810fe26e9238091d61757c3abd17d58b0a8086c075a077f039d80f0a877960e8a281a118410010b6ac74c239b224dc0938049d03ad23add09a889874c67068582daa18e90bf00bf6078fa1e050ff28f4f426b225180a0806854c6704c582db218298c36870261fca1ad815ac06f81c650b968239216d90bca469017c111bc88cb60b66437a21bd50d6c0d6e036801be01b4e0710026802e59204405d409a52e2d080220512137491c048e2647054477811e00eb08e76439e239f90a0918aa080085b5429a014d40ef8878a47d7a3d19154c8946028201a59098a8ccf0d0504726375211e408f5192a0b6a863a460b818300c1c0ffa4783a1ea90f24850404a30275d0c62868c466306ad8825a2abc0df086b6037481bd00ac28ad616cd08e642db222788cb6464d05b321bd10dea86b606b701b400df006be06d381ba80e2004d005cb24088172e0ba702ea04d2971680565600881448146c087f02232243d105c0492235d11b181dfd1aba8d5c87fe07ff81e351fbe87a644a30141032f2866403430353ce6dc11c90c74850e077b21e21140e07c643d0a251832f284d443320686a342b1aa90a0205041eaf07fe07ff91a640f408f275ddf0f89d19fc8cff434021984198c0664033001a141a9c0bfa8039469603ca318a83c3507a81e1cc21e0262225b8096cb0a60b6c86c246c3a1ad80d7006e9037d02e59174e14e0456b05618473216d9113c2f82232d82d990de886f5435b035b81b1e06d0037c01af81b4e06ea038801340172c90221c5a02e9c0ba8134a4b7ba1de10f0a877942b2b00440a520a36056b82818088cc2424487a20b80924049844630ccb4238423990b6c8b4f056b0243d146c4653219e8b9682db22e9c269485614388a1ae46eb41384138c43780ef10736471ba138631c416d91c2e870d470f2868d0d6c06b806bb01bd01c3e06fa036282e595f0429da2695461b42f2918a00e309bcd42820169029c02f820f28a14680a30071a438ea2518843c13160be21022437c21be90d6c06b806bd81b880dd206f403828387c1b0f0e6a0b6c860a57ce0ad500e048e0661fca1ad81adc0b4f056b037180dd407100bfa3151e11341c35434686b8037d1db68200a16d918ecc52842f2817d017be45c60edb224f809400eb6475da2718163e423922f9819255d4ec59d1c3d0b3722e821ad80d8406ed06ef8385c5f0442370c9ea634d0dea8def435c035b81aec0dc706d381c400dc2401103ae317543fce45c70238223180af0422642b50585827f0140413fc0ebe60ab8760837101ba40de80e1f22e382d990b62852e031a8650856b4226863b21be10df4b871435b01ae00c6a06f4070f8361c0e1a2f820324a2cdc53b4194208028c764209021d80e28452861bf9db68200b15248aa44567426082718086c45a24209021d80e280e6e629424204edb515818ad00eee03ac0281e2cdc35d80d8abe0a8b0e0f2742d211208210c0c76470b819250c10c3f961f9a14882d9c87a0430f0315c3fce07b54dc8194a884306d08473216d918ec86084381238191c0e8704435b035b80d7006b9036101b401c2e0da706ff037b88ad2448221fca420c890286494487a2afc0a442a5005f7217511e6c2d3e2a0515283045158510ec0714073721c650be914a28ab60609611ca2c7c0e6c07588a51455703c2a3ad8227276da0b6c85f402f6817c41ddd12160bca060962a711532294421d88a941cda0e280758458fc239831701692293c1754328433790ce08661033201ac00d5c7d9611cc85b6430421c091c0cc239435b035b816bc05ac0361036381b4e0dc603750243d7a0a8445028c8175023a24d6a0c74869003591776821ab7f18200a239918ecc4e50304a1c091c0c8e07438221ad81adc06b8035c81ad40d840d9703680375c0df00e1703890369c1bf4070606bd036781bdc10610841912088472c3f94487a19250a440cb6430f042a1157e0abe227ba41c4160c0c57056fa1134082c95d3215d04004239210d489ce89c6028202f5856c244eb1bf8a115008aa237e0e2c420f0262a128a24f439d80e30e3d60bca4488455d112088918448f2249042180800863a463b21b401c2e07120324a1944897888670433010d81cec07180204a1981198e8cce433081990199e06ac035901a90301e064257dc214000ef48521065b21878184e317a0b6cc4b742ef05b390a450ff20b6c8bee42ea018211c0cc3f946b702afc87e68da70291032d90c3c449e2198a39d9138c0504210785b8d09a00e7b426c025b889281cf20e3089c602821083c2dc684d0071ba136012dc071a4fb10b9ccbb5c16d9170e0b8e17dd0dfe435c0381c304442180df01022421ac484a240a4185210c375e22722e5a0e2c073888f10b3787f70c76623d018210e04c3f9435b02cdcb19c31d9190d11da0982446986354474211c8608830421c090e0886b6035c81b081bae0dee02b62e778160c5b3a098204e521a5b0de088c487b803e6c3348473231d988a485960597016601cae074e076b9114d0a602e1045b32408937921bd2867ee85a080285b661c410f4d127c093f025001ce81d8e040c040f82e1c6f3085e502d20239987fc847c024c910410b320b37885d0400423921414846042080238211c5117408b70204a23dd084a165d430ab560844f1108d0d6c06bc0366810e40a0a04ca457f8142025e43afa18ec8dd7037c0385c0c928c070291018212d9c8e064703a42a11adc06b8055f8369c1af40d9e026c43fa863b2227887f20b66437a21bd50d6c0d6e070b81af81b4e0dc6037501821180e06496008811189ad45df887e043f321fc8608a17bc242838121c110d6c06b90361037ba1f0c23990b381087121f08e6463b2301c87d48b3702ce184ba1f390f80113c425a0d788d7a435b01ae00d8406f617c10b66863b214c00a58050805b321bd10dea86b606b70385c0e0c071009a586498473231d987548a1e028801d1008fc04810322016902ba28c0621df8e83109fc050821d601e8925e48599867305e502f8840890df086b6036f01bd0876217df45b3213f80a100599098907a282980141472ca42080dc807a2827f02839cc3cde610be21022437c21be90d6c06b806bd81b880dd206f403828387c1b0e070d0842a100518ec889e060381925166e4226456b02d992106052e17c121941102e0a7e02b2a11192568f2e2080288e6463b21048090a04801bcc2c208204486f8437d21ad80d7006e90386841a618fc239918ec84e1027110d79165c0b4f02d603cbc0e380ebb1cc8823996f309022437c21be90d6c06b803748361c21248ad60563a1cf868441e1a1e5e0f36038e0e6446f308ebb039f040890df086fa4a6021ad80d700499037a042150e1a0b66459b90558473231d9866c433442cb02cb80b300e5703a703b5c0f9a433942f8840890df086b6037101ba61134e8310c14853021330f775cc8a5e59bcc21796198c28bc5334100108e4850521181082008e08471445d022dc0812884f0463823dd19dcb560433082bd81a4c2a9a080288e6443d021f8563c14683284e1c48472430f470ba38790d6c0d76037a01b145f0426ea30f74237212290be063ce988f0298814b409ca0eb60777a1de10a0a42fa459b86fc90c0cc25842db23018172c861a851b06065753c25882f2c2ec8200222780872050502c7013290a100a0e075f21d8185883aee080285b6444f10ae1127c093f02060207c1d6c84e502fa90ae51d768505216ba14c05f0486c2435b01af00d9a425a0800889e0c69a64f50d7006f546bd036781adc0da7021c816380994852c028402838847c8ebe43b0228980a3a41f44c07a1ac10d648661033203398198e3e35459941d50ed1040142db2412c2044426b4298829580a5a0a5f02720181431a687784777a1ae00db20dc7037701bc40a0a428c02da21bd10dea86b606b7037380d7c429602af02b1d0ac2842005d38a7e82db30a410bbc0bbe02bc016902c2416d9172cc2762123077982db231d9166e0649458b9082084f6077e4c9ea2d380de886b60b6721778172c85d405d3427a972ba7799cae811c50ef2845a09e904014473216d9113c05d405d302e9c09e88565441f01238223416d918ec860845dd82e59174c0ba7212c2301c0c928b3702b0a2b5829c02f820df92146084ae8a060ef341d50efd05b442b0a1bd10dea86b606b7037380e20055e456b0ba9d0ef09e515c5a014680ef28eef458bb95d8270013848480c79e1dde875c20450ebb081107788200a16d9127c04a004d7875c83812bea881041ba50dd486b606b701b080dea2f82203306604663a33390cc20664066781ab00d6406a4840105f571e542210803058442c3210c02a6c16942c241585158e842014fd0cfe4340a19840ccc06a1035803578301f07b2080288e64533228bc121e844d05ab90b0867f21a050cc20666035081ac01abd080219cc867643308333c0d4206b006afc2008c168603db4d4141483a286604663a33390cc20664066781ab00d6406a483ad0528468fa1a410cc20664035081ac00d5c0c6657d8063282002fb4532f29970067f219900cc20670034301a401a9e06b21f6f01980301e04094294211240a3ccfee0a830152162ebee2086a979614fc15920cbc0435839d0400443382198204c3ff8819085e505eb876d917be05f4037c21be50df48780435b035b80d7009c60364836981b5e06e9038101b301b6c0dcf038683ff8836684fe80110ffe20a63063914ac04e4079ba3c7983540a07820305b545b7025b8140e04005ddf0fb4519fc8cff434021984198c06640330019a40d0a0d4e033801a407dbc04094212011240a88042944bf823180c5227ee0b6a8ffe20ac22db8830c85700573101583f1418e918ec8ffe0503905940fc48f3744b70131119fc8cff434021984198c06640677034181a1c06b00342835380ce006900304217f8180e0649432501909147c402044ddafb784cf415980ae221d611270150443d6855e02a9219900a7406700453221fc5634281e0a8c239918ec86084603819250c3100961ffc414603f122b980b18f86a1ffc07b144ff103f0820241321e6f05b547ff015c443ac21eb42e0219900ce006781116a229935b00660443f83c790cc20cfe0262a1288512a136a0b6a8ffe028e812d409888cfe467fa1a010cc20cc603320198019dc0d06068701a840cd006701116817010fc48ae61f0d30341153e06084239231d91ffc05fe060390081137689bf4324a20b8129c099e444f8225809a20836447ba12c808b4045e07a7218600a3013d21ffc04e4079ba3c79777cfb4a0b6a8ffe05b7012e009888cfe467fa1a010cc20cc603320198019dc0d06068701a340d0a0d4e033801a40445a07e245731038109c80f37478f2147606cc3ff81e6e851d206c82678137685fe0c11040042daafb788040840945db0112409f484682bd50400423923ff808a488a6479ba225808925f9e1ffc4013427f0293c0a48052620162130409ca405142b802b980fc49b8e10eb0893880b44042427a8100511cc85b542db231d91ffc050207a7301b4172c85d803140ec7012f605c06048089694456407c438421c2575562551030101ad81adc0649435a81b080db40710030c019410b3c04164487a1481c98c16d51ffc05891fa5a150814ec055442e603cdd08980452466f2337d0cc20cc60330033ec0d0a0977203996088200a8969445607085d5581ad80d6a0dfb1d3804168200216d555aac02942a102e79346c3ff80df086b6038103cdd08980452466f2198419f60d2e06978bf1480bc85fe181d35444567a15040a8425de0b6a8ffe05cb817010a820f37422602ffc7dfe114a1ffc10110bfb901110c148e07435c01c2813fe07b1428103d390c32f5ae1ffc404104ff87b18200a3ff88028862804bd82659755604cc4305210590e048e07442b01ad80d700502036d01c281e9c89fa42770c6e87ff0281c3c04ec7053341001154e855442a12244828c0194114cc859e0290090f8200219801a1c183f081304004239257a911ee8449022101025128e26ba4f5e16da1ffc27f88021051a135f0ffe1fc081e017f503fd81fa403ff87ffc8a0f028481ec51e9c9b90433aaeb990ccc0bcf025c1fe482db218290e048e07435b01ae00d6a06f8038502e59172e3ff01f5622f3df7d41001080285b647ff016247c348bcf1f4fa17540a7c0c6e420b210900c5207b1425c0131119fc86814330819980cc006751c47040987ff014b414be04e4079ba3c7957262eeb1ddf01f8915cc3fc742c48f869179e096e1f6d3ed18239223990b6c8c765f9f02e597f5e060652a88301c0c928c2f031ca1c210e1286b606b701b080e20065042cf0243d0b18049255eb0c7643812381d0d6c06b8070bbea38617864982db23ff80bb005c11dd78fe6909c80f37478f2bbac777c07e245730fb4de2c43ff876383bd642b802b980fc4a1d618c6abbac43ae0664078f219c0445a88a643302303910fe06610703233f81adc04c546d38128826d43ff809ca050a1fa485fdc20223f4a03f12fcc5180c06094703a1ae00e143b4c42c48100108028ffe06030182522860702435b035f81bf6054a06278e9c00bc88416425a025ec105c0f3743d8a14747ea8040943302198419cc04714238222ddd744112408cc047046732582d0cc20492067b860d8a144ab342dac15c5fa2c3ff80ae00ae603f126e39f9fc1981198e866103320337944e41631ba8c31d91ffc06f8437d21ad80d7007080386818e10c7286260324a1861d0fc100511cc85b6430521c091c0c86b606b70365c0df006ea06f3837e8172cbf1504cb2133510ae0416429f020dc175e8565461782cf9091a049017cd04c08200210051ffc04a204ab812b8095a0f1e420b23d3908481b90445d8339919ce86610663019800cd004094220829dc41b433790cc20d2e06978bf14567c16d918ecbef510d189eb9f53c10011ffc04e4079ba3c7912dc3ed15ddf033f919fe86804330833180cc806600334834380d0a0d4e033801a407dbc3e7f08130472431d21ff81ffefa2a19fc86804330819900cc0066903383e749f5f0fb3c7c4e8947098b05b5467f233fd0d0086610663019900cc00d0e035081aa00cd006700348088b40b8084a478b9040050eba15400d4286a246a321a9143ac0661066301990199e0cde068f8343c0d520cce1e2e88a693d70ed480b6c8c7650d182e590c148e07435c01c280c7086394617a7b39f1583ff809888cfe467fa1a010d0286610663019900ccc06600334833b80d180670033a8f9a109c80f375f3a0f1e84a38110408a08896047ba1450135c84d445fd23258136e14a21ffc05440224857a90852851e0234026fd0f6285fe0314bbf582002f9b80812854402248f158af5411c908820450444b011c5116c23de08008401423923ff80c148702470321ad81adc06b506d381ba81bce0dfa1f2403c797c940baf5f25a12c0082c84240204a110408a084714238222d8124c23de1ffce87e1ffc0619743f04004200a3ff87c6204164212010257c683e3805d7af2c90c240619028903d3908c013b61ffc095e07a721170238c3ff8094404a57c53095f022202ebd7a0a056546178b3e87ff025b879bc2ebd0c323d3a08009981426221a91096ceefe1c2e870d435b01ae00e0406fa08258c0f9df38c76863b23ff80a9c3ca0078f213907a743d3b1ec3af7b07c0486a150eb019840fc48cfe0603813157a1405e510d18623d0c92851a796505b542db231d91ffc05c050eb82e5c098a8b96467f21a010df48661033201ae00cc0070d111681f89180e0649428d3cb88200211c911cc85b542db231d91ffc3dbc02e02875c172e04c545cb233f919fe8680437c21be90cc20cc6033201ad80d7006600334019c01b4c0d87036881c34445a07e24603819251e6e84d0028d064b409b2890f443f8124808a088f74224810250a7808be106d04004200a23990b6c8c7647ff01a850d48a1d603308333c0fc48cfe06670301c098a8986479ba179417ac04b4025b012d40fea840943d8a1978105c0a0f03052868c0e048e064324a1ad81adc051a035a81b080da006d5036d01be01b4e0416426802e59325a095e0487a273c11ae052013ef05b542db23ff87ad487024703af5910d6c06b8037c01c28172c8b9702ea017580b8086a14330833f8098a898645eb01fd50cbc0f37425a81ec5141e062918dd05b543042303d0cbc05e51e521bcd8200211c911cc85b542db23ff80e048e06435b035b80d8406f806d382e597a0a0b970487a1701092406a146a3a1a9111ee866103330333c19fc0d17068b033387a0c8986425b012d47964840944e701448145c0f4e422f09d682513d2f8200233b90cf0bbe543308199019fc0d4610eb85ce5085013120b6a85b65e818f4880b808b9705cb21be10d6c070203042303d0cbc6f36080088e647ff035190d48a1d603320333c199c3d065e85018210e04bcb2435b028b80a3206c207a72243d094a04920204a12d8bb7431d914bc0cbb065d3cda87ff0f37828c8111426d417f879e886a14351235190cc20cc60332033781a3e0d0f033c0341c0d64099e79dd05b542db21701172e28951e5c0b96863b23ff80d4286a24352287580cc20cc6066781f8919fc0d26035601a48199c0c07079baf35514bc0cbb0324a385d0e1c86b6035c9beb8200211c90c748ffe1e5801311096c38a60204a2a99105e04a502a2a11411e9c8896026e028b811eebcb203052f2e03b6c07f54c07818c9187e0528428b0642837c21be90d6c06b806d301b44de741c0937a4381a0c748c7642f281308434609bb4324a28f9122c87580ae221d7144f21528262a2e5c19fc982e0b81040042daa3ff8791284a404a3817010d4286a246a321a9143ac0661066301990199e0cde068f8343c0d520cce0204af02479bc3ff878dc04c550eba1a850d448d464352287580cc20cc603320333c19bc0d1f068781aa40cf00cce079ba100108e4bc090c5d210250a2804416b9105b5467f233fd0d0086610663019900cc00cee068701a840d500668033801a400b809ad878b9044178690400423923ff878223cde775e054e78ab08c708530ffe1df883c7977a8040042daa3ff877fa3c1442990297c1e6ebbbe1c9201fd5786684a404a3817010d4286a246a321a9143ac0661066301990199e0cde068f8343c0d520cce1e04840987ff0f090098a89864c5d212d0096a0a2603d8a3d390c50225a42f221c210d6c37ee0b6a8cfe467fa1a010cc20cc60332019801a1c06a10354019a00ce0069011168f04c2e04eed9deb4100108e4bc090204a11040a780836422822258117c23de0c7487fe025b05db90892051e0228226fd137489a60300a1948294416d91ffc05e21ded01fd50cbc3b52452f818e10e1486b807038606863b21390181e87024703a1ad80d700e1706cf0ef5519760cba0c9305b54677219e10cc20664067f034981a8c05c050eb8ae50262c3ff85cf8054a0fc50c3f25a917f71d8e3baa87ff0eedd09c80f37478f2ae4c777c047142382100108e485b5445d022dc359408f742e02875c118e04a40d8004c58c0204098677219e10cc20664067f0351843ae660676848c76465d832e80c928e17435b01c08607c3ff8180c07e25dad287590ebc18e91ffc054e1da10ed2c76a407f545eb0ed680c128702470321c110d6c0d6e035c81ad40d8406d006ef837ec1c2e0d8e06d381ba80dc025e503f12ede476fa864a02c70152876e0840147ff018b00bc8897e079ba1340082cb924078f2111026cc31d90c92bb2a452bbb5c8298014a876bc864a031d23ff80b1c054a1db401ec575cc37bf1d96011c10c8484660e4886b28200a23990c5805e444bf027d8082c8b0f5d19016a8487c31d90c9285a90315329a87ff030180fc48f3750eb015c408982b1043d70ffe1d83818291c0e86b803850313c31c43ff809fc050404ff014040fea87b147a72983512d43ff80b123b02430521c091c0e86b6035c037ec0de4070a1d96a13f80a0809fe028081fd50f628f4e4314018606374ec802c8c32dc0c4018ca14cc851c7555040144732243d0b3c3a320328210590c68c95a1ffc2b8f03f123019d8cc14480a58052e5f8f3b0807ff0313c0a940c6e42f22186009680f4e4dc8233990cea8661033301a840d0221d709890ffe02848283c1e9c87b15d731b90863b23ff8140e3af84301030180c9287e2470babbad6aac31d90c128702470321ad81adc06c2036801bb41bbe0dfb070b8369c0c9286511d6abadf82320119881c433990cea8661033301a840d0221d771450ffe03faa979417ac1f0b031501f892dc6854a025a05e487ff01894759e329a42d48ae3c3f14239918ec8ffe0294814880cb4090f479ba1340325a0f1e55c98bbac08e087e2446301529d18c10d038c410d03c0c16240b20075845038deb846f4239918ecaf9c0324adde05334bbac3f0c15c443ac224e12938313c7c742c7c3f845534200c3ff80c148702470321ad81adc06b506bf01b081b740dd706fd8385c1b1c0dc60375015384ff008e642db23ff874d807805d448243d125e092e058b89ddc0fc48c06056fa2f1dd38c100511cc8c7647ff011f074f606495d19010594bca07e246030c9590c58291a18ec8ffe032c81968195e3a70058b89ddc0fc494280ada09968200a12f80bc8842c099908e6463b23ff80a080bd61d268243d09103a5d0324abe680ca207b1479ba2c5dd144100508e48ffe02cf0e8c8082c84240b9ca19900ce00678047ba4d6910fe0450444b0f378239218e918ec8ffe0249014800a4407b1479ba1925096a064a0b71a33f90d0086610332033b80d600690047ba603c0c84852843100289cca54be78248c167992bc15e02c44e8ac200c10050b3c32570c7117c89d0d041688e00517426642f58096a16e3467f21a053e168661033301889d0e46e407a7419840ccc06b006af1f65825730c2820b24700151e156674228a1603de03dfdd06c11304df4e8310f880fde03fc0e3c9c7ac16d918ec854e1cd822e3c0b900bf702fe0323c0c9007d003f5017083112b8d00381238191c0e8704435b035b80d7006b9035a81b081bae0d8e06e301ba81b3c06e006f7023990a0a058e1ced214a473c0090f449781e7573bc04e112f28fc782ce0c95c849c239921060ade4497090f8473229997366090f42490e7180f0489c612f283f1d169e0ade45b32223c0b3233fb057f81e4125e40a2e0f510401457f8169816cc8599097901ea1145c07904271097941f8e856c454b01059095804cd441b81078563423990b38091e158f08e6463b2e53d143c0a1f028803b1c1ede07b807bd011f8090206441cc88e6410b12399c1ccc03bdd0a0ae5f60bb027771ccb83bdd0a08e3c61eee8c060304a57450e088b5e6f3d04e10f2d39504282816384bca0f775cc10e611180c30860c1307ad462308f552c24e5f471e23bde0b5c38f1077ba5745180c397203d1230b837208ce6433b21984199e06a103580357daabc100572ca84ad0305238191c0e8d6e035c01b0471ac8d9e0230a1070266c16d9172c86f8435b01b001b5e0705061b39528513030b83720b56006732339d0ce886610663019900cc09a162acc84ac09e3186314cd38f543e68e52d09c23cda0a0ae526180c459e11cc8c7642c70dfc50b2405960597016601dae0f97047f012084bca07e15c8601e391e6cb924077fa46e1180c392d0c150409446388f78200a25e80998885613f70401444f0381922a88d6e020501af80dd40446158f0bd60cb8065e50cc80670034301a200d2006b20c07811c90c749a5b03192319930348a47028f028f811ee95ea432121108136e84820b6c988f4381238190e0886b606b701ae41afc06d006eb81be01b4e06ea06f70158516cc852e02680459d135e8c0605d70b969bf8a16258f3c255c4d7c2c798f3c100108e4b7ae0238a11c108b408ba045b822ec118c07a25c6b235b81b6c0e060c4781e2532e01aca047ba60f808c808c703d6a102509f8861e2e3105b6436c01c1809e084f242eb0c36863b2323c0c90188957c127430381429e8bf841bd871762d9e11cc8702438221ad80d7206c20370037b871728b6742da224bcc3a416d10b3899f614cc85125db705315f390c76432d335a828c02cdcbe4c29e85cb411c90c748b260593816500e5207e903f6811d411dc0c7a713d040042daa10680ba4601e0b6a866003508df082e0416d57084861506170e1400b80983e1c46a12e009888cfe4340a19840ccc1680433a822e8238c100170c286610338834dc70da387d02622131509721006446b022e80834047055bb057c820021a050d0486660667819d40d2c04704238a235915ec084f154d06fa481fa1ae01b0ebe0a0b6a862102c0a23380b00900642ee022e8098884714340a199833ac10010b6a8ce6067f011c108e284c4445d02edc0bb804b90204a1989198c0672034e0160046b410010d4286a443308333c19cc0cfe0667011c108e288ba0204a2138325e131217ac382403d82e0ed0c4404b819fe37b19bdf8dec5706686610673033f808e089ee098905b5433001a840b80b7c2467fa1a05198c0666069b019d415f48470445d01198803413d4702237e70262a33f919fe86814330833180ccc0d56069b019d41abc0afa42382dec511742c870c4905b55c04219841a6e38034310816016f6285dc67f905b5467f01ab009888bb76f63040042daa19c41a1c37f01bd8a3199176e0bb60292813110d028666033a811c111ac842504df879a9bcc31e786af2357d0ccc0ccf0340819d809888470425c88d682daadf506fb605c042e902bdd0d348d364330833181aac06ad6fab06a1435121984198c06ac06ab81891bd8c16d56f9a05c04350ab2190cc208ba26cf05b542e90253815ee869a469b21984198c10064673823382384ded0200416d50b9ab00a080085b54356235790cc20666033001a840d0205c04c1f01311098a896f430b06304318a60ecc1f433990cecab6143308333c0d4206b006af860f8301ebed611cc850605170299909b28520684506b903700a6685a702a386a7e93e416cd05b6594c0cc906c5e85c605c7017600b822c350bfb8d9e06d120472431d231d96eec850c028701c841eec85711a918dddd0e048704435b01ae40d840e1706f7019250c04da460cb4da3a6a4e182618ecb76842708be750e048704435b01ae40d840e1706f7019250c04071c6d233765472b01cd1997411c90c74af9c1bac22c9c0b2a07ed03f0215c4163e0fdf56440cda02294dd210fca85711ba982c7c7fd41414371c04704238a100108e4b3d7445d02498118e20cd0813040142db231d96e1684fe02920dc480c928e174386296300d6c0d6e038101c140e100db60304a17f8177e372142b889794574a2aaa426622659083a0416421202c7c0f4089ff02260d51108a48977466f2198467dc141408028fce55d2831b90efc861d42662265913fe041d027703d7d082c885613f506020304adc286e1a0a070efd05710503aaaa858fb70782608be550a52abca0b6c8c765b4c819251c2e870c4386a1c394b1806b606b701ae00d7206de037101ba40e040dbb037801bb80dd006094c4781578177e05e01b7083f390f4085710dc708758449c33c442bc0db09372005081eaf05b55b6aa15c4427e223e10eb08938301e05c04c16815510ba0319a0f18879942bc0da900efcb6c24507014201ebe87a5428e8289837208ce6433a219840cc806b003481b848200a239909988996559e81288083a0a66420b229f80848085602c4216b0125e05624523221fc09ea36a9453b822e8106c847155ba86688200210252c888660444b109585eb065e53ec41fe70332011c50d6408ba0c0786b285f6a18ca0c040609438121c110d6c06b90361037b811ccaa5042d28148895041311098a84b604a384098473231d959f40c060304a1c090e0886b6035c81b081c2e0dee0324a2d382106090f42912a4f82002100511cc85b542db231d90a680535029b01c900f6c0f9604030be706c7e85660603018250e048e06438221ad81adc06b903610375c0df00e170389037e80e0c0dee0324a2d3816cc90830beb8243d0f5c849202910a75066ae8faf42f102f1821508500056fa2af8111e044d07972105909c210ae1a20877c823923ffc0f92857102a8a34991a4e86944330833180cc80cee0336834d80ce0361d57cf040042daa31d96be68a67029a014d40a6c072403b281ed81f2c07d404030868c2fee06495b0e21384797411c91ffe2bf442db2301c169c335c4304acca10c3c0702470321ad81adc06b506cb8375c0df00dfa038302e596bee0b1f0200a3ebd160c0c5715bd02b7d0f5c844d079721300082c93ed03be22f58ca54d7d40a0a3ebe189c09ff0f5d040142db231d96a728a6e0537814e00a72072507b701f300fac040d02080d5182fee0649470ba1c311c3c86b606b7035d80d7806e9037a01c081afe06ec037801b140c12988f17c1017f81e2c84e2058f81f61603007ca4797a1415ae3c5fe047bc100108e488e6444f0d6800b48043905b32420c0ada85990487a223c092a12f20249057982bd4b3fb02c423d1d08e28470433203be90c3c0508045b822e8198e0d4603528133111ee84094c16812d02e60884f177505b55ac621248169e056d4447857a967f6066406a301ab8305a358f0bb20d5590b80852556c717284623012e8bb5c11c911cc863a444f01138121e856d4244016700b400562443f8d5bc11ee8cef433c219e56ac08cc603320333c184e06b406a3035980c84afb40c07828f832ac1478112c0450466f219c10cc20664067b834380d421979024a226fd305a046a2e510cee433c219e50cc20664066781ab01a8c0d660c169baa824902d3c0ada888f04dfa57a91a1c8d0f433201984198c0cc7066b0337819de191d08a1353f1aa187ca822627bb858f81f614bca84e11e5f0c0705a7018250ad88702435b0dd78239218e918ecb4af447b0285c0a1c0721076303e1808e80476063b8868c2fee2f9c0324ad495604417f869621e560a0a35224270879582db218290e048e06438221ad81adc06b9035a8363c1b2e06d006e70375c0df00da70375037e81bdc0b9645cb8d3b969920ef64c288d3f5180e0b4e19ae22d9921508599055f82bfc25e407a144af23cd8200a15781eecb42102b88105942a485a503320cca10ce00522023601149111e12620f1087fe07ff8d3241dec98510cbca19900ce0068606a782fe809ac84d5443f81104094434d402af03dd9158c85710bb6814e8200c9ad20aa90c0705a70cd7116cc861e085421e55157c1a5b05d7a1848318cd2e161048b4e19ae2148816cc8599057f8315c160e12f2024c21e85089a050802568574c4cb4cd550a100aff02d281e8516cc859925e5044c13dd09be863b22c7c434884014473216d90ca2342d42b30301c169c06094381238191c0e8704435b035b80d7006b9035a81b081b1e0d9703680375c0df00d7706d3837e80e0c0d7a06cf037b820c2108317c10243d16cc849202910cd5d0c3c10a8455f82af868e4893e025003b580ee80eee4be323aed665e04d8028202f580eb89a5b173999798200a16d9113c0b9645cb82bfc18ae0b07024c2223c089a04d0020b2574c105c13ed021d0d0dc4dd2345543f683f7d0f348efe43d8264bc0a08194a59a11b909a2401e151ff407a04793a1ed5140e3342028e812d42bd49b900332194c8282816d5687c8b760783a3cf91ece8bd6025a85b8826241001686aab6105eb0cfec686c12dc0813095f09b115d41e1f33f603bca12c009b008474777a11682bcc11c6671633eb03f281ca00ed00fce57ce0d0080a0a34081a0f877e8222890f8222014f8563416d915fe05a519942124867ec07a5430521c091c0c8704435b035b80d7206d0037c0369c1bdc0b9645b32166437f633f90f190aff02d28cca1092433f619fb87a5827082718149e077e59aaa2bfd9cfc7f946af465e50cc857aa145c095e379d050866ab0472431d222ec25e4847146732198419dc06b0047ba1668321415c467cc877407772ccbd2f2ccf8d0e68277859f92f9c19de08758449c33cb4dc7016946650849219eb811c509fccd5608008472445d022dc11ee8cee433c219840cc80cde066385db4204c16d567888b7607fd23c1d0a080bd6577d33c003c2a875c5caeae5e305a2e5702aa2aed1555416d909c204e204e30293c0c148702470321ad81adc06f806fd01c18172c877842daa18e966aa8508057f8ce79186e060d07fd21ea90f24ab7a44ab814e85d7c1de118ec850819c8a19604dd287a043ca2623d0e0892f2435c816641bdc2d9a228207a042d282d990b3212f20f290472431d22c9c0b280595072b03b580fda0fdf43f02be700ae2050516440cda008a4845142710271810fe078d477f2623d66aa87024703214200d6c0d6e03d3237380dd42b7a42af014e8563416d519bc86704330819901a5e06a1034a02b39305a055442a0971a85a70cd5d0a44cca2571e8bcf5caf0c0705a7329a82db218290e048e06435b035b81b9c06f8035f01ba80e20055e05cb216d95f2aa526579ea2eb80b3815860b6a8ce6433aa19840ccc06a103408875c32be170219cc86754330819980cc006a103408875c098aa18a098904e11d772cfc0e5104004673257990cc2044938af08e64ddf0243d311c420e080288e6463b2209c120c0e87074701d341d5c0817040f023e811fe2fcf0bfb8cb046618a1a30324a301c1d2c873e427089795662c100118ec8609438121c110d6c06b906bf01b081b2e0dd7070b81c480dc00dee0324a194465c484fe0298014a8163e075942d2832d916cc861e02cc82bfc18ae07414979039fd0a100e7745eb0ad8425b804714238222e808cc102665b232da45af0a4f4163e075952f2845d074b4bf18533431d914ae065a029082d990e7c84c003a0a166409c2089e021c827fc09980e77425a82c7c0eb28bd60b71a2bfc3e1692f20311194a82db231d9113c05d802e08ca886546060943812381d0d6c06b806bf0375c1c2e070a0324aca9054a0865a0657831b80e7c844e03aca13844eee0e9642a50adf82952aa3994facc5858f81d65653c8c06527f06094703235b80e0c30da0c12985c2d9d040142db231d9190c0b3718da85fdc0c14870247032381d0e0886b606b701ae00d720d7e0361036e81b9c0dd7037c01af81b1c0da7036c037180dd4071006bd01b801bdc32531927a170464d0849905af0be09102e081e053f0be6d0abc8c0664d504a6098b089e02a51242847322d9964c0852c19308c6e964ae99f664bc10060802b25d440bb1ba84732ad5014cc892f0487ac6e9248e1006152e05e444bf0a468200a16d914dc05385f3705b6592423a380eca2f8205cb2c8105b3416d964848e8707630be08640e2e5a080288e642db222786418893e0250012840e740ed603ba01030170e17c657c10271816ccab540328226bc0c240a7e03ae2be6d0aca855e422322d3c091c0ebb590ea13f80c6c0eee45eb0658d34b67bfa14cc84f0052323af909ea050104a302898306a21d70cc0a33f919fe8661066301a240d1860be0b6c8b965903abe091d5cc7f616cc85b659018ad518ff416d96400852c63fd05b657e30c6f8328410050b6c889e0297014c05f04865043a68205c103c0612030d01758185e0439073fa1d65099a0502073ba6e4117ac6ec2080288e642db2227861a231ad459b893750c148499024d014b80e048e064703a1c110d6c0d6e035c01ae40d840dce037c037180dd4071006bd01b981bdc065042d8ac6d4121e8827020a0205c103c043818db8c6f0172c85d51666af9b82db217040b48055e053f2f9b98d9a15202ad410055f40239a080288e642db2243d617a0827172d318c427f014c00a5808e658cb0b8451d0e0e8e03a683ab811f408ff073ba6ef8138c3080082ca9794371c0759428486e4073fc1c840e480e56039a01c65313289c618400bbac3944875d0f5cc5ed14ce0725074783db80f9807d6077d227186302b0275f05291d48100ba9c311e07ca57758f1698bc238bc0e74bef66244b0c1063b2c5240c928e17470f21ad81aec06de037a01c080d8a06094c47830184dd2315518aea3a1c1d1c074d0757039dd0eb28e7a573e0e9684732c53430f68b6744978299953600512531507210392039580e6807194737238d95cf81ca20932049a17ce2c35482cc18080c128702438221ad80d7206c20389037b8626019d6424c812680a5c2f9c4c4ca1c840e480e56039a01c651cdcacfa02710b9f082cc23991d0e0e8e03a683ab811f408ff073ba1d65138c25e518772416514aea4f218ec97f5435c01c28377c060a4381238190e0886b606b701ae41bae0e17038901ba80dc00dee0324ac4356186c41618ec8b67432d029990a242f23439203a388104100511cc8499024d0295c0a5c30ee17ce221e810fc07210392039580e680719473726265158e89c6173e016b820b28c0720c30400474383a380e9a0eae073ba1d65138c050405eb016384bca0e9645a70301c196c861e15b085c6008e08471445d0102518ae04660e8307210392039580e68b3ee080288e642608c1f9104e0414074383a380e9a0eae040b8207811fe17f7617306260c7104c0132d0c7650d2218080c4ac28e0b6c85d517712be242b0c1538616a0759549eb08c82db231d9113c050a18508bf3c087204cd426629e944b18064957de21ad80df00b96430102f180c129a450c7105b6444f02cdc49ba860a429701c091c0c8e07435b035b80d7006f80388035e80e140650421c818e1185e2230099925e5074b2c20861068b37030521c110d720dee3b0d21a418ed0c0705a711b8863b2a4e43054100511ccb05d427f014c00a140a0e02840b84510f4087e039081c901cac07340737238f90e3c984f42cc81634185c08bb0979211c5188c0ce6433b21984199e06b006af8603c318410050b6c97fc180ba299c14dc0a6f029c014e40e4a0f6e03e601f58081a041005c3017185f3617f713d08156018ec889e18138be082feaa91d481001ae05d4e188f06bd036580de2070a03e523c59087204e20266a13314bca0967575821f610cb006394324a27781c2e987b435b05b540dbc299a18ec86c24362a1ad81aec0702070f01825311e0649460383c595f7807ca4271097943ec45fdc5ff024dd0bfaabf3c0d7006fa1708a100511cc85b6443d021f80e420724072b01cd0102c040e047d89dc50b1a2fff17e70b96844f065f008722fe84266a13884e546266080288e642970be713132887a043f01c840e480e56039a02058081c04e20bed8bf3c0b6c889e02a7010e4099a84cc57ecab3e80bc20bc60394218254bca0e074c7c0e6e82db218290e048e06435b035b80df006ea05cb22eb856345fd86bd417605278072853bba1388149c18994294ae068294af788239218e91ffe0595156f06b6035c01b085f04634e5f38b84618ec87020384094c8304c6034301e17184633216d50c748c27030aafac82daa18e95a380614112605c0821a0ef6835b01b097c1416d90e048e0657caa1ad81adc052917032f98843d021f8bedc277c4b34623d374c6ef97c142cdcbf84be2063b45f8032141be00dd42f7f172d0c76438121c110d6c06b9070b81b800c928a664291019640cb442860ad2157a0e048704435b01ae41c2e06e02fcb08e6424c81268487c23990b6c84cd539522eb80920091e0acb04014473216d91ffe0827020a024181d0e074943a681d481d4c0eae07578205c103c08fa0bfb8a4f45eac8432021a039dd099a860a4381238190d6c0d6e037c01af80dd40710179e8b96858f018290b6c889e0381238191c0e8704435b035b80d7006b9037c0385c0e2406be037501c401af40dee05cb2bce81ceeaf3d021c84cd863b29ca9193e638a140e2cc5463b297941d2c8aff02d202d990b320c9f0979019251cfe8c070517032d91cf4861e062b86fed56c2074142320470863b23ffc5df02ee50200abc650824082603980bc414c6416d918ecaf1242e4817280c8a2f105c5d2f0417872f0a84e3010d17794b8450f3a84e1021aaef287ff81f680fbc0ece03dc81f2175343ffc0aec0aee03ed03ee80fbc0ece03dc81f20524889c6021b2e5687ff82fbc1cbe075207f78bb083ee43ffc5dd08e2f039d03b390ee007755d85057110eb0875d450431d91ffe2ee143a4a3a981d5e944614f4156218ec8fff176da39390e6007354a230fff17630bb2c5da42ed042bb02bb80fb407de5cad0c1603f72ec187ff8bb240fb40fba03ef1b7083e601f59760cb8450fd407f85d490fff03dca3dfc1f0e05765c23040142db23ffc5d488a6f029c81f210fa40fae02bb093742feaa91d435c01bc45d4e2ea9063b22d9d0de886b6070b819250cac161218ec8658359d193c18ed0fff07dd1b7082daa15385cac8576170c8b8455c5cae8e17272b9ec0fcc857110eb0875c0b80a8a00793228b8311e8f564c4ea1299438c2399179e2e79573d81f990ae221d6145003c990a32188f438121c110d6c06b90361037b84dd4243e0a086d3a5cba0b17311b2e5703f32b974311a850417389ad9833207bf0319437b90d7207040c4783c991e7e99634cb8025b80cc804c4467b01a180d2006b2067f2603c0cc205284330182a838421c290d6c06b8036101bd970ec15c512843ffc1f740fbe0db82a4910ae00ae7149307d982db231d90aec2e191708a307c5c5cae3d431c21c210e1486b6035c01b080dec2e1d15c787e687fda64c80a082bbe03f32b8c50e048704435b01ae40d840dee5c3b188f07932b8b479fca4783c2464c80a08195e4fb1019900d2006b2160ea603c0d42852843308147819fc15ea426e16e38473216d116ce849053ab08e64c44a1c090e0886b6035c81b081bdc9a022040182a11cc8c7647ff03ffc0b2c0b2e03f423ed90aec188e16cd08e642db231d91ffc0fff02e2017140b8c0b8e02ec017045ba6859202cb02cb8165e072a03a601da80f780f9703f423f581fbc0fb642bb02d990de886f646f721ad80d7006b906ef836780e0806094c4783018177e05e002f089ba40fc2858456eaa10c8086804cc1dff0b1f12f287f087ff03ffc53708589168c01fc41fce072c039683a781d3e076c07bd81f381f9e0fb753fc810d45aa62d6042a7023990b6a8c7647ff0b61d0ae00ae603f126e3843ac224e062781701571e0a7603c02154514fe054216cd21ad80d840dfb070b81c480c928602065b22d580bc8890f44bd828bc0f628f4e44ff9b908200210051ffc089e035e01b340e0a070806372187513bc04cd44cb2215c0872882e079ba1025089883361ffc260d0bfb8b5e80f008c4f06372b5bd571e06b603f121c08180c18260b6c8c4f06372b5bd0d6c07020382818250c3a85e104ef09968473231d90d840e170389019250c040cb64304a2d581c0c890f46b7028bc0e0c187618ec8ffe03faa97940fc48c060573018250e0486b6070ba8b5835b064f878f431d91ffc051a064f01460146c0f4e47ff015380a042d464573071d83f14100511cc8ffe044f098342fee060a4381238191c0e86b606b701ae00d6a06c203680375c1c2e06ca06d381ba81af4090f56900b4840feaa5e5147b81f890f008c0602d5013352ad00439441b8107940d4313c6374100512ce883f0423281a8c168603c0c2c0a0618cd04014473216d918ec8fff1679221d810f4087e038a038b80e4207240727239581cbe073402bb05fdc2fb62cfa039429de059f88432021a01c6558761332163e25e51cdd0c764603018250e0486b606eb8385c21084186080288e6463b23ffc113c2cba44538389c0e720e87074701d250e9a075207570205c11f405760bfb8a4f459882cca428d0327c0c148702470321c110d6c0d6e035c837380d7c0dee022302d992fb685a40abd0702435b06da863b22c7c0eb2a5e516160e96858f875982db231d908640434073ba1331099aa58c02f08a9b961cc3ffc58fa8729074b81da41f2c07e903f681f690aec17f715aa0b0d4595684e10f3504350200210050b6aac9003f0215c459148664066381a501a8c05c0564883bf9587a0996426621074082c84240204a14f00aa88b1f0c168fdf8503ac8f96160c7682b88b2290cc80d4610eba15283380114908981e6a119c401a080086a1435221984199e0ce60667011c1119c10260b6c8c7647ff8b1680fb807de039301d200ecc07b907c78b1780fb28c060573818250e048704435b01ae40d840dce06eb8385c0e240dee055d8a7680c928b4e08538cb68dd383ffc086a25e53fd504014473231d90aec17f715270ad50586a2c2e42608b0f4132c84cc421901074563a84165374a10a810ac05190c47a1c090d6c06c206c78385c121eab7b093105b6463b296300bc206494304a1c090d6ca94218ec86b546b7a1ad80d700702038697d0863b2b0ad180caa8a086ab04e08681df20800840943302331d199c866103320333c1a3e06ac035901a900b6a863a4c1f0603c0b808c664319214a1184c0ca70c852b87158eaaffd1c7e074203b081ed81f0c0f7642b88b01c163e1f1a0a080bd610a9219900ce0b0060ba2131608a4844c0f2b04004239216d51ffe2be2429a014d40a6c0e4603a2820180f92857102a8a34991a4e86944330833180cc80cee0336834d80ce01ad8045322219091209170af92bdf15e922c7d5ba41001101c075503a5215c457b00b1f0eb1050415c481cf11cf6995e42262b1095c48ae950a080bd615d90aef80fca078c43cca65790cc8069003590603c0a50851e051f057a93e1604dc098905b5431d215c443ac224e02aa2aed1182e060c109f863182daa862d438c10010b6a8937024e03b3d1d6e8986467f21a010cc206640677019c0d6c410010b6aab97449b812701d9e8eba42b881130140e04524b7c898682daa15c554f42c7c1ff42b8f1f9d05d2154d0ce64ff3a19840d42875e0b6a857110eb089380b80a1d74b070c7655ac988f8270827183bc412d8088204094803233390cc20ccf067f01a90307c66060b501926185c08bb057da11c51a6c8cc619cf040042daa10141ccc0736450385f9119bc86704330819900d4206b0035701701307c180f030a8c66825b04098673219d90cc20ccf035081ac01abe183e3ecb0702435b0385c0c92860254a10401463b222780a340c9f051b018290e048e06438221ad81adc06b90361037380d7c06ea06f70a7680abc17db42b0a10802234100511cc85b6463b21808177e05e002f081925132c84cc470ba1c310e1a8e1e420e81ad81adc06b806bb010590d920702037801bb80d8a08560c47815e012ce85884517a67d8200216d5561e8534029a81df155e60f2e43e4a15c408980551434a25be02294100108e485b5557921270093a0715073781d840eb48eba557983b3d0ae2044c0229233790ce086610332033b81a1c067404dd214900a3c0471445b88f7954c0c76863b2ab311c7e074207c303bd90f2aaae9154c0f768200216d50ae2044c0229233790ce0aad54330819900a840660035081a50081285c0458f814f00f8c982d0aa905b5466f219c10cc20664035081a500b80aa990aa304015549a15980ae22aaa48088ab094a4c98f4141f2a6e8200a23990b6c8c765551a18080bc2064944cb213311c2e870c470f210740d6c0d6e06bb010590d920702036401b140854085654e70f07073b01c6043ac224e058f8949c3c2c31d90c128702435b0385d528c8758449c250e42a0017010b9c2a9e180c060948a081c090d6caa4a551ca9a60d840e1714ed0a93c324c100511cc85b6463b230180c0405e103bf2265909989011020e81059085408561537019251c2e870c470f21ad81adc0d76036481c080d9006c50c478259d145e090f42d30498828d014600c1489674c280e068200a22780c128702470321c110d6c0d6e035c81b081b9c0e17035f037b854a4851a051b0a7680abc077e4beda9499107e111a18ec864942d2a43785a7243782daa18e918ec8b7a05bd816f80bf005f902fd02fd80c80072e03a8018f053f8078148088a839086411ba03ce21384543a0fc6460301825228211430381238191c0e86b606b701ae00d840d9706fd8385c0e2406ca06bd0a7680c928b4e0beb85b392a9615d3140c099682b8aa1b835b06d087ff0113008a48cde4330834381a5e0d3f04df22b3d0ad0851e02a00b468200a1331099a84b4025f025ec0944041643ce21ec912ac04e1028e83c7d137684d546872198434242718086805b6463b2a7401f8c8c060304a1c090e0886b6035c81b081bae0e170389037b853b4064954ea02d380ff297d70b672141017ac07b242f102b7d111e079c425a813113280137a11cc8c76464f828d816cc8b4f121f0c764324a2d380c4a5b3a0ae2224e14e602c7c3fcc10010a080bd60553a15510a800542053b81025427e1b8e0b79a198908e28470466302bd81aae063144f70624863b23ffc5236a9b014d5a397c0ea429220fb90c7647ff839580e9a29220fb504014473216d51ffe298a443b021e8087c0714071701c840e480e4e439a015d84f5a24dd149e039b90e50a98c44e3010d00ae20bd610eb0a1c50b80985b0252064c438f41c654f4099f2529c2985439c83a1c1d5ca52a086a040042daa3ffc52a089c614b6a24dc0938049d03b3215d8523aa7ad126e8a4f00bfc07764767a3ae90a08044c026f265004c3431d91ffe296814a52a4883ef411c90c748fff0286014380f728f8602bb0a4754f5a24dd149e040800bfc07c647bb2623c0f2a850403c42113032c689be43320688863b2a489492431d91ffe0e8e14910f8f87ff810d4526288a7071381d250aec27ad126e81d6552780e9652f2a138439f431d9180c0609438121c110d6c06b9070b837b80c928b4e16cf0fff149181c980e901b7042b802bb815ce07d954922271843ac21d746d90fff523f0c7642bb0a47549ba9bc21df6a7254cf905760810060987ff03ffc0fe20fe7039601cb41d3c0e9f03b603dec0f9c0fcf07dbaa2404cf80ffe03c022718515e870247032381d0d6c0d6e035c01ad40d8406d006eb8385c1b4e070a145981fd50a08043602daa3ff817ac28ed460301f890ae221d61438aa2542e0423990b6a8c7647ff0a3441e3c8a2e028d014641e9c86494487aa3700fc4857110eb07155438c10050b6c8ae605ab85b390bc40adf422681340082c844409b105b5431d21ff81ffc0fff0cbca65c03ec40664068381a180d200d4f035906d38301e07e242942a2d90c940518032123d39194e1867462fa2e7c5fd431d90c92862a4b1b0c76431ca18e1193c88be0b6a8ffe021a018290ae00ae603f1287580b80a1d7144a8a1c40feaa89b078f2281c43d686640338019e0d6c431d90a340c0e43010629944b019261ffc04a4025303c79145c3d3a1ffc04a2142401e01138c043407ff0a1ac0c148570057301f8943ac21d7143881fd550e80c0e42db231d90c040bbf0324a18e10a3405180384a6140258c1c350d7018a6181d050410f5a13150cc80cfe4d7f222d8200a31d91ffc070247032381d0d6c0d6e035c01be01c2e06ca037501c284e2a07f542820a139107e084605eb097940b1c04c543f127c2d15cc0651140d064984b3228b825941005156c855a453d9ba687ff09fe4086a280e03faa15381ffc2839141ea2b9941d4107426643ff80c128c0612f287e28381238191c0e86b606b701ae00d6a0dd706fd8385c0d9406ea06bd03678080285b6463b23ff84bca07e2457303018503084be05e301059107e0846140d05b390b52192618ec8c9f0acb0401463b22278099895b4420e810e5085805e4465727f082db23ff84f648570057301f894fd685c111158313c0c708708438521ad80d700e07037c0385c4e2aa7f74c28070987ff0138479bc100518eca7ed026621074181c86020324a14680a30259e0b6c85e1181d040142daa16d91ffc27b9438421c291c2c86b6035c01ae40d6a06d5036d01be01c0e0d9f05cb22e5c12ae04ad025703c79181c89cf020b213880bfc21d602e029f14099884b404bd03cdd0f62844c028ea7bb8200a3ff8131c085604fb83cdd0f62844c028e812e8137ea3aa08a505b6463b218e50c708c9e02eb23518313064982db29e944f5a0b964dde86f882db231d94c1a0639431c23278177e06254e5905b642eb01829348a18e62fec1b9a080288e642db231d91ffe27611392a21d810f6087e038a038b80e4207240727239581cbe0734039a82058081c08fb02bb05fdc49ba17f5539501ae01af406fa038502e594ee084320266296300bc2064948a099d6858ba7778270871c82daa8758449c057102e0260b52c1c6334305416d9113c054e021c813314b1805e105e389c542286056e038e239b90e5084e14bcb04014473216d918ec8fff044f0229c115e0459071381ce41d0e0e8e03a4a1d340ea40eae07578205c103c08fa02bb05fdc49ba17f5435c035e80de206fa0385010d44e540b965399010e40998a58c02f0819254e2a1141039f21d6516ce84e105a70979474b416d918ec85480587218a8177e06494c2e860984ab812b4146e860a4c2a86dc87ff89bcc0fb407dc03ef03ef80e4c074803b301ee41f1e1b70457381f65374e04354e1b05b6463b218e50c708c9e02eb019250c4a2e5a11cc8c7647ff897941f7ea358518da255c095a07084384a1c290d6c0d6e035c01b081c2e06dc037b0381c463e0c0e451ba1925092006580b650576126e89b9c827418080c928e174c3da1ad80de805a616cf04e10271078682db231d9182c0c1f0308018441cce0756077383e1c0faa07ee07f781714086a2699134b023994d4a188f1345a1ad80d6a06c206cb81b681bbe26c10266236791b3e86b8035c81bd81c2c0b6742da29a6cc46c100511cca6a8020b220b809580f56428109ac5092005b4437b21ae00e14188d42c726268473228dd121e86dc46b701bd40e120b6752f3988d8200a217c08622c3a11cc87024382262750d6c06b90361037b816ce85b442480979c487c1005083a269542708f3f8200a9a2d0d6c06b506ef8105910ac042c161d0409422089ae837a01c2016ce988d52f2816903f341ac00cf406850348060a8dc242d9d0b68849002d3090f82db231d91ffc0fff12f023058183c0c1f03088399c0e6a0756075783b9c1f0e07d503f703fbc0b8a0c8703fa23ef90aec25e20200a2399113c054e12fda9830132c88571327a1ad80d780daf06db81bd00e0405b44c4781240146e89e6420e04398200a23990d6a06c206cb81b681b9c04164417020dc083c2635427103c990a32188f4487a38190e088d6e035c81ba81bdc0ac645b3a2d3c2af423994c2407e6530983fed0a0a058e131321464311e890f438222d3c0d720dee16cf0f264200213011e7e84fc4463011c119cc86744330819900cc006b0034801025301e0449029421478af341690b0f415c4449c21d61293862352fec1c2a080288e64367236791adc06b8036081b600db806f60703816d1311e0490051ba27990838118611cc84cd4366a36791b3e86b6035c01ae40d8406f607038385816ce85b44c478623509200f264487a1388169e07e642b88893843ac949e086417f7099b0ffe07ff892144a2a07f107f381cb00e5a0e9e074f81db01ef607ce07e783edd1e3c84e2021a8100518ec8ffe12c0a327c193c259952dc81f8915cc10110bfb81829132c8e06442b835b8082c86ea041b810782b2c3ff80ae2224e10eb096c50d6c0708031ca5828200a16d91ffc06b5037c0949c0fea86394384a1c291c2c8d6e035c01ae41bf40e0706cf83039132c885702f081059172c841e175f0ffe0266a367d2fee86b902b802b981c2c07e2431c8893843ac960a0b525b3a0b6c8e174386a1ad80d700702037d06008304c27fc959c29d82aa4949c3fac3ff84afa07e2421aa56c8200a239915cc10110bfb81829132c84cd47032215c1adc041643750379c106e041e12940565863b215c4449c21d612ae030390e048e07435b01ae00d6a0e1706cf01925099a86514a810c7647ff0949c0fea9b8e12a8819250cac2547031c28ab8266c3ff81c2e870d435b01ae00e1018a6431ca1864498a3d3a18ec8651032b018e10e1086b6035a831d91ffc21d6129381fd54a62099646cf2367d0d7006b9070383858181c86560c710ffe079ba113008a48cde4330819800cd20d3f49250490167d182d46c90401480885fdc0c1489964266a1c091c0c8857035b035b8082c8dce0375020dc083c055e158d0c7647ff8942d1c9c8576126e86de8305489380ae205400aa3040144732227849b685760bfb85fd5132c84cd435c0413910ae0d7a036c838380e1408ae022c0205c11f40439526e8182918ec889e0381238190e0886b606b701ae41b9c0e17035f01b701bdc06494223028dd16ce8b4e0657027990abc06380cbe0c36859b862382da43ffc0fb407dc03ef01c980e90074903b301ee41f1e1b70478ba15c015dc0ae7027101f654988851803d2210d4371c050237210fff021a8875846d8982d07dfa92f10d6c92ca0b6c8c76436681c080e1009964607218e10bc20656359d0c76470b8192546b088e642daa31d9172e05c042a0892790cac0658031c21c250e148d6e035c0379c0dec924e11cc8c0e4db9838190e089b7146b701ae40b400de706f707e342d94100108028ffe025a0215c082c882e0204a150808529b7144670231c5a3416d90a340519121921704488e8401447323ffc47640fff123201f680fb807de039301d200e92076603dc83e3c36e0879842b802bb815ce04e103eca10d443ac236c4c1688d607dfc10050b6c889e02bb05fdc2fea860a482722659099a86b8038123819102e081e05e3817841af406e6035b035b80872914103680369c0ab085b442680158026c4239918ec8ffe07ff81cb41d3e0fb7521b030390e0486b603610385c121e864945ab018a8b67431d90bfc06020b1a23cc87ff03ffc476c07f107f381cb00e5a0e9e074f81db01ef607ce07e783edd0b6c8c7647ff09014099a86cd46cf2367d2fee86b6035c01ae40ae00ae6037c0385c1c0e0e1603f122e590c928c0e421a82e5c0cac0f37431c013840feaa1d60c16a25482daa16d918ec8ffe07ff810c847ce85fe11e621ad80df00e1705cb21925172e0c0703f123cdd0ae204e102260114943ac0cde42e0219840a820d2e069782adc567c100511cc8c76460721c091c0e86b6035c01b081b2e0e1706cf0243d0c92899645ab0215c2a065b3a19cc867643308333c0d4206b006af860b4fb2c134026c410051ffc089e035e01b341b4c070204cb213350c1484b4042b810c80ae005750573010e50fc48837026c21338475c3cde080288e647ff88ea110f4043e0727215d8c2c4138408980452426f233790cc2343a18ec8aff11d1a15d836f4623e0b6c8c7647ff81f680fb807de039301d200e92076603dc83e3c36e08570057702b9c0fb2a378435b01b080df00e17082ea2e590c92849205cb819440b6a8ffe07ff81e6109c2044c021a8875808a485c0466f215040cc21b71469f8b46836681c20099a843207ff81e6109c2236c4dc7087584596182d1f7f0fff117e214b00a5c0529112708d701f7e85b542828163844a8a13f111f015510ba06eaa1ffe225b077da8cfc0b6c8c7651a8018e50c708c9e062781898c00416d918ec8708438521ad80d7006c2037c0385c0e2406f6118f82e590c928c4f03010169465b423990b6a85b6463b21704172e231a118da1c210e12870a435b035b80d7006c2070b81b701bf406f60dc708758457405c042a0815490a74231f0324a16940b64849008328baf863b2327c146c1a4c0b651b8e45971b8e0200a31d91ffe22cb44ff814080e108e1647af21e910d6c06b9031481460145e04ad036101b901bbe0e1706cf81335132c905d4324a215c0b50046d02a68b0f87ff8895d45ec84fe02850887877dc16d918ec8fff0dc7088f844b60efb5165a1c210e148e16435b01ae00d7206b5036101be01bfe0e1706df8381c1b3e1bc5053328ae00998a2d942e088a1d15641001080285b647ff82e5912f604be07af2105913fe082e111a816302ba810260b6c8c7647ff818e50c708c4f0314818981ebc89ff115d02e590df486b80386819250c306e461ffe0619372305b6436101b540df00dfb06ff8385c45380b96515222ac86cfa1ae470b431d90c928c2f031ca1c290d700e0703020c0e863b218980c70870a435c036fc1c0e228714cd05b6463b217600b820c4f1115818e10e12870a46b701ae00db0071006df8381c14cc851c1133889f809d02286432c8c0e863b23ffc0c929b91430c013c908b4058c08e30401431d231d91ffe04f504bd81484132c87984324a10740c942235020b21909445a842402a6018000cc805e4433f025dd121c31d91ffe09ff028103d790f4885200290841750c92859d030c06508503a21e831c218a0cc741ae0386c3ffc1f7ea24b02daa163843ac05c042a082a9d1a4c9b8c0d290c3e0c85213f111f0603c0a0a0615058b8c6683250642829e040987ff867550f308cde42261ba4835821ac91acc866103320333c19bc0cc7033c97ee87ff819810cc20cde0db9045285e30b9683128649828a08f78338019e0bf7416d90d9a8d9e46cfa1ad80d7006b9037c0381c1c2c0b96431c22efc607411c91ffe04c110e6a16243bae8570057381f6543ac21d710f5a19900ce006780453211492fdc9ad8044b819810cca88f7433081998122c048902200245c0cf80cfe068b834980d340d16034c81311098aa1f242daa2db80a8204b810ed04a982daa17010ba205d202a92150015de15fa080085b5466381a000d2804c44262a877c0b80973942e9010a02a9410010a8204b902a921068204c1549139c057a09d91b410b6b06a146a321a910cc206640667833780cf00cce2fdd0fff10d103efd42e4852c0296814b832680fff10daa15c015ce07d9509f88549369c0664078ba1ac8429c8a2e0c0781e910c28319a1ffe1dd74ff1883380fb2860a463b21c090e089fa9435b01ae4169c06c2070b837b83d6c19260c929bbd1c2f218402daa3ffc42e68570057381f6542a486640338019e02fdc8660466721984199e0cfe069301a90098a8aa742aa215040ba41702080085b544b7012d80b80894e081305b547ff817a8179e05c04350a35190d48866103320333c19bc0678066705fb80fb28ae7058f9dd783170614c08e48fff109d884f50ae00ae703eca6d38427e21524332019c00cf006b210a72229908a497ee4c078225c0cc08c66447ba1984184c06140220019f019fc04a9098b06940553a15040a845ce608e4863a4338019e00d2006b2045321149301e0642444b818c9194e08f7448b0528835626e303574775d4228844608e4863a47ff81390423e8798478ba239c0a2804420cb8065e534b60664033801a180d1006900359057a9301e0632463326069147c09b703212325c26b411c91ffe04e403cc23c5d34b619700cbca23dd0cc8051e3cc50fff02d2083383ecc16d918ec8fff02a708330419c07d95075a802d0a5420ec435b036981b5e07020ec4019250e18870d4387235b80d7006b9037601b580da406e8055d8735c379a85d405d301e6109a009af078ba7f9ce0d4839063b431d9377c1bc5106ea14a8300686b606e70375c1c2e0712055d81925180e418e377a08e6463b235f81b9c0dd7070b82aec0c928c070304a2b790e0886b903701f0d8f9d84008f9786608239231d91ffe0c86103d06238413c1bbe0de282d99416c059d032701f6520ba9b8e0f27a124808e284a2045b8654c47bc239916cc859d030521c091c0c8704435b035b80d7206b5036101b541b9c0dd706ff81b600dc0105d455d8299940f8092e0ef60ade82db231d91ffe0530103982d990fb2859902ce819380c148702470321ad81adc06c206e70375c0df006be06d3837e820ba8abb024902bfc37f612f2078ba1e9140f80b9644af06e6426d41528180c15b24016853007ff881cc0fb2a06542cea061820023ffc371c0471423826e40116e08ba03d225bcd0a0c084e07af21190818c804c20ba8492102c82d993ca206f44de6a1ad81b9c0dd7055d9cd782db231d91ffe0599032706fec1e2ea044030421c091c0c86b606b701b401b9c0dd7037c0369c15761cd70eb10b9682daa16d91ffe0bbb0de6a2e5c0ba82024435b01b400daa04d004d7a1b510d7006d90e0d22bfc19cc8676497901984199e07a4435081ac01abe050602e02603c0c6486221ebd040147ff822781af60da606d78387c09b49d85444722bfc0da2883e097901ae00f4886d6372706c2436221ad80d720da603810387c0da4761e0b6c8fff0ff6214b816bc1bc545af81b091b0c8d87436221ad81adc06b8035c836bc0e0406ec037d01ba0209610220edb02aec1df689c60eb681f6539ae1d880a700b9687ff87f8c163e3efe2bba846508e10ce64d2c8675833301a04262411c90c748c7647ff818b83eee85120fc607bec3f3c0efb4fdb27e8c0fb28b4e05a7819251c3c8d7603628417509100519051783c5d0f4899700cbca251811ee86640262a341c0d0c0690035901a05301e0666029423578147e186746332325c3214239918ec8fff0fd181f653f521d880324a385d0d6c0de6037a07e345b3438190e088d6e035c8379c1bdc7e461ffe1b4e0dc703c5d145c6e46204486f8437d21ad80d700de6037a01c080e1a1f91463b219250cb0182211cc8c7645b32327c09202cfe18ec8fff0271027181e2e8efb428d01464204486f8437d21ad80d700de6037a0361c0e1a105d4324a16a0167e2d9a1ffe1ba5063b23ffc3ec80efb481121be10df486b6035c01b780e04070d053327bec0c9286590c11180f0c6504c10f7d9f5b82daa1ab11abc8661033301a840d02656a0a9c1f3f42d601690080085b5463b23ffc0fb29b8e02d2816980c92847142382385d1c3c88ba035b035d82de686c603628213820ba84094f62a2edcb8c410011ffe1f2d03eca15c4371c04714238222dc117416f344270102520628660444b8198419bc114a0b6c8c7647ff87c6517760c070de6a1e610c9285d4070ba1c390d6c06b906d301b780da40a66426801470f34423990c108702438221ad80d720d7e06e70375c0dc00abb056f22999125c459e0b6a863a467f21a050cc20666035081ac01abc05c04c0781909184c319a0cc80c664359180f863b23ffc190c064a0f56818210e048e06438221ad81adc06b9036101b400daa0dce06eb81be01b1c0da7036c01c400dc00dee055d840881df689c60f5b029991ffe1ece05b32167420ba9cd4029001f650f308f5e42b881130096a04524b7c84c48473216d90b58092f09a504175172c85d802d2010011ffe07d942b886e3808e28470422d022e8092296f3443f82138114c96f82e730c7647ff81468193e0a36078ba2d9920ba8b4f38b105b6431d23ffc17761e07077da27183c4c1e924289014680a300f1743d2265e5128c06640262a1a400d6406814c07819090ccc052846af0329c319416d50b6c8fff0f1e06f35172e05d40f28a16640b3a07984f3d029993ce60f5e425a87970098892f2067f265290cc20622035085c0836f236f90d6c0d6e03680369c0e2076161ffe051c0290041750d8486c4435b01ae41b4c06d20268026bc1e2e99700cbca696c0cc80670034401a400d64180f0c0d06328623012d4329484c44be2230b819fe8a77023002bf9198c34da16cc9bf02695059d020023ffc371c0471423826e4008b408b7045d01e912de684f44427036bd206286b6024901b0882ec239920968556037c21be50df486b606b701ae00dbc06f4037601c001b0e0dcf053322d991576059d082ea24b80ada18120b5807fe07ff81538379a8b970f07a14480a340518078ba1e9132e0197943320341c0d0c069006a781ac817f4180f0c33852889a52387d0e2086b606b7037fc1c0c05a43a4b1022480881be10df286fa46fb21ad81adc06b8035c836bc0dbc06f4037601c001b0e0dcf06d702aec18ec9def464f828d834982d9a14cc9dec42d206048200a239918ec8fff05b3216640c9c059d082ea1480125c0aff0302213a025e4056d454b01e91082c84f2421084f187ff815383b7c84fe0ee8276c0140e3bee0b6c8fff0ede86dc1378a86c24282827fc0a0406b607dfa3d790f4887020384018e1331c8bbf0c131dbb37870531052f9b7087ff8179439201db00ed98efb82db22f7c17ae2e5a1ffe1cae0ed08fbf8811213940df086fa435b01ae00dbc06f406c381c34378a0b6742da261bc3790299a18ec8fff0260827183ac0852e029886f150d8486c44362a16380d6c06b906bb036981b5e0702070f81b481c3c1d6d03eca761c0c928c070c111d850c1105a40b6305b647ff82eec379a8798426801750269489af02cc83c5d32f29bfb433201478112c0670034401a400d6418a042282603c134c14a20b6c8fff0dc7011c508b4060845dd86f350ba80ba6027a1b918268017504d7c31d91ffe1bba0e60874340fb285710da706e801e2e9d384294814680a321d4e42d301694309441761ffc0fff05b3a1bd1310886b6032881b0820ba84920304217f80f30844c0229233790cc20d2e0697834fc156e0b460ad10c7647ff8748016ce86f446f7a1ad81aec0dff070b81b8414cc9d250324a14840f308f5e4226012d4b7dc16d918ec8c86030422eec302416d90b4c05a50e892182117761bcd45d306fc90b3a105d46c3235b80e0018120c1085b645dd86f350ba86fa60b48742e0d6c1b0a08e485b6463b21ff81ffe0b67437a21bd51bde86b606b7035d80d8406d0036a837381bae06f8070b8369c0db00710037082aec39ae0b9645cb81821180e06494325073690a24051a028c028d81e2e87a4482ea65c032f2894602490199011ee868606a78110817f426ba14cc9cd40de3134a82db22eec177c15b211cc85b647ff812480a40092e0268013a015bc8bbb05cb21750174c134a44d7813c40b320f174e2807a487ff813900c0a0f174da7065e50fb2866402d202d9d0de886b606bf037381bae0abb056f2459d111e64d60b6c8fff02fa02f7c17ae0efb45cb227180df086fa435b01ae00de80d87038686f1416ce85b442d0071580fb2857103cc2113008a49b714338215040a8406642e7305b647ff8297c0a60052c0e3a83efd0be80bdf05eb814241df68b9643d2227180df086fa435b01ae00de80d87038682d9d0b689c5603eca6e38dc843ffc0c5c1c5e077da4089141c0508037c21be91ebc87a442c701ad80d7006f406c381c3416ce85b442d00166438ac1b830fb305b642608271838a88bbb0ddd06088da707d9833004098dd10c76825305c082db26f350ba80ba6389104724cb8065e5144c08f7433201108117e6fce18ec8fff02c7070b90e048e06438221ad81adc06b9036101b541c2e06d806f702d9d0b689c340324a2d38e1843ffc0b3a105d45a787069371c1f6618ec8fff030426fb9190c1bf242cc81674382a86b606d781bd016ce9a4d46c3a1ae00dac1c1a4dc706b683ecc3ffc08e29b90022d06e4c3d243ffc0d8406d003768377c1c1e105d42bc0124837f60f174e0001f65371c04704dc8023180f4885a602c321418316c2d3c09a00b6744d7a597837ac11c932e01979447ba1990116e05140221033d8246416d10ca086f546b70710863b23ffc37d26e1e1b4c06d2379d08e6463b23ffc369c0f174deb819251c2e8e1e435b035d81b4c06f403628136916ce85b4448f9a4c863b2196016ce86f4437aa1ad81adc06d006d3813404d7c16d917dc8b96437f21ad837c4239930e631da0b3a41760932049a20bb1bbc424c812680a62105d436121ad8c01c6dc114be6e6e0e048704435b01ae40d840e1706f702d9d0b689a4d37530ce6433b21984199e06b006af8603c633431d90b4a19261ffe6e960a92105a09c21e620cc20d0e137f0b4f05a7187182a0016282e26889702d09b718dca2695430541005113c088e441f810805d7c6dec3054141809d0279e0f48858c045d84718673219d10cc206640330033b80ce05fba0fb28c070d6e06498c07852889792233c188c054002382160919cc86611a6f0c76438121c110d6c06b9070b837b833ac19261ffe044c0f310fff36790c7647ff86ac0357a1b4b43812381d0e089a55035b01ae00d7206c2070b81c280dc00dee0324a2d9d0b68865a05a7032b830de07d9431c029991f7e84e00272813901df68f17421a065c032f296f835b10fff0d6983bed138c188f078ba10d0363a0fbf4d981b3f85e7817a82e0431d9366c86b636670452466f219841a5c0d2f055b8ace837a02d9d35a2181a1c2e06494c830606863b26c9816ce85b44327018e50e1086b60361037fccc3416d90de886f6435b01ae00df0070a05cb230bc31cc100108e4863a47ff865c032f28664033801a200d2006b20c0781e6117ac1afd432501909147c0528428a023dd112c0450422082698134e09ba4262a12d819fc840943308660831d231d91ffe060a427201e611e2e99700cbca19900ce00690035906b60301e07d94d6e019250ca20c0705a70190916ce8515037a214a10d6c051e06e70375c2bd48abb04478ade870ba1ad80de805a416cf047242b881149114c88972bcf04e50c1506611a4d0c76432c016900c9286044386235b8380410010d428d464352219840cc80ccf06730333808e0840942128231caf543ffc33800efb427285fd50d70050504ff814080e140fbf47af266383d2416d91ffe05d802e08692d0c941a550c4783c5d09c41a9d4ce003bed09ca17f54304a1ae00a0a18a61f7f04004200a16d91ffe1a77077da1394202217f54bfb818250d700c0602f0862980fb284cc44cb23efd0864041d02c7067550ae20416466f219c1084806610332019800d420674034a01025305a0471420c855487ff869b41f7e99cf438421c290d6c06b8036101bd8d27c10d017ac058e031d23ffc32bc99590332019c00d10069003590603c0c848798451f060680c6486ac46af219840ccc06a103409981838121c110d6c06b90361037b816ce85b442ce8169882ec3ffc3488850507dfa67fd339e95eb1c0f0c7647ff8687d0e048e07438221ad80d7006b903610385c0e1406e006f70192516ce85b4432d032b8169c186f031c01f6514cc8fbf42700139409c80efb43cc23c5d0868195e4226019900ae2067008a505b6463b23ffc33fe0fbf4d0083bed09ca17f70304a17f8180c060202f081f650c9287984266211301c2e84e1021901ad833aa8571037a0337916ce866102d019e084e3010d0cfac31d9339e8708438521ad80d700e17037b01925333e2d9e18ec99f20ceb8649870ba1ad80de80b6742d003ffc33ba84e40304a17f8180c19d543eca1e6119bc85710226019841a5c0d2f055b856887ff83c5d32bc86064332019c0ceac1808303416945b3c3ffc180c07d943cc211300ae2114a0b6c8c76431c218e50c4a0bbf030321c090e0886b6035c8385c1bdc0649432705b48473216d918ec8fff02820140413fc0fbf43d223d79333c8628031c258790e10870a435b01ae00d8406da070b81bd81c0e17f542da22958333e064942ce841750c0c849602f089fb8cc78c76863b266390e10870a435b01ae00d840dff070b81bd81c0e0b6742da266180c9286580c0d05b6463b218e10c728c4e030c01864c00418645cb431d9190c059d082ea641c303416d5098a84c44252025b82e0429e80c1497d8158d0400466381a001a8c195e4c1f013150988894732c904004677219e132b29953433081990179c0947067f0331c098884b90813068006a306579307c096e098905b5434003518307c17770b8105b5433c2654d0cc804a406a305c08677219e10cc20664067f03518307c13160d140d1e328509fe028e812d409888cfe433081a240d1a04e613df16ca1c2f0d0e43308cfe8381188f8c6c8c768603819251c2e987b435b02d3c0de82d9e092457aa1ffe18531f7f0bd61ff70e36451718998c1b8fdf8af384d6822284d98200211c90c7487fe07ff8647408a089ae444b0112417f4864c047ba1025117c1232080084724221011042fa823de0b6c8c764c4e840fc320685c10303264180c928e174386261ed0d6c0d6e037a01c0016ce8b4f0c090c76432c01958b0f416d918ec8b964c7b21ad80d840e17080ca19250dec8625035c01c2831c41c140e10627a080285b6459b818290e048e06435b035b80df006be037501c4031c40b96425f01059107e08460acb05b6444f012b80bac0bae04ab819410aca8a36088d0b6742da22d3c169c0b370c3d864986c381bd881cc13b5130c868c46630cff863b21c091c0e8704481021ad80d7006b907372385c0e140dee031ca18e116ce85b4465718a1861786298303410010b6a8bcf02f5010d80b8086a1435221984199e0cde067f01a10199c0986425b010250882045044db04d482db21be80e140b9645df86388327064987ff817f8c34c187431cc381d204086b80385188d8200a23990ffc087a021f01cc91c6c84e403052615826cc1390305461886f7416d918ec8c1e031c8ffb82db231d917ee181a09c81e260d6c1c2218ec86f446f7a1ad81aec0e170370819250a34299a11cc8e17470f21ad81aec06f40362985f82ce090f84978196820ba859d0c9308e6463b2327c0920064942d4105d83cc222584df411c9128c04d54c3009ae837021ae40e08182a30a8267e121e859c0b690e17435b07028251025181c6c84d843052369d1adc381a0a3c579e1ffe0bd61df70bd61ded0d6e0d9505b4437aa35b80dd42b1e121e86494362a35d870f410010b6a8b9e04a781701081285da02ec811244dfc16d5179c05e90b810d46433201ac8301e8bd61dfd05a0092906a146a3a19840ccc0d17068b027384ebc1984350c16d50bcc05e80b8104004239218e90a3c0a47051f057a911ee86424224826dc0b3404420204a13510830123208e4863a4294214500a2a08f7432122258194c045044d309be8bb7863a835b0e178200216d50bcc05e804330219c0b80840943522333c66741c08305417845cb430185cb41925172c870d435c06fa8200a16d9127c17f72f9d089608a10d9e435c0381c305423990d84090f42ce018292fb015860800847242b885db408a488a6444b81025088023de2162192608008472443b810f022841944324c239918ec8a1e050f8a66859b81829158e94e11c0d0521062b0180865b4225808128a87023484298304a1808324c10050b6c893f075b213944cb41868328413352bac265a1d6c84e520e30400423925e8408128a87022485ef111ce5ee20b6a97130bb205e68bb7410012f4204094543811a4089004294334a19a919ac8cd74330833180cc80666066f034980d441797434f01149154c85a2204f063a43302331d2e3086610332030fcbb9c19900d280d462e370472431d23ffc0cdc0670034801ac808a484504321222190cb80c27028a831990a5086ac46af2249c0cc20666069b81a840d2a1027154d08e64366a36790d6c06b8036101bd895041290262c19090cb805150a5106ac0359019090cb85cc6196e41da08925da20ae2044a08a505b546a301ab8b94c1ff81a0e0688035516da8239216d50c7487fe07ff82db8150c06210ba3219900ce00678068381a201a9e06b206b3857a808a088f744cf02fec122e0916026f226e917fc052503212309c326c18e91ffc0694034e81a940d5c0aa645dd218c90c628bfe032e015e4b64c10010b6a8cc7034003518081284c544a705c086138c6682daa33b90cf08661033201ab01a8c17190c6304004663819f80d280d460b8f025dd08128a86053b8aa682daa2a1c12ec0aa6453b05c0830a85c0833024b710cc20cb70356063282b8815002e14844a022922a9d0ce086640d29107419fd04004239215c40a800aa7469321a510cc206640330033b80ce00409447ba110045345b8d08a4868043320670859b82d990ac294e10deb040042b882f582dc68cfe434021a090cc206640667819800ce006960204a1149084c2a9e17ac13120ffc0cfe4340219840cc80d06068701aa02bd4099e04dd21379147c180618ec85200291013010c9286cc46b7070c863b2385c0e24575616ce86b60de90580432122d1d0d628cc60d4104014219020dc083c041c0b58231d92282060945b321c09166e06b606cb8385c0e2406494291032d918ae574e0ffc0ff6039881dc40f820fa607eb81fd82d4c14c916cd05b6463b21ff80b320b3702c6058142c38163a03fe25a2c172c86f8437ca1be91bec903f435b035b80d7006b906d781b781c4c070d06d705138324c100108e487fe05cb859d41ecc9632097905a010cc20ce62c1f040042daa19800d12068d03508102509cc05c042330188827cc1ff809ea052003cf213842c8884490b2e81e452cc28a2e03d4a22ec25e48471446702a1c19cc8429433086698533213691b7c8d6e1b4f04004239216d50c7495e60af5211c108e286640427822dc0d280d460357023dd0b80867942f30333c154c8d66057b018c518cc8c3e20ed04004204a19810cc486610663033980ce404704aee88d6863b22c7c16ce961e437a218980d6c0e170c93040042daa18e91ffc15dd4467833990cc206600346834dc1a7e06a10204a1701150e0c4702c1213e90ca82d1e16ce95ec0c7104004239216d90ffc0bc704bd81e7915be8f6642708223c0a3a160b0238211c508cc08b720570ce64af3019841a0c0d0e04cf09ba82db231d90ffc050504ff814080ff88f6643d4a25ec0a4015f005cb21be50df48d6e035c038980e1a064946270cb6830c82c7c16ce8639437b21ae0385411c90ce006782bbf044211ef04724673219d10cc206640677019c011ee844208a104004239211c508e088b7045d02338815c215c20b432d8324c1198238416d9178c130211cc8c7643ff054f9143c0a1f028801c881d0c074407b783de80f8487c4023f045042286156c42cc856dd09fc0508028501e891f1c858d2625159e4ad5844e80802860943812381d0d6c06b8035a8367823ec1332080285b64a2e8263c0c128702435b01ad41afc06f8020b250a0095c2e5a080295794a2e844e80c12870247032381d0d6c0d6e035c01ad40db00dfa06cf01059099a9574421901070083c04f005d7a16300f4486120281022ec08e28ce64673a1984198c0698069b02be915fe2bbe2274060944cb2381d0d70367a0b6c913a0304a1c090d6c0d7e037c050a05cb42d990b628530089d156588e005174265430d895d410050b6c86094381238191c0e8704435b035b80d7006b9035a835f80df006be0375035e81b3c06e00aa482e592a9604164a1401331083a265a097c11c0099905b6444f05515095c41a2113c09964266a517423740439429f107c8200a16d90ffc11b807fb01cc40e640ea703aa01dc40f820fa607eb81fb00fec12a70a0da12d028ba14b90a6005348082c94d50a1402e59095c053e0a8da28380a600b66437a21ad81b2e1302080288e64a7225408298c090f424d0420d110e06f4437aa1bd90d6c0d6e035c0365c0e240d8e06cf01335083804914294832d918ae1302080288e642db21ff80bca0ba602f901ff12996090f4361236190d6c0d6e06d781ba40de80e2602b2a2d990b62883e052b814b80b120cb6427a010d40a0a061e24e908e64a67a5380a66435b8375431d90d8486c5435b035d80de80e1f070f02d990c92852e269508e646bf24a906bfc23990d6a94bd1adf08e6429f05318121e9083444381bd51adc06ea0acb0401436121ad80d9a06e9095404cd847321be10df486b6035c01bd01b0e4a82080288e642db231d90b32059c059b8243d0d848d8646c3a1b150d6c0d6e035c035d80d9a0daf036f01bd00df8070506bf838981ade06d6037d03878285004164324a2e59105c06510257051d416ce8a570297014c0196c94820a14a10c80838058c031301ff80ff88505057f8315c25e404e8027807a982db21ff8174c05f203fe21638086a0505057f8315c25e404e8027887a983ff0162416be145a42f9013240ff8863a421a81414289c8aff022d011c519cc8ce74330833180d3006b0069b02bbc0c848c2715f504014218810b856fc10050b6c840a0417050a0172c84ae0a14a10c80990041c058f811c90ffc07fc428282bfc25e407a94a1602999196c8a2e030f0315c160c079147b322b7d09c4088f0a19811c508e088b702330119020a4902911ef0ce64969a198408cc068903468139827cc14a40a4204e809e11425099b05b6444f02f1c921416d90a10050a029501318186e0cb645e302e590a7c2ebe080288e6463b24ea0241e858909f1a16640b380b370487a1b091b0c8d874362a1ad81adc06b806bb01b340df807050713035bc0df40e1e0324a4fb0082c93f802662265d0a54084608570cb68200a1ff80864041d04cb213f80a10050a03d4a1ff115fe4bca0a7c42ae0ffc11c00266213f80a10050a03d4a4c483fe42af82acc100511cc93d60487a1b091b0e86b6035c01b340de80d6f05b3214c08fc410050ffc049a0841a1bd10dea86f6490021ad81adc06b8027f014200a54052c035a8385c0e2406c106c701b280e200d9e03d4a4765080285b6463b21ff8237a0416421204700132e895702eb01e450ca004e20324a32d9160c0adf4447810d411764d32080285b642f284a7d0b1213364244012680b381083437a21bd50dec8def435b035b80d700d76035a81b540db40dba037c0385c0e240d8e06e301ba80e0c071006cf01b8426b0138242ea04ab4099491c0082d040142db21ff8172c8bde02ef02ef80bdc1230456fa1ff10a52088f09ac81059084811c00216813290f3c92364270814841ecc8500021a84d989ad43398238c11c90ffc087f0222811410f228cde49698198408e08cee023208f7853f056584439259863b21ff809fc05080285014a80a5807a949a4832d80c92934a269712d308e3061c0ca112370b6d040142db21ff80bbc0b0605cb22b7d174e088f02b2a10d4117604450443811c50f228416427101090969c23990ffc090f4361236191b0e86c5435b035b80d700d7606bd81b341b5e06e2037481bd00e0a0e1f06bf81bc01c4c0d6f036b01bb80df40e1e0988213f80a10050a029801ea50ff88b6642cc82bfc086a4bca080285b6463b21ff825960b6642cc82cdc0c92857809730105925d00b9642ea017c8174c04ca43fe210c808380505057f84bc80f5289e6427a213a10a520c57196d0c2e045d811c519cc8ce74330833180d300d3605778afa82db22278921c10050b6c91c0026521750172c85de05df02b7d085a16220c7486604663a19840cc806ac0359018c5184e190a19cc86744330819900cc00670082921104228410050b6c8c76452b814b816be12b2420504700099485d405cb22f780bbc05ee065b04ae4324c1184279422780ca08a7e02b2a111909541872119e11c2080285b6444f010592488840142db21750174e04ca441b856584732375d0dd886b606b701bd01b0c1083121f04014473216d918ec87fe0920a495424e6090f4361236191b0e86c5435b035b80d700d760366836bc0de80e26037d038780b628b67459b8295c0a5c0649465b218780bbc0b9642ea017c8174c04ca43fe210d40b1c041c0282813d022701ea60b6c849a02ce0420d110e103f037a21bd50dec8def435b035b80d700d76070b81c481b1c06ea06cf01b8424b28529091821778172c8ba70acb040148e8812450838132a080288e64298014b016ce86f4437aa1ad81adc06c206c701ba8121e859c04438124508441596172c8bbe02270adf8200a23992458090f4841a1bd10d6c06b503768377c8e2c2e98328431d90c928a4644fd2273d09dc194218ec8a66465b028d8324c10050b6c8c764361236191b0e86c5435b035b80d700d76036681bd01c4c0d6f037d038780b628b67420b22cdc14ae053008e00192509948cb642ea017785cb4100511cc91f409000420c121e86c246c32361d0d6c0d6e035c01b340dd80d6f23f10401437a21bd90d6c06b8035a8375c1b3c04cc44cb24700083a105a080288e642db214200a60052c05b3a40fc0de886f5437b21ad81adc06b8035a81b081bae06ed06ef81b041b1c06ca06cf0243d0b3811c942e084750132e91c0020b2221c8394100523a211ce082d0401444381084248c100508140967422281188248c10050b6c8b9648de810590af00a96056fa10b42c2c10050854042c15bf040142570221c839c100510de41d6080288e6463b222782282108308a18418422c4113a0304a1c091c0e86b6035c035f80d840e170389035e81b3c06e608ca816c516ce859602980243d09988817040f010e50a8c0558455f056c8200a239918ec889e08c182d990b2c0b370487a1925102e081e022702b7d160c117e065b214a8266410050a6004cc44cb21074080288e6444f0459d0ab8090f440f0113808728aae15bf04014473231d9113c0a5708b3a1570121e8649440f032d9089c0b0615bf0401444f015b115bc885e089d04014473216d918ec913b42cb016600e9c056c456f22178178e115408a406098200a16d90e048e06435b035b80d6a06f8037501059172c853e0ac3089e081121be51adc0d7f089d0dd7485306ec837a237b90d6c06b9037c01c10851444c9204490860df108bb0617011c50c62867646678d5f8200a23990b6c8c76444f018250e048e064703a1c110d6c0d6e035c01ae41afc0d97036d0375c0df00e170389042850d7c06dc037501c401af40d9e037301c280dc00dee045781160102e081e047d0434821e490fe05b3214b80a6004390266a113821f60adf4324a2f1c0ca085d6172d0c76459b819250b6c889e022702b7d178e04c04583028380a4213f20b6c8c76444f02d9d0b628a57029802cdc08720649421a81630099a8cb6425102f18172c89570256817581cf48e7f431c828981176050203aca11c5185c0ce74276a3318346416d918ec90c505b3a16c514ae0b370324a32d9178c0b96453d015182ac416d918ec889e022702b7d151c0aae02aa82e5909808a0e0266a255c095a044602b2a2d7c166e0649451b8148453342b7d086012620b6c90ab03150b9682570265920fa2ebe160c15b20bc415b20d6c0d6e038101be42044182611cc86c2037c0243d2044049a02ce0182516cc8704435c8dee821c84ca833083378228429f82b0c10050b6c85ac030421c090d6c06f80811229b80a701586210815b20d8486b60381060885a70649824d016705b341be51adc06ec02d21061828510778200a133514cc883705af856582840c37832e0642843704168330868d84cba1070248c10050b6c889e049f024fc0818081f021c8997859b864984ab82eb8088c159612ae04ad146f056c45830cb68200a239910f6087e15bd08e647ff839380e92243e11cc8f77039403a58487c31d9180e07960c93040043ff01dc41f4c10262040103f0811060a82db217c00bd82e5a0ffc0fff0272013940f108ef6426b2135109482fea0df086fa435b01ae00de80d87038690198200211c91ffc076c07bd81f381f9e40ae0800847247ff81d980f720f8f047ba10250cf08664198f05b5454f029d80b0486210b8105b642f69007838121c110d6c06b903610385c1bdc08e6463b22d9d0b688b3702ce019250b50243e0b6c86b5435d21ad81aec070206fb818290c108bbb02f88b968200211c90cc00cee0204a1ed81f2c23de

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18453 22548 == neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18453 22548 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [27, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = false) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 65, 73, 85, 152, 174, 193, 212, 215, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 76 ||| pos 87 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b36 b42 b76 b87 b96 b106 b107 b118

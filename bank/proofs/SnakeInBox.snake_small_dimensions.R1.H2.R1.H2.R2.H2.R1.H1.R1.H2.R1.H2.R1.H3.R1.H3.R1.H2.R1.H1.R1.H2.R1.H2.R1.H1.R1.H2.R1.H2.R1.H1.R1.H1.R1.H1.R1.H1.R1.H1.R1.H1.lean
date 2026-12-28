import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 1275125763))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 43432789794823) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716168319113) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 1499191) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 127008023060679) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 57730333745221) (.fork (leaf 48933703852041) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 130306960629957)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 119311307415701) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106505241) (leaf 103972048137830297584173080))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454227529)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627415068771)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 70926084153425) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 136905641205973) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4210991)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (leaf 4227421))) (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4440461) (leaf 4407695))) (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4489661))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (leaf 4424157))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4522463) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424173)) (.fork (leaf 4440557) (leaf 4489709))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 942099))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10939990040) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 16308928564)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (leaf 1794107))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 1990843) (leaf 13423370312)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 116561923440716)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 15772254284)))) (.fork (.fork (leaf 16309125196) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (leaf 14698594390))) (.fork (.fork (leaf 123159664394326) (leaf 15772336214)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b09ba4c223c3ffa0c0104ce82c642e32088f059c826b44a931f9b062d8296c19560dab0bd587f1c1d0e22a105e38ea2254930e9d04de85d6244930dd30419838cc17a60c33049987b2c1c5608cb1bd88d3825f130e9d06598abc417a6170311084ce26133a1fab1544821ac1bfa16fd042385f7253131fd307054c62612c2088090c4c894411693e89845182e125d130dd305e982cca4d130aa907144ea266a620c9c9544c22ac135635510655836ac3d8e0c271a9888a8251131ff9060282d3a41130e29060e8f0c25e130a2d06df4dc26133a09ad054e832746a6223098b7e837f42fb92d09840083a7414b221c1052e8ff441101210985a48352c2e960bd30619826cc18e628089904c7c542e760cbb065585eac6c621f6b07584a02613922b1105f8821227fe3080506fb4bfc6107a0dbd052e49fc61d3a0cfd047e8297267e30ad104e448fc616920d4b0ba58232c17a60c330499826cc18e60e3304e48ac445a220bf105c44abc619660eb305e9824cc185617cb1338493c61802099d058c85c641c7120f18f68830c27ee328510fd94bdc6142617dd0613836ac3f0d2b71848e87c7266e317630455826ac19560dab07138309c4ea129718bed889c42f4608449f38c7db41a3a0e8d06e6499c66f6209c29d38c36ac184d2a7185d6826b41aed22718b7585f6c11121f849a38c5d242ec60e290bb4838743e620a130476833426f630b630ba989b0277631739065587e6a67632f51050948ec63daa0bf104da88444109125b1867482fc414d20b730bb982f4c3fa609b30be98b44410912ab1846c85de2656309ad125848ac61baa08809e58c250c3ef12cb187148d2c62fa20ab09258ca2042f6a0dab053d4c2c6143a2fd09058c5cec19760abb065585eac10d60c1b0fb58361c46013d31852185cba5a630c1d05094d4c62ec60d6304b18324c62630c530509484c63e5209c89f18c35245bc228809b18c30042e9208ab060d8c8c62e820a5107144f0c615da0a129618c30cc1315343185a487ba415d209c89418c2d147e41303186f5832ac2fb53fd1854c87f625fa31f6d07144df4645c209c293e8c7ce474222bd18bfe85f7267a317ab04c348f4619da2fe09ee8c30043f8e0c270655836ac1ad609ab07588fb4612a217409768c20043e420b211a004eb46153a342105094cb4613fa17dc9168c327479a30a1d07144b3462e921763065282a9451a30e290509883461236086b05134bd4619561fc69ba8c2c841101275185c98284a76a3335105b14ad4617a6335186158c88246a3080119e0822025aa30eab06354d546115609ab0655836ac190e0c2718a04f9463ffe16e704468385a4ca3090d0b818a9461b6a3ce104e1489463e163c518fe983a2a58a30b6306218eb04784208e29428c2f4c3d95305195888312240a30c011150836ac1356174104a883ac41ad61f6b065585eac3f8e098716504e6461356174094c8c2f4c13653191871487c546d420c1a9748c36ac13553691852185fda4d230a430bd74ea4618d21ee49548c220413e209c89148c3a7418060b629648c220417e22491873882722712308e31448c24cc1255309185a8838a24123080107388220414aa08a1075a4ec462d823d109588c2d242dd20ce904e44f446141a0db49688c20041cc2176104404e44610020c6106b082202422317b305198322a5c230e390bbc82ae411713a1184ce87ce418fa0e389108c352c14b93c11852e82f4c1a95341184f4823841a1a0c309408c2f4c141530118bb182d0c70413fe1864182e4a5fc31f6b163085eac11da2be184c382a7267c309a104a448f861b560e1b07144b7861b5617ea9af0c3a84156125e18bb18306c12360cab043585cec190e0a270f8a82a74193a08ed175048b86136a3ce186e5830cc111534e1852e85c0c138538e190c0838a251c30b5f0ba885b3a41c317490bb18386c11760e87061388a841c520c9d0fb4838743e2a256186c98284a72c30c2f0ba887afa62c32ec10bad485862e922ba10758835ac3ed60cab0bd58306c130e2aa09e30c2db4186d2c618ba485d8c1ad61f6b065585eac18361fc704c3838a414260e1d064e4ae8618020aa11d1048e861b56176a9ed0c269414252da18600826741d2a0d9505af833b4153a22210b7a4ba8612a60a129b50c32ac2e7526a186d583a1a75430e1d05094aa861c521769064e48a861d0e0c271650ca004153934a184ce87e1c1b8e17dd073187ef41ac53f2186008267416320ba7042b8343c171e17b705028284451020e3906d58316a5243080105a482204139217210574830c24c4316e11d10c5f842e812a218fca835d264430c430471488865d821f7a9e10c5d2c18660e2a9a10c7f1c48430cab06434e08611260e829410c3aac2ff5302184cc82c1240430c0106438e104195609e104088db0257830e1305094cf061d3a0b63060188b025b83099d069e87cf41ac539c186d2823a25383080105308b60243830c590bec4fb063e3a2ec1875582a1a6d8308ab0ba049b063ea608e29d60c3a7416c60c0315a048b061d3a0b6306e9820cc1c660bd30619824cc3d960e2b04658310c11c6324115a0c7e0c14b9334185a487ffc133e09c896a0c5d242fd20c1907144e5063dd20b9105184c50650020c9c90a0c2c8c2fb93e4184ce82ff43dfa17dc9320c2d2416c616c904714c9063ea60b0304e14f10612920d490684891063ee217409c20c2674190e0e870655836ac11560b870bf58316c2fba0d490f7e8ea042e712d8185b0822026b03080105ea85d341c4209b498c0c35ac43030cab060d4fa0614ba08810465824cc1c653a8186008267413b20c7d0ba085f043e7134818b81825d249030aa9054e4e20613fa17389440c309c50023b009040c3004135617eb0ba08242412913b018bb58386c1d0e2301875882ac45a031749064e82a742ed209a907144c406195608aa9080c7f141c8a1ee49700c5d243f360a5b065585eac18361feb0714828241291340184fc839e248030e2906e885d0250031763056987b4c1425) (ReplayFast.packedGroup 6 0x21689a0ac8324100217030fca822d417ea0d2106ba87d04110127e59d808f8c41b56177104d585fac4f3220c49af2c2d241a520c509cf2cec045bc2094898f2c5c2c46ca088a9f72c374c10660e3305e9830cc12661ecb07158232c60c92ce585b187c0c49cb178304218bd9251cb09c30f658839617a63f6586a5883225ecb3e6504714dd961d3a0db517f8826d256cb0a5d05c18238a46cb0bd306198352c18560dcb18324e596133a176307018340c11f13e65874e830ac1c560bd3061987b2c2e9634e09132c5d24133a0b43070e85da4633208b9144c4c1961d3a0b63042189ea25f4b0959052e4de962eda0a1293d2c2674634a176295d2c5d243d8e3ea51c704f696180209ab0bf5825241a920c0912204c696178617c307314fa962e920dc70be3836ac10d60e87040d832741ad209489652ce81411c534a59f2087ce2494b1fa307314e296715209489452c92041a9130a58ba288296133a176312928bf14178617c304fb8274c175a3b0107318d4961b560dc69292c5d24133a16dd0f6e85bdc13a60bad1d80836ac135617eb04a48352478d22c8506b587dac195617ab060d8261c51520e2897e2c5d242ec636851862825dc3ebe09d31fc28a20446723e3106d585dc42fd60dc713cc8252415620e6907148306c19560c87054e832742eda1f8d05098314c1cc530c584e98fd12418b3c6904a44fd167f0a288106d5826ac2fd60c5b14a287edc1b9e3e3104a485dc44f323c6894a2c3004448a0c251a0282ac41d62212906dc85d041b420e389122cde141aa22c8507588f8c416d61777075587db46ed13f858f9682eb42eed37858ba48ba142eee1f2d13cc882c45f320ab10f8a82da41c520c1b1b14832ac56b22cd09742c2eb47a0936858600826742e320e8f0bdb822b47e413c858734838a2590b1749045489d62490b176317ec8f6845ef130858ba485d8c1ad61f6b065585eac18361fc7065d8ea641c513d058ba48a2047c6221a906d5838a4505217eb060d825246c0b0cab06b58f1a2740b1f0304e14a8162e923e3104a4832a478d234058bb187dac58c217ab06c98af82400b08ab060d890025ff30c0104ce835ac2ed60cab06d5822ac170e0c5b0b9c87ce417320d990bee827642e813ef984d58316c6df317390f9c8336459d12af984008b44456220cb5042a82a3411021ff1046682124128a0ca29fbccf0443d952f799bf487c5464120cbb05e885eac6eb1237986438c40443b12d79875582aaa6af30a9d13648327272f3176305a1827941b260a9d0643832ac15b609471e584a9e62e9217630509826943e2a27b905438261c1d5617ab051d87dac124a0ea9075849ee62e920a9d064e836a41c3a27389edcc5d2411da0a9d06438261c195617ab060d87dac15620eb10be88c24275730c0104ce82d0c2fca0ad314008209c5fb20eab0b8c87c6419ba16db06a38f2c26e731723073149ce650720e289d9cc28d43f692b3986d58316c49e123398fe38289c1956086b06b58321c12362300989cc5d8c134a0853062987de4193a2421056d4a8e62ec608a504d18ba62787309c30b8188322687309ad121cc7cb41c7d38398b9685dda50730c1b0492832ac18753fd9972c8265a5fb31fc706138289c19560dab0435835ac1356091b1f344d7661802099d074a8265469b131d98b9682f9a43b30c8704c3832ac2f560c1b0fb58f9a255b30c87054e4cb661c4a2d98916cc5dac4ad20b5107584d3661abe24b10b9687d7a51b30b990bee4c36610020b4906d885ec42e0937598fb582ac24eb30aa9103483ac256b30c87178c4cd6616920b630562824125ab30b490fd48ea424ab3371905b58bf841d560ced05a88dda25cb3080105a4836c417621788952cc3274153a0a1d10444f16610020b4906d885ec4160938598bb187f1c164e33e8902cccf24143a355097cccec045d22301893ccc7dac58c217ab0bb68af82473316c106244f66617060a5c96ccc2bb4172535998b9d8c4047333262106004a6661b56369898ccc5d8c11760c27174ccdba43e29369986ed820ec7e313a998509836943e2932998ba485cec15760cab04358306c1b0e22d0944cc33e42ef2097d04a14fc661a0a0844978cc5db415393719860082ac41d620bd11f684cc6650d20c2a918cc267418360a1b070d832ac1d560dab0fcd85b6c3fb60ddb0fc3838e41a0a0b99055c821142fba0a7d0fbc4d066133a0c5b0fc389f425033172d05474c06618020ab110948bfa617a217409bf4c3a942fa21f151a5482ac267d30d53050948fa62ec60deb0bf5832ac1b56089b0fe3822ec11d21f15070e8dba6144a0a129374c3004102209e10ba04cba63d9609c29174c309c786222a09674c36642e8134e98ba4822ac13560cab06d585cec45422f6986d487c526ed30b1b05d449da62e92176306d48389446d32d310f8e4f5a62fa208e896b4c2dc42e81356986cc838e24ad317490bb58386c596131698be8838a242d3084304714f9a618021749055883ac417a217d119184c9a612920d491e34c300415620eb104d0837042e81286985e985fca60d317510758481a63ed633d1054e4bea61426176d0f8e49ea611c6324110644aea619b2173899d4c2b642fb923a98ba487bc41cd20b85042c82be273530a7504fa4a6a65b8231a98b918d282435317491070836ac2fd6094906b4825a4193a1f151e54c361c10d60aba9a54c32ec2f561f6a9c54c25a43e2928a986b4832726153099d0bda821f418e92f298ba4822ac13560cab06d5837ac190e0e1b06a489a2415392529857882ea272530bb9043c8c4a6117a0a829094c39441d613e2986a48b784454136298bb18306c14360cab075585cec190e0d3b0f8a8327412a60ba49414c5d24115609ab0655836ac1ad60e1b0758835441c5133c98ba485d8c1356355106d5830741c360c2711508f0c41c513ec9840087d84631136c9860285e9a4d933e411a984eb2667e208809564c21ec14f60e7b0655836ac2f560b870fe383a1c178e37089064c5e0c14b93f4986198bd261c56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b11b28292a7cfb0cbd173ec5cf41ac5367d860087c342e620cd5064087f4244fb1f5105d44f1f614860cae963ec7f1c7e6a0cab06848a1f61bd60948983ec35542fb9207d856c8e2027f7b17d50bee4bef6170e1f870423832ac1b56086b06f58386c3f5633749adeceec4170d25bd85c28a624145529bd912483a72637b0c010ba08f8d464392ebd84558a034155526bd9c0e830044c7a0c8105b8835241bd60beb0bf5832ac1d560dab073587f1c1636176b045d87c54527a17490bb18338c134a24f504d487f442e61293d8bb18284c15da363105d44b8f612462dc105c9498f62ec6239d161e8338c613a0aa315e64b0f674ba3add18ee82bb46079283d9210822aa607b33dd0684880843dfa215d0f8e85eac110e091c99eec30042e823ddd845587eac1956086b0fcd87b1c483931dd8bb18a3b4142617710fe389b766d2a0d489d6ec30042ec6094906f585fac10360cab06d5821ac115609fb040382c1c3f8e0e870be385d0414260aed0f8e824741b46295d07318348c1d19295d86d1820d43f99215d860082eac14b6174104ec85ce274bb099d0bee8f5b4170e17870fc38211c15da0cab0755836ac10d60deb064385c1c1c361fab06a48e8341291239d84ce83974613a3d6d049182bb4433a2b0d0731486765dda2dc105c98cdc41c4e09270693832ac1d560dab060d8331c17d637f510f683522613b17490bb18338c491a0a53062987c5411760abb06d5821ac2fd60d8706a482aa43e39291d86d58c47618b61f8714f64f8763e2a2e1d8b9d822ec4c3b0cab06d582e1c73d9321d845587eac1956086b0fcd89076108e37ac9c0ec7ffc78da17710bdf4807618021ec706e385f1c19560dab0435822ac2ed6081b0ba08cf842e6125ed98f682d8a73db0c5b14f6c371c6f5931ed9e0a820ca43db094913da87e8a5ddb0c010f6385f1c1956086b04558331c1036174104a48342412121fa29476c26742ec60a131eb687f1c184e0e5d0655836ac2e8e31a891b6c26842e613d6d860085d8c14261fc704138309c19560eab06d5837ac158e09ab10408b354129222d50fd14f1b61a922c6d86f587fac10360cab0bd5821ac170e0a5b0be38deb6133a3e41134a8258c2e720b7d0bee4f6b6133a176305a1821e417720e9318944c6b62ec60aed05098269419722aad05a74eab66eca09c29556c5d24133a0b430576826a47e5a312905dc4e2b613860d751e288272a415b0d5105d44fcb62e9217630576826a41426087904d2832e2465b0dab1e96c5dac3eb608bb0b9882ee412f21f149896c24f4190a16cb05198302a6c5b24e505b1498b62ffa32d09d16c5d8c1d0e0c271d5087c72785b176306f58381c190e1ec706a487c744f9a0e629fe6c5d2419520da91f1449f3619261f8d06f64af362e9236cd06d5893d415521f6d06a482fac10360eab043587d1c2f8e37389b66c5fac118e0dc706a48bfd41cc522cd8bb18c3344d1a378d07318324c56723e8c9866c279447ea17490bb1839a41ad23d4d05498364c692a0e629ea6c2d0c589a0dab057585fac1b8e0d49073185bc43f1a1f1d0643832ac15b609471126ce1642ef20d429626c5d8c16861edb05a38309c3e4e177905098be361a860d529bc6c5d244b1a0dab0bf58252412d20d690f8a8f2a43e39258d8ba4822ec1d0e1f150fb487c727d1b1763045d8309c7531268d8ba48371c2f8e0dab0435822ec103638a49a46c25a41291248d8ba48b35474ea0dab06a482aa449e92f0d8bb18284c3f8e280d04134ac362e921ec706e385f1c19560dab0435822ac18360b0707438206c1a92094905548e8364f6a2b709506c300417420a889106c2db4781b1f0d054e4b036143a17cd1206c36343e39380d85b6821fa501b0cab07558321c2e0e2b7097fac5dc42e4537f586a48252477eb17491bda8820267eb0ead0bdf48fd612921feb0bd58296c49e125f592108327273eb17990ba04a7d61b5609ab1e34487d61802174905d0830241c520aa90654893d41b560c5b0fc38d3d67c821738927ac5d8c11760e87061387c545d421f1c97bac290c135d377586b58bfe476eb0cab05c38f90266eb0d4913da825227aeb1efd04b14b5d618021749071482a2416e21eeb16bc85d027ceb09a10604838a4115217309d3ac26741bd6081b0655821ac170e17c71c6a491d6133a08ab0fd5832ac10d61ec704238e3526f6b0a09109a49ed61802174906848a4d2676b0953048e48ed6578208e29edac5d242ec60d4904a487dc416e20e2904b4835a43e2a1f1d135ac364c1bd93ab584ce822ac3f560cab043587b1c108e230904b14e2d6111a2880945ac371c59aa16fd04b14fcd6180217490fe38309c144e0cab06d5821ac1bd609ab048d83524129229358ba083824426b0b7107144f8d618021ec705e385f1c195617ab0435822ac170e0a5b040d85d04694a17c106a44c0d62e9208ab04d5832ac1b560deb070d8af561a9209490bb88f7561c120e2896eac200416921fff06d882ec42f621797049b82cdc116e09b71faa4eb562e5a0836956ac22341b563b00916ac34242e813cd593508327259ab099d0fc38371c71ab17dd04b182cf41cc520d5865582e1a7eab0e9d04e985e0c14ba0d4b05a585d2c17a61fd30619826cc2fe61ecb0705838ac13861745114a8a954106e2f9513f24a956132e389517ca8ec041b5630551fec881541aca2994982ac25147f29205586c28fe56572a175697cac2d8c3e1a17d71dcac210c46292b9584ce8316c3f0e0dc7134a8f9042fba0ba304b14a65616c61f9304718244c61292e9598108355a6d2b0cab06f549a56133a34a51f2082af41ac522958f96820da792b094507424b2561a8a0d569a4ac371c492b26a10f8e4e2563f4a0c651fec4c2562e0a0d56904ac36442e613f1584e18a9441b960ce1061985cca562b09830bb682e4a462b1f0304714f4561c5608e2968ac30ac1c560bd3061985c2c2e963764908ac374c10660bd3061987b2c5e9209c2950ac275414b93215862a88ac2442b174b1e0ac30cc1c56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ee11cc84e8ae1ca217409515c848c1939322b860082b8417c217409615c258c68573bcb06b1490ae12c6382b9ae58358a505717eb06e38252412c61ef10f9187d324f9717711c114ef2e133a176307518368c68853dcb84d589ba4623935cb84ce85d8c16460d230bee82a8c14253ecb86918ff825d97099d0fc38371c12c60d6306d18850245970d2305094f32e55122ccb9ccc8d32e523a28809265c30943e2938cb84468357a51971ec705e3832ac2f560b8717c54dd2e1802099d074a8265465620d5e91a5cb62c4fe13d4b869182bc25a970d230faf4d52e2ec62e1d0f8a8389414261fc710398309a5c973c4b0f8a85d242ec60e2506d48eb4244973421054e4f12e2ec6173b055d832ac10d61fc706c38284c15da0a9c97c5c296c6f173e4113458d29457173f830b9c4ce2e14ba170315104f62e1aa2087896c5c232c4212258b84998e62e1c662d1094c5c30041aa23e8a90c5c35c411013e8b9e9685cc41b322fe89345c7b1c76ea0c0104ce85d8c3d8e0bc7065585eac12760b870fe38296c142617390f9c838943e2a0ba51985c336415b23b829e85c37c410912d0b917485d8a6a172c851f184942e13f21ff705fb893c4184a0d5111968316a6c17174905a18386c3db60b4707148250c1d4a1f789a05c5d242ec60e290b788246c10d60a2705098dfce1a46176d06264efce2e920e1b0f6d838a41d4a17d1067c4d7ce3d8e17c70655821ac11560c1b040d8cdd25de7099d062d87e1c51b20e389579c7c74190e261d07434f3ce6eea0e510b984d3ce61660ea518cc4e3ce2f560a5a9479cddd42e6130f38752838a241e717d91b398be925ee717630fff825fc5f7a2c7d16368f9041426094906848c5cc7c6a092306b14c5ce133a2fbd16398368c2fb93673840085f647fa23d429539c7ecc43660bd30b818cba258e72fbd06848f9047c6a09629439c306c1c3620738655836ac3f361ec70fc38deb2776717491ed285dc41c5123b385c18be227b6708a51bfe87c5412922de1045d4a6ce58da333304a4486ce1d3a0c73061985d2c7b3126b38bb18226c19360cab075585cec190e08270f8a895843e3928b3845287e12616717490bb18386c1d0e0c2707148f0c43e392b33865587b1a66671749050488f8457292d33874e8e34c3df209f906fc82fe419ca086504b285d941cae0c57176983a2413a622fd18818b40c58da0dd70beb8355c129221d306ce87e5453a617571ae982f4c1666170b0670836d26ba70cf3050585d641d0929d384528aff46ff921d3874e883945aa52ed39fec836cc3fa608f30ff98ba541d3a0d571e2c828f42e0924d39ca98bd4a71a70bd904e98e54c6ea608e517a9cf98c5ba937539f318b75416ca37b1061582f4c1aae2d538fb985fcc13323c589ca9c7f7417b234a317b18878c722624e3074e8f14c1cca2363164a8c24a78a7389304cb8968c11c21f0d050285f5c2e061f9504e18272c1b961fd30619822cc1d16094b05d98222c7fb208b50f6a828dc523a0e8706138ea4c1cda24929d49c5d8c3ffe1f1d060e8284c1c260d6d1249cd7942ee9389387448dc4c61272f130b81820c47e292f138f8685f5a6e270e9d071e820f4187a09c304e587f4c3fe61f0506ab4944e50420bea9c89c5d2410c2262306e5830cc1766088b10d18265c1a2226e906eb822ac13560db504da832ac1b5617950fca837ac17f60c87070d820dc2fae0b6d0f8e87b54146e0a1d071485dc4149a0acd07244878e2ea61f5305b2823946f622ec3061583a2417a60b330b858e38c49c7088d06eb4e38e41c60db504188338241c70e9d061e8bdf25ec720631ad1836ac18b61f8706e38858a46c70e3d041e830f4138609cb0fe987fcc110a0d5690b1cdeb47cc70805062b4b98e1802099d04d58316c14f61f870bee8c2a413fa08750fea85df42e820821059c4818e1802086119d18375c18220de11ed185d02674725a313748f68e13560dab1ad1cf70c106d25a384cb8868c5d4631a384728bb0a43470b890fb287e225d4709b305d985ecc17a60c3305198352c1b960c8b1d564d28e101a30a30488828341bad30a385068375c1802099d1891836ac13560a7b0fc385f7413fa30a9043a87f542e820b55041b4c48e140a38b49091c5d24568617629711c281445fa2d029311c270c648217030beb82c341bae2d1504218990248471f711c11c38a4181217409811c2674548637c3183e831d26f870c0118548a90c16aa087511e1c7f542e813dc38ba485d8c1c360e87061388a84193a176d0fb688d0a5d8716e51bd8830ac53223fd89561c327419da3cd09161c36ac79871f8706e38a50a698717490bb182e1c3f0e0cab06d58321c1c360c2711508327456870ced047688d0e75420e289ea1c396411012d4386008ce244a871ee10ff085d025287099d15218a2d41ac60875063a835f4197a17dc9521c8c241339324384ce85d8c174609a31a21c5f7412460a129c21c2d241a3e0dd70b73827227f070c0104ce87b642db23b839cfa85f72570717490bb1838a418360a1b065583aac190e1707064e8273418a6091c9741c5d2412d20e291b028306a55071779045c826e42e613c8385a487b2c13960bd30fe987ecc12e621309041cb39413853f039e20830025e070d8306a94dc0e53fa1f149381c360c19f13b0384dc87c52560708b51981c7e544191230387108248417092d038f868838473ca3e3117f08a7d26207174904468e2d47c6239e506d5826ac2fd63c691502835ac435238e09a01c267418b61f871a0c881f451b1200386558e1627ffb176306f688da26ffb174905048229463212bfd8ba48282411b2231907144b7f63e0617129afec5d241ad224951ed24a7f6676a176298fec3a9444ca1f150f8e89ad42ec526fd85b18238c2f063e64997ec85742fb922fd8ba4837246af92cfd84ce834f4117a1f389c7ec3a742f061f431510829727efb29c110784bdf63e6e0d57186c8cc644c812b7d8ba485d8c1b520e25189887c726afb1749135e832a478d9297d8fff87f3a62fb) (ReplayFast.packedGroup 6 0x3ea695dbc821c733208ab0555826ac19560eab06d582d6c2e760c470f638389c2e0e0d5b06138d89c3e2a31ad171e893d2596f1749070d8356c3db608bb068387c1c1d0e0b47169b8ccdc766f0e29159bc3a9444c933378ba483724184a3702969bc5d8c69e61f1d06718269449960dec909bc2d8c2ec60bcd060e8284c1c262168951bc30042e92099d05468b25c1d2a099505ca836042d9e172f0faf87cb461ae0849062487bc414e23e67046f8f35c7b860dab0ffd8281c1b8e094d052682f343f9a0c630fb6828746a6220d107144f35e4d2e0dab0ffd8281c71af0a4d068e82f3261af174905b185d8c12ee0a1119cb8237c3daa2c570f78825241bd617eb0655836ac18361fc7045d8210c11c60e130509826943e2a0c25071485f4447d12c5785a483a7416c6174d0ff685fb4139208e304b687c0c2e260e6f051188322672f269706d582bac2fd61ffb0503825241a920e090bb88d02c5d2f0ea3060e837324d2f0b630bb18309c3e4e229786c18210c6f8d2c97998b821247f0a311718b38e66450e62e1d188e836ac1a0e0e8716538cf1a662f1ef11b0b8fe14622e31671ccc8b1b4129233c6988bc32bc1b9e177705088821a6c2f0c4905388f99c54ce099d14f3832bc1b9e0dbf10438e66411560aab04d587eac19560eab06d5821ac3d8e170706138d89c108e0e5d05fe8d0ac48e929e785a485d242ec631671ccc8a1cc623a0dab0b8d83a1c184e1f271cb38ed9c139209290714828743e3a176d0509836941d462f029db3c2d242e9217a90434838a4580e0c250fb6882b272cf0aaf104382f3a62cf09ab1d388fc9a7ccf080105a487fc45921266792488220274cf09ab1ccc4a99e3e5a0d2d06df4899e10020bf91e238a7046f4e2e871993836d4136a08550b90822026f4f16e51bd8830ac12560bd30499832cc2e160a730518826d43f22179114904869e63ca36469f53cb8745d4f0dab068383a1c594d3aa785a485c0c69022a210b9483142594f0c010ba489ba47c8e22fd04a48f6d470453f27845587eac1956086b0f638211c430d332797138d0c43f660c7305e9830cc2e161ecb0ba58eab2424f1ec704238f76a5c4f276b06184d89e133a08ab0fd5832ac10d61ec704238f9042fba096305518368c633234f307528a7f25f8f087304e44df1e5d3623b493e3c28445a6608ad041b4cf1e10ee20870fdb4f71e1a8a096e96e3c2d241d3a0b6319a38b91c17a609b3048582c2c3d9609c30bc18210c14ba174b0465830cc12660c730715838cc562208e316888312410920b1316ac882441391334796a388d1e4bda0b03108a4b51e5a2229469aa3c38cc126608cb10644a51e10020db5190a826d27c8f0bad16364b91e7eca0e9c9b23c20041d3a0db504da87e5410aa28869e23c84543e060b6304198a6f418660b831e8a4811e18021749050882eb47b962873170e8b1b47bba22fd04a4836ac1c520d07074383024717521878f968f90448552e87874e82d8c2e16088b05e9830cc1a960c2b06e58270c2e061f0315b24a21e1baa308784ea8fa02410f257b1bba8e6ec2fa20ea50b988d41c1b560c5b0fc38b41e457633ba9a83c2a6c1ab61edb045d82d1c184e34bb0f8a822ac3f560db90655821ac3f3608471a524b01e2e920dcf0f968dbec10c2399911d8822ac13561fab05e7832ac1b56086b064387b1c1c360c270423838a47c821f6d13b48358c1a4624f49b7dc5d2450e62e1d188e838a41b560e8707238309c1a4e1f2d1eee82d0c3eda1f1d05f6896c4179e2769060e893d451960d23171e8260c65b1257b8ba48ddd473760e290612835442e620bd119dd836ac2e360d5b0fad822ec1c8e0c2714c58f4b43e2a08ab1eee83664635a0cab0f9682eb411d6252899ddc300413560c5b0fc385d041b3234a49cddc267418360e1b0655836ac3f361f871f208d2942e720b9919d448aee7c822ba89e5dc8bf47baa09489a5dc300442b617489c5dcf6d42e8128bb9d16838a26177080105a487ffc1a020b01058885c443e2208910f648229c134e0b6704738305c1c2e0b17064b8ac6c3df209f9043385e9c123222db1ccc822ac13561fab0655836ac10d61ec706138211c500217451f208b6ac1ac609631ae582f9a7bb73e4116154b76e2e921751065885f4414ea0e290612833b417520a9d04fa85bd41106178d056a48b6e13a617451bba8c36c60320ab10be88a0a261b70c010ba48f9443e1a09e71c2d830b47bba2873170e8c4741b560a9b06ad87b6c168e0c2710adcd16c134a1f150612838a42fa222651e79823a42e820ba115414d16e2e92399b0bb14e16e2e92176304618360c2f063a9b0f6a87f9c1a5a3ddd14398c4741b560c270f938ba6c73370a1318cc828941d4a298b07144ba6e183a09a507518354a75370e9d164d8297454421f9510c44b26e1a960b4b05e987f4c15160d8b05ba87fd41cda0bed05f387cb455e52b1b874e824646dd6241b05a98dec418560e2b0ba282f4c18660a8b0ba58281478361f0d0bc18279c4cd60a5c9e0dcd4ac2dce38fd1c0d4906e5b56201a9c0dc5e9c13ce301b9bba8c1a24037174511f54ffae14160e0b05e987f4c3d960b4b05158c19247d709d305028c4741b56288115958caac535531eb84ce8b98c2ffa0ebd063a4dbae5b563a6b14754ebae19660eb305e9824cc1a960c2b0be58c19249d71f0311d98238a51d7399904d5836ac184e28010ba28d5aa4ed70cb305598abc417a60c3306a58222c6ec9356b9ccc87eac10d608471f208aa243e1a2b2b04f3899ae2e0629aa9d35c3a7416a637b10615838ac2e8a0bd3061982a2c2e963999048887eac2dce086b04238f90455121f0d0bc18ce2c13cd2dab8f9682f9a6b5731d90b73496ae101208489cd5ceecc1a9129ab8f868f94413ce2a210fca82a2c715a0bd306158dec2655717030bd38db2413ce1f0d0ba883ac41ad61f6b065585eac3f8e0987140088f4415392b2b874e87c3413ce362d0f818a3926a5709ad1295cb50c559222c31d804c4ae18020c2717ec836ac3fc2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86116ea87e54116a09d30ba28934c1a5a1ed5051b58f06132e0e1905a289f1abb8322671a7782184403e0a05060085d2412325ac104a0835043f620871041482adc176e468106cb82d1414920deb065587f1c50023e46ad60d530415ca37b11e23830ac1c560bd3061985c2c1516174b1a0a83a72a983174504ce85d8c74be594104ee83774178617c30bf183a5c13a61f2d073187b1c138e0dc70be3832ac1d560dab0435822ac18360907045d83a1c10362e4f2340827da9a830d6b0bb5832ac1b560c1b0bf58e6aab2830c010ba49290414820e41064882a4414521f170b98835ac2ed60cab06d582e1c3f8e0dc714008861a9483704105c782b7c11fe6840a120c22b42e3a0c8707438261c19560dab0bd5822ac2fd61f6b19345a1068d02349f047b5c10699026040a820c7cb469956041a340825dc2f6e16f704e99ee029f030cd905e88bbcc2e7217bd057c5ee061d3a56810f658272c1b960bd30fe9830cc1a960e8b06658222ccb022b02aac0cd2ec12496581840083a7416c60d3506908275463de0a5d0fa0833042e06093d0bba8344c76a233c6ab40c820c13f233c6a340c3a745a22176106e9838cc17a609330f9985c2c151608cb19818d87a99030c0104ce85d8c1d1208ad17ff85b743dba0a0307018340c3eba09e304e99e404410609f905d7830bc585e0dab04d5827ac2fd63da506a4825247e063bb30fb88286c4102174107558a83417a216db1cb25e40610021749074e82d8c3ffe1ecb04e58372c17a61fd3061982e2c3f160d4b07458252c1996088b05468e0bc1b560e1b07438db7c1a6a0d210f6a8275463de0d7f052e87d0419821703049e85dd41cda0d1306b687c7412523cd097ffc274c1802099d136f83a54132a0b9506c08ecfc13f209650b9785b3c5d7e23bf046f8c3fc116a170b0f8582f4c3fa61fb305c587e2c1a960c2b059582a3461ad30ff840083a743f2a085518f78388441ca0b490ba483a7416c6170b19df85e0c14ba0b4b0ba587d2c3fa60c3305198212c18e6178b05468d604119a0bed0bf687fb43e4608e304e48384c12523c2d06c1832ac70b20c1b18794cefe737e0e9c91dfc3a74437e08b50fca8ce5c737f0e2b061985d2c419121bf8b8582f4c6e7d2ebf840083a741a421ed504ea8c7bc11be1f411b9f82f4c151633970715830cc2e960a5d0b8189cfa6e7f0c2b19cb49cfe17ea2a209d9fc20042e920e9d05b187ffc5d0e20830f658272c17a61fd306a5830ac1d16094b06658db7c1a6a0d2104ea8c7bc14ba1f41066085c0c2eea093d07368308c1a260c4d0471835b417f617fb0ffd85e4c12520cab0755836ac2d9e0c1b05f58c664691a0e289b6fcac0c1d3926df860085d24133a349f058c85c643e320981066e893c448be1f9b052d8820c195617ab0f658306c3fd60bd306a48252417161f8b0bb887bc4151a0e29070488b34131e1f230f6a8233274bf351f0faf8b17a64bf0c2b109b4897e1b320e51063c4b17e5e3e0e8f142f4917e13f238f70ffb4a17e7f3e087f1a4f4817e3e460e629fcfc5d242ec617e304e982eb44f4a1ec704e38371c2f8e0cab0755836ac10d60c1b06758241c11760e87040d8f6d41a92201d045485bc2793f08c1066083212693f09d305d68f72c5c3a28731eee8d9bc5d4d2f1f860085d2414820c91054887c5c1d2e09d305d68b23a6a3f17e70bbb8b444788e09f90faf83a3c10fe3a1e9b0fc22d44c3f3c1f074e4e87e14fe09d3065782efc46dd3c1f84ea8297417ea3aa6920fc34b41cfe3966940fc30046616099c900fc5d242ec61ec504e28343c123e085f04af82464140a09d30ba287c545c3a1f2d064f4c7be10020ce11744822025ddf0cd90ba04dbbe16862cfd05414ebbe16861779067c82b6412853cef86cc83944177134ef90d387be413f20ce505728219412ca1765048c8274c66dd3b6f84568e6aa56df2f5106b54cdbe2e8a246e91b7c821c1b9d3d6f8f638371c19560dab04558e6647601316f8ba485d8c3d8a09c50f8a4d9be2e9217630fd6821b4142e0b8f056f823fc15fe32ae9237c5d242ec636470b8587c2c19160bd30fe9828cc1ba61fb305c587e2c1a960c2b059585ecc615e1fad04368285c1a6e0b8f056f823fc15fe28af1957c7c74190e0e870655836ac11563999188e4a2be3e5a0bbe9857c26742ec62ecf112785b743dba0a0307018340c18261f17055b87d7413c60baf06178b0bc1b5609ab1ccc8e8bc4c5f1f2d043f4e8be645e087e9517cbfa42e61322f98e782a34705e16f69617c7d6c77e60c251ec54e0be135617eb0b63825241a923f030f7885dc43ee23bb306bf8820418361ed50ba687e8c19560bed1e164c73e10920c491847823ba5d9f099d0bb1827741bba0bc30be187f8c1d2e0bb719278398c3d8e09c706e385f1c19560eab06d5821ac11560c1b0483822ec1d0e081b1ccc833bc14fe2e4f04fb8853e1092308f06244b93e1802174904a4835247b6a27ca9927c7cb414fd224f8ba485d8c4b1e1ec504e287d9c15ae0d0f048f834bc199e1f150b9d822ec19560dab045582e1c18b6399916834963e180217491b87829041c820c9105488923c591e0a110753821241892308f05334b23e2e6223a1188e4923e3e5a17e69c47c23645165288f86c887ca2611f080105a4825c41ae22a909b87c200418020b490ba4826744aee0b41058c85c643e32085704c087e042eba0cdd0ffb8d5dc1d1e38f70bdb8212418921ef105388f99c131e269706d5836ec3f761ffb050383354186a32f71d7b8e7dc1c52092904e4827c44316080e9cfbc5d8c1436091b0755821ac2e4e0a27103b8284a75ef176d06918353265ef0ea50be88287411d2082d075189aca71ef17490bb18284449e2250b0fcd8316c19560dab060d8d82c77e60e29042988b326aef1f2d0747495de18021749151b835043f62087104ab8e9dc4cef1f2d061b4e9de7f6e0d970424831247cce0c37071b89a5c70ef0dab143bc7e1c7c822eca903bc360c5d353fb785088b1b41c9137b79ee58f77450e6) (ReplayFast.packedGroup 6 0x17451e658f9043f0e084706d5821ac51021fab1ccc5cbc6162a280115b7832c285e30b870bee5f3c62ec61fe304889384299e30c0d10415d3c654865590aa78dcd44e7220dab1ccc85d14623968f18ba28f87291e349d10ba28dd22a1e30b5116d0583c61802099d0bb182444c2e222d90509836ac11da09ab062d87e1c2e82371905e8833641ad60b6b065583aac12b60adb06bd87dece2e208b90bbc837942e72207d15e85c5c62ea20c831cd4585c6134a0c0104ce8244445b20dab04d587e1c2e82371905e8833641ad60b6b065583aac12b60adb0bad85de415f208b907218d00c2ea217dd0ff28220c17320c78a438c2974e0e30d4b0ba582f4c186609b306398c142df630801235885b946f620c2b05e9826cc2e163b11062452ec6fb62087f07478373ca2620dbebed8c30042e920b6d0f9682a74190e0a8704c3832ac1d5617ab04558306c16361f6b071482d4419620eb105d482a84184a0bf70ba051ac6ae622b110fd9831cc14e60bd30619824cc3d96174b0495952c2d96317451b37532c669863e411e65552c6141a3064b258c24348c2144b18ba883a0af1631749054e88144190e0987065585eac18361f6b2f98c2ac41d620dd118485dcc62e8a5d30ab98c2004141a2ea318f288e641b696b318613836ac74cd733185bf834b44f4963318ba89d8c463020cb0ae98cc06c169e22d906d5954c613560c5b0fc39e4c6694a3e41140f85ce292630a0d06ea826d2a263174506968c06cfc6373911ccc578c62e92176306968a962ec6317492be8836ac1b764c3106b582dac19560eab056d85d6c177209e506128c5a42ef14c318ba4832c42fa20e29061282ee416b6175b046d8336c19560eab0bd5821ac1af60a870f8d833ec5bb557d18ba485dac3eb60cb105dc9af462fa27510a5e8c5d242ec61fad043682e3c733209d3045589084113975d1850687b5463ca09b4a2e8cf99c109179d186e78b76c195d69d185068c2ea93a3091104475c74611721778a8e8c5d242ec61fad0436834dc171e0bbf05a290902ada30c0104ce85c6450617ad18ba485d8c1c360e8716a087eb410da0b1ca168d334443b2371928688d01299a3371912ac8b2145fc164d19e349350410fd78d18b8a8385496a20b1ca468c3864168a0948a868c33b4153960d18ba4832741ad22f28afa8c7ecc18e60a7305e9830cc12661ecb0ba5824ac60c96b519c0682a7296a3731107435cd46184e280120c858d463f421738a1a8c23e417ca16f8aea8c29ecdaa31ffd05da53546153a0ced15d25554662c20bb8b2a8c20041692174b0465830cc12660c7307198272472820880bf28c352c2e9608cb05e9830cc126609b30639838cc429d5a51840287f3ad4a3080505fb52946162a28010fe38309c19560dab043d90c42d8a3099d0bb182c8c1a462f70b228c5d241c360e87156182a72d0a30a7b1e61521462ec60d6304b18348c626140518ba485d8c183a0a1d0509838a41a4632d8b3c8c7d541899479185b68892c430d5b918bb185b4c19a60a12b9c8c26ac6aa20dab070d8309c424622a0b6c8c2674e322262d2ac8c3004133a0c75043a8395412aa499191e185f72e3235d110600546462e920e1b145d506461c360e8706138a8ac45414e91b24882014159d5691860085d247b963e47170e8a1cc1b56094906a485dac1a0e0e871eda8f9d463794c9184468d42c62055491873687c72c92378913d1085d7af12368912c48c7cb42ebd6891b0488c4729123176307438309c5f51609186d58b87450e63ddd0bb582a6c1ab61edb05a38309c159e34bb052182cba962328813988c36aca6230a7b218858c464a860c00a188cc7ac68317d11855185f72ba230de1060885d029a230dab17655d446184a0e28aa88cb42c41c16511864383a1c19560dab060d924462fd63b6eb888c90843e395111840082d2418620a310bc887e4475914e1193d28ab541b8d56118ffb99846111a252aa308c20041d3a1fff2df082254192a0a95067387b5c2e1e0c1f070f8337c2dbe09df0fef836d42e160bd306158dec48fc21ef904fc82cbc159e09190ba2998842ebd77e185b187c0c1a260974a3f0c2d8c772a37d0adf0c7ffce5c20d1906d387e5c1c1e0b0f06c785e3c109e0e4f1ff890782abc3281104d95978618360e1b048d832ac1b56086b0f6387e1c144e2186a0f0c24642e8a56e0af70c3004133a225f27c085d02adc309d33370dab846d220a792090837dad5c3399918b382a3ae5c30b630fff976843dfe0dff048b82cdc2e6e1f8f04cf8367c3dbe177f271085c0c3f2a0db50b8587c2c19160bd30fe9828cc1ba61fb3061582cac2f6637b12b5087be413f20ce504b285d94135e1fcf2fd085d14108608e307099c58414220cf7062482124611e1f6eb8b0c5d242ec61fff1cdd9b18414260cd304d29c984184a1f6f07148288c2f52171304b68cd02e4c30b43124287c54191a0cbb0bd587bead8c30b430fe38bf6419560afb06465118610021fff042a85efc11020ead05108b1b4637a1f7106a457e862e920e15040c82fa41c520e1b06d5826ac733239bab5d0c26ac733233bab9d0c37ac12363b6eb1d0c3a7413aa3f7910415768616920b6305ec96884118a0cc50b6285d9c3eae0cd704878287c1d3e179f052f820c4bd43091905029c4849a4266a0ab50c7e544ca166a184e985d149542399918b38227a954365211b2385c2c11160bd306198352c1b964521047285b94ce42092f044f87cb462ce2e1d14398c4741b56176b054d8356c3db60b4706138d2ec119d6721840085c2c19160bd305198374c3de617b30424831245da2088106b8831ba9a4308610ba291a04ca43349f063b51486138617031d608233c410e092eb890c27e4125e5e2104675048613a617451043578862e8a6621044f538861d3a3647107285c2acc4309d310439e88662ce3998ad10c200416925dc104d8836c4176217b1065385e5c11ae16d7049b822dc136e0a01070087d24c7820e8918d182464140a4fc10672825942eca2ed2a7e0c968c5d0e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0504e99f36485b30bad1fdb5f3661b2e5cd986a282d5ad9b3174932ac87d9c1a1e091f042f8257c17924f5904e98e66411560cab0b9d8c5bc3ff20a43069753d66180209d305028c5bc2e7608bb065d832ac1b5617ab0455839ac170e0c5b0fb58dc6415621fd106d08d3d2cab3099d0bb1929642dba1edd040987c5c2f3e4e59050289494bcb30d4504775b96614860baea72cc218413a6399904d5836aceba20d7f06969914294b3099d0bb19a16413ba0ddd0bf183a5c13a6785904fb951661a8a0ceeb22cc9e946a4a3b00bc2cc2eb4cc9227a4b42cc274c2e92176339cc87eb410da0a1705c782b7c113a0c870655822acd73208f706a285dbad733322b050294742e7330c012acc83a249b320e410502828445e3d4d9985029d666142220a4aaccd866418ee17b704bb83a9ca332086122849f8c2a3330a05105258666128a0d4505029c264a932735106d58316c10760e6f0600826749962089904878303c49e208613ae88263c2f460a4322f887fdaa9330c010ba4829041c820c9105489d064196170998533834b41cde080f063782dbceba20861180d85d3aae330c0104d08d7828e3369d1060085d24c0326ae904a0835043f920829055b82edc13a655190ba88295aaa334919133b829d41af60cab06439306292330a05133b98462a2331f450724584662e8a5e193a0c83ac2bc331745260c8321c150e0e87065583aac1b560b8704dd87dec3e8e0dc723c892fa4c71266e914d487bd298333c61054e5d0661ad6176b0fb5832ac1b5617ab05c387f1c1b8e09871abc580661802174905208390419220a9107488264418520a290f8b83a5c140a5de8a5f4c7dec148e6d8904fa87bd416da6388aef4c32c41ad60b6b065583aac15b60b870fe385d6c3ef61fa704ce85d8ccdd20a133d7485f7414860c6704d282b642ef166e984768320c13e97ae9844182e643f716ae9860082674d6521ef904fc91da41d2a0d95048f82b7c2e5e28e104e99c3a419620b6b075587decaed170e98ba485f44eed20cab060d838a4a1e24f698f9687d7aeed3177b2bb4c5bd416da1f5ea3b4c3004133a6e69058c85c643e320d0f05c78293c13021ff705fb85d44bcd20a1104e998cc4ec6217d1060d832ac11d60b5b3ac4833c4fb620e8eaf34de72445b16e6984ce85d8cae52606905018380c12060d03060982574175e396106178b0bc1b5609ab06dd8e6641d620b6b075585d6c3ef61fb904fa87bd41b320b6d056a581a62e921763275498ea43d8a0dc506678e6642ea208ab065582d6c2e760bb9051c8274c62dd63a99ccc85f84115609ab0655836ac1ad60d1b075d85dec190e0e1b05bd8309cfd5228010ba28c59cf3a17ea98fd7838bc13a62ddaa754c26742ec642a93b9882f0c2f861faf116c836ac1b8e09d30ba2912a285530c010ba485d8c3d8a09c506e28378cf1520d2ea254cc93c1cc578a9866785d441d620d6b05b5832ac1d5608ab056d8251c2eb63aef1e778bfa2ae5308ff057f85f3c2e8a4bd1180d5aca69a520e9f04e9974a4eba20e7f06969b4a2ba5342c93694c2814d9614d29a11482314121e0a1f0bcf8297cfc525129063b9d824fc61512987448c8acdc127390bf14d38a4162a7c291400538a68c520c77370482d145c45462986009d824e72273511a61836ac18b60a053d64508a613a67028be14c5d243f8e0a271ee8832ac10d60d6b048d97cc2f0530b430b7a912c415e9482985d083762e05317490bb19f32410c242c93de487b14138a0d0f048f8217c12be7848bde4d0f2417be0c3f28788bf84140a28e1075850f26133a55c90f6e82814d5126b50bae4ccd1c6a8d55c9b8e48353ce6a279c986d58316c140a174512785c726bd920a05354482a7416da0a7eaf64dce44e6a234c306d58316c140a0c013d64de2c4ab120ced04a88bf842e8279f1055850b26ec126908be64d63242f2e08d70b6b822dc136e78c93b0496422f1930a052a7856326c8920e89292482eb4fe927d4905279d422fe930bdf061f943c45fc21f453ae88237c65320a0505088290c1d6223390b9785d447b722a78bea4dd74414860a0532a487d14aa930a11129259526142223391d809aa241b560c9d054e826ac1b8e08ed372487d144f496e498bb190b4414260c1d0557599263d8e0dc70655836ac11560e87191593542a49317490bb187b14138a0d0f048f8217c12be544985d69e122c893704939c4829daf0930a050ba287c546b3268f0b824d0624809276092284501261d3a53891bd8830ac1c560bd3061985c2c1066174b0506826d4528e2a14b9c4dbec4a3115389850291622c7130c0104ce827047cfa0ad4b6c4cb704602234a0bac4c309417715589875888f44f161458985068c7945b8e16f704fb85edca9e15189840093a241d394189840083a7412ee6fb12744c283463ca51f119a38c21c13697a8985b696a2619e20a4cb544c321c130e0cab0bd587dace011428985b682a74190e0a8707438261c19560eab06d585eac11560c1b0fbd85fac3ed6322b057a827d476de08d505a882854ffe20ab0b384dac24ea12322b05a28edbad6130c0104ce83a541b2a0b9505ae82bd42dea0c4d0ba88c042ea130d4f2b68554266176090d04f351426eba20d2d0fbb56426175a0996b484c2184175a08f706cb829dc140a30a4bf04c36941c515e09a5f882ddadc130c772704c22b4113d7609b304958263e5a089eb304de8248c131f2d05475e82645226a08ad04c7cb43f7d6a09b1048225c61765209850685b9ac4134ff12104c7cb418fd7c09860085d242ec608ab060d8226c3f8e7ff10ba0838a414260b091ce05c02615620eb104a882d44ffe30c01100285d22dfe30e75325853fc63e5a0d2d041b85d7ce7e27ef0bdf8c5b9456223f71267852fc6121a5da0b9f8c38fca7e32d1106e9820cc1c660bd30619824cc3d960e2b0465952c28be308d92cf85e7c61b4269f0acf8c2294108969f18ba28d3d293e3095b056d9c742a3e30a0d18f2924c283e364b1065f5fbc61c7e75d106df5bbc6140a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdab165b5fd96140a0a4327b25bd96111a74a4a7b2c5d14ac217765abd282d8aaecb3aeb1f728e444ecc97b6595c587ce2b6cb091530b25ad96122a28010fe38309c144e0cab06d5821ace7416d6584e9974929acb08a91e425d5961b320b99197e595963e5e088f0f678e6645fb25ee10f868dbbaa2cb17bd04a158596111a4a50a0b2cace489497e658b77839141cdd6e6585c285e94fb497665840083a74186216d10f6899544e8ca0bd30f658c1942f06092b052e824cc468e0a7322325d19610020dd30fd9911969e4a0880bc32cf11cdf4a16e51bd8830ac12560bd30499832cc14e65110b7d2c2d8cb34a34312bd2c7ecc14e62a7305e9824cc3d96092b16525ce9611a20ced061282ea2874b3c39074e5f69616920b630f7285c943e4a09c90471825b45bf979a5918182002b34b0b631e239da9417a60cb30f659444413860a73153987c0c712176a58fd9830acce4966a58bfc91a963d8e0bc7065585eac170e0a5b399c54a9610920c490400828c418620ac11ba8532961a8a0c6eba52d1294a94b0dab04d597c92894b08bb074388a84193a17490bb19544441c2095317b45fc96100a0a2eaf92dc644a6216f259a18944429e4b0b4904e4838347281672585b19444449d62af0ad92c3004133a0e9504ca85ed41abd63258bfc85cba864b2549049c5f4962ff271d8ae92c20c4e18a71253a92c223c111a48f0b292c2824129230310fc256496680a0ab0b492c22342e8a68c4b892c3004133a5025074a82654bc4b38cb06af82814122224b0ab12c5d241c2217b51258821ec18f60a7b073d82854180a0cab0755836ac2f560c1b0fe3829ac2ed60e87115087fac193a0d4905548d1c2a04b174536e25809641e60e9ca012c31d410ea77c5041083af4932177c586009ef141a721fa10ba05ef16133a43c5063a821d41a72175531e2c5df42fb943c5931682672fb8b0c9d0bb68b4c2db8b59c52ae29e8841c7d55c584468b50acb8b1f2f051f87fe4d28959c5850299844cd8949c58ba48c0d47e060deb06558306c11360e29075285f44143a63f8b362cb874623a3ddd14399ab161b56176b054d8356c3db60b4706138290c3e5e34bb0f675d31613560dab2a8888384134a34e8ac62c2234d18b0a05048892c42e18b1fff071a989141b860a9706db8253c1cbe083f067f85ffc13fe0919050291512d68b1f0d39a852d16115609ab0fd5832ac1b56086b0f638309c108e3e4106b18c90c12c5454584e995912f28b08492af083612d28b1f0d39c890b42e28b17490bb58386c11763bf3071485f441d4a3b030b98559162e8a52451348829e4d4895a458f8688b62d48b0a2f2522c821c3e1a7730a922de88418fd6245914893112848b0a0505d682844b80a349ea622c7ffcaa721eff06ff8385c122e0b370b9b87e3c133e0d9f0f6f85dfcadf20a052bfc93c142e8a1fff2ec29fee418360e1b0655836ac3f361f8731c2cd29469ea42850fe757616f50a1fff3f428290c135e553106d5822ec184e22d92dc89ffe43e2a09450452837bafd0b1fff067b91a14b7220c2706d5954c45ee946858fff94412f50b1fff0b5f992c4121a3c4716889321419ed428584ce9ae84173209d90bee532163ffe31e53c4296e44d8c22f74bc42c5d243ffe4461045a87b5412fe0b2d3c248a1cc45fa7e0917b953c162e921fff0ff282054182a45050b5f992c4121a3c471688833dc88c231e5045a87b5412fe0b2d14398b1b479754505a48287ffcc3f25105067b524163ffe50052882ccfd4b80961058ba482d0c2ed60b7b047d8391c2e620a750be8838a41b520e250654837d41d062cfd0bcc8216c5aa20c20ae02c30042e923ddd14398b1b445fa09490714830241cd2174104a88b23aa00b1fff067b94fc4e7117ff9874e82034ddf22d1118f29d722aff3086124fc59fe6133a176304b18358c152632430509997e4fa2163f98704823a287f31fc70513832ac10d6173b048d9fee43e2965f984ce83974157a0dd9049c5a7e6b7221f14a4fcc7ffc142241f9067b587e63ffe5ef8a0fcc7ffce7125ef986a287dbaddf3080d18f28cd1ce87156f98fff87be413f20ce50bb2826bc3f9e174527dc82184142217e11ccc9bfc419ee08ab0555826ac3f5616bf065583aac1b56086b0ba8835ac11d60d1b0fcd85cec2db60e1b06138211cff725b910ba485d8caaf217d10714830943e2a09a505bc825e414260c831617555e62e9217630658820347c82767904f283a94134a0e2905098320c13da33711ea582ea2ecf31749074e826743ffe1f15061287dbc1c527e510bd4981e412720ad90bee87f7414ba09d504da85c2c19160bd3051987ecc2f66334104b883122c0f30839055c85de2ff731749040c82fa41c514fb98ba49eee410320be91cdd838a2f77374b90ba89f6e451e60bd135d098ee61b560c272dc85f6e6180217493f5c8a3cc2fa20bd10ba083664d7420dab070d9d4447a5971b9860082f441af235690ba05fae62e9217630455826ac19560dab06b582d6c2e760e1b061385cc42fa20e29061287c54134a097905098320c10f174b98fff85afcc962090d0430982e2b1731779075c838e29173176b070d8309c68b560b98fff82d0c8d020cf705a298ce4191a0afb0b7d832ac1b5608ab05c38316cf26173398b9c8a07c3e716339be9c8ddd460317d398ba4826ac50520dab06e4895a2aa73091927ec820343e1a30bb2ed09476416be09bf0beb8323c3e3e1ebf055f85c7c1bce09d3231c598e66dde5ee0a31cc5d14c07242390f7c827e4115e09cf3310832fa847331e52fec8cd1ce8720a05241c5d0e610020e9d04da836d4a31209d50b60921c290730861168888b04f3b1603985028811c7b8e5e08afecc2ddc140a2046a7ecd0764a3b2550925f882d7c137e0c8f0f8f87afc157e171f06f385d14140a09d334ec8d32c175a5e0927f8827e4f3b308af20908273ad3b308613d10907c2e3b308a5155854766114e4bf10feb5076618021749073a91c64148a1765366c825041a821fb1043882adc176e) (ReplayFast.packedGroup 6 0x558d06b15dd3617f23410aba6c30042ec6554d0509922441a46176d2428901441cc60bfd0666831341c9a1f750fe083352aa9b0ea31eba96e328a9b6d8d1f2082ff43dfa0b870bc38211c19560eab043583aec17f617bb060387eac3e1a0a051ccc8c5bcf09a744ca526c2d8c3e522b5107395893618020ea3060e837342f9a17a1061a5d13678fa34bb06e7591362e92677507145e1362e92176305a196e3414266c51244885db41cc60a1d2028833341c5209830626922e41aa2367cadc6c3a8c183a0e630f8e99ed41b1a2c0d06e682c2418696d8d84b18358c1d46558d8bd1830042ec60a0518b79d7d47bb60a131ccc82e1c152609230649832ac3e2a258d074d87e6c174a17390f9c8d2ec1af21f9905e085cc2c51b0c010ba487ec410e20c710fe483a042f023ddb05c385e1c19560eab075d82fec2f760c07061b9ced4ce1a6f0d84b18358c1b460ea3362859c363dfa1f0d066a830d471ad6b0daf068232a961b09ab062d87e1c1b8e560ca186c3634e2217d0d8bb182d0c14261fc72286832ac188e0a82a286c7f1c104e0cab075582d6c2db60d47063c95b9413ca0af8af06c24cc73167070a706c29944b7a37b0ab06da834e419660d97659ced42fba0da324ba5a83650ee0c36a506c9ba4bce9720d9ccc828146f59620d8602831e2841b099d06d1821f41b996c0d8ba487f1c144e0cab04358321c123622d0ac06c2e1c3f0e08470655836ac10d60d6b070d87eac7cd16ff5848c963129feb0c1b070d8246c19560dab043587b1c3f0e0a2716155cfd67b860dab04d5829ec3f0e631118115b7d613564df59d389d7d611561fab0655821ac424d79f5840083a7419420d59055a838f414b961f5bca2826142fe22a48af7ad978418fd6ef5865587e6c127176f590c087e6aadeb096306b18b0ac6b962f08ad7acf9048d496af5bab28267295eb60f5073a8fe7c13a60e63328887b1c138e0dc70be3832ac1d560dab0435822ac18360907045d8206c5c9d60f5b98a826fa81eb3ef906005fdd611561fab0655821ac3f3608473eba59dd6174a354aa3bac5d241bd21fe907145add63ffe7b6506f787dbc164a210116285f5d6133a207d146c87ce29aeb08d9050499494d3ca0948a2bac3004e2ea34f51d40920a292eb087d0fe65c5d62ff25530a8bad63548dc961758fff85bfc13fe76b4af3ad39d45f7a3e40a73acb1f45f7a35f31615599d6b4ea0b67058b971d2b4eb17490bb19f1d43d8a09c5042f909d613a67848be3ad36d4b8eb0a1135b287d14e8eb651118b39978492220dab045d8341c184e7fb51f81970d4140a2e4ebfdac37ac10360cab043582e1c2f8e2186b3dac5d241c360e87348a56ed614260d1d069183932e76b099d05918b9f4129943b58bb6834747d1a09e50474536d6133a176304018380c1a06084f0bcf85ffc12ba1f5d04f18218c13a61f45361a970d4142242b4bb5adcb944fe20d4b0ba58232c17a60c330499832cc18e60e33236a50ad6ca2279350fb69ecd4b16a0cab060d924441b560a053e1a562d61802174906f587b1c12920d490fb887e342e820e630484830243f460e292f8a82b1af66b1749045582aac13560cab0755836ac1bd61ec705638386c12920d49071487e34141224a4bc9ac7c74c26a08ab175e832ac6bfa287cb09ac2814b46a0cab06f585cec1c0e0c8704a48b93c6bfa74d5050d568d62e920c1b058392444123a0dab06e49f0d677e66e58ae1ac2db49aa96c3585a682844a42a0deb05f585fac3fd6081b065583aac1b5617ab04358306c1b36080704dd85fec1d0e0a5b0be39cf54ae2a1fff0f5f9ab54bb4173d5860085d243efa096306b185e8cf5aa0a051d8085ce43e726cd52f6a87db41b1a0d1d24e2838a41bb20e090fd082f32bdab17490f8e82874199a0e290bb8829328dab29c137925eb5616da531506175ab561c5a0c4b052582f4c18660c2b06e58dec441056cd586008208419a974d5875585c1c123964d58ba282844140a2c8eac6ad5d544fe168d59d9b87c7291ab1f9b062d8296c19560dab0bd587f1c1d0e0bc7242887c72aeab0d4b0ba58232c17a60c330499832cc18e60e331a188a70418623f7d0b68995429aab17490bb19095410da0c6d05368285c171e0adf047f82bfc15c61f1d054383a1c1d560dab0fbd85fec148e17eb0f869bc543e8a7f1506a482c8c109a7828a12ac30042e926b9505208390419220a9104c8830a43e2e0e970f8682a7445420a8704c3836ac1d5617ab06e387d143ef60a470fb5827d419620c0536c45ae562ec6469506878247c10be095f0b7187c34153a0c87054383a1c19560eab06d5835ec13f61f7b0bfd8291c2fd6098d378a87d14fe2a0d4905918213414ea7828a34ac2674d52a1edd2b8a5aa56b12a1f0d35a282a74e7220dab064382a1c2fd61ffb065583aac18361f7b052399c22b12b1f4513d28371c1b560e871e06582561a2e0897185d5fc56cf2234a0af8ac3aac14356f158f868c8ac507a0a9cab8ac26742ec616dd05018240c3e1a4288a58acaf542e9173158f869c852a62b174906f582fac2fd60cab0755836ac18360b1b07439645479a21f1cac8ac5dc4e749691597e887c72922b411507318287479aa0dc6a08ac5d241cc61ec706e3832ac1b560c1b0fe383a1c1c525e31054e87db410fd7215850298852a42b30351f815885613a61745322c5f05618ea08750b9c87ce43f4208210ba0590562e9208ab04d5832ac1b560d6b070d82ac49aca0eb0a00ac22ac484260d0aff2c5d241b8e17c715d2836ac10d60e87040d8a292b7cb099d045587eac756a0cab0435821ec108e2a43063a821d41caa0d7d0bee597962ff20eaea2f2c252414b617ab0ff55a7961bd60cab04ed83412a3cb17490bb187ffc3f5a086d0bbf824fc111a171cab72c267416865164a372d7d4468623aeb1f728a704ecc972e5bc328f11c538162e58ba48386c1ab61edb045d8341c1d0e0b4718fe838a289cb0c9d04768b4c2b1cb1f0d1d5c5a396177a0e9ca472d6d94feca17f90ba29bd9281cb))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68fd84a283514dafa70c50fbe98df41a5a086f37bec2364b67a17390fcd832ac115609db1a5d927c41a0a0bd10be88a5c2c6fb47dd271e9f8f4184a174eb6bec30b4145a44a53d5682dbacafb17490bb187c541a4a08a504d283a9414260e29070982bb412527a7d0fbe9c314185a44a5225e87c72f4fb607d061682eb41a5a70c5343e9fef4128a0e6705f787fbc2eae09ef13f888fc414e20ba906a887d3ad0fb0b63057b87bdca0fb221513f8581f6e37a3999395e5fef610020b490744946f4176217b10f9b83adc1c0217573ede98914185a0a2d1e659b1b4146d7dbd93f882d2c3fa60af307058a924792965bd861687cb41a5a70c513f88b62c1b7d71bdbafa8baf2a37b66bd0bd392914f44239990bf0822ac195608eb245e59af6f97a5a4512bd9a914105e78bd395ec7c747bba29fd23529bd32f97b7a211ccc85f8411560cab0475922f41b9d44bdbd568a7f2f17b0c2d120f88d2ce18948bd86a8894a2e17b1fff068c8369c3f2e0e0f05878363c2f1e084f07278274cdfb9473d85d691f74b4795b3d846c85d24733216e1045582aac17560cab075585eac3f361eeb0fed82f6c1272513d071485f44e3b26079045c544f62e920dc90444940f2fc7b62e518b39e884ab014e3d8ba485d8c1c4a0d93346a518f61356399938ba568f6180217631ee5828441b563e4714398b8747bba0b3b068383a1c1a9209491eda900f42e8221f506048338cc899503d86828e23ac07b1fd317e3500f6180229b304848b5a2dfbb7bdd0ba291824140a66e123eec7c3499617bdd870a8b50418360e1b048d832ac1b56086b0f6387e1c144e218705475d7763f8e0a270655821ac1bd6775caceec5d242ec6176d0fb68a342a3bb0801074e85e0c14ba1f95055a8375417ea0881074c83214127a0ac105658b0c4544172dd8bf2830543da628010fe38209c184e58e5065583aac1b561f9b05ad8311c2db609ab331c5c376100279a51e4f8220281bb4e09333a8227abebb0a05257a5bd76b8da0836a7aec7c8c1b99775d848d92c52aebb173b2dae822ea8ebb0c87074396d7619560dab060d85fac9629535d84ce82d0c1a7a0982beaec5cec11760cab06d5822ac170e0c5b1ccc9ed92f2bb0cad0bdf565763ffe2f7538ba836ac2ed60e1b14be830042e92176306128289463327f7507149c51410a60e53072185f442e623cf304dc85d0419b22c4cb62ec2d0c2fa228f30558991762ea20c8ca22ec8ea411d1785d870d822ec184e477534fc5c1767b964df52506581763ffe08313862830b49a3a16bf0ba287ffcde3a0cf70516825fc2f7e7d9d068a9fee41836691d070d5f676ca3a0a0536fa87ffc5eea1749143b8e6645c3a287306d585c6c1ab61edb06138349c45b24c9d045c9ea74d1e2709d07528c244591d7a9d860082794c53a093104a88bbbc2ef1629d86008b23c17a21741046a98412993b17490ba891274d7a22c8ea24ec5d242ec61f15075282694a7d9709d860085d2417a217d10ba0977b41c516f1d850c87ffc2f7e5b1d2dc88281414225c04ad8ec7f1c184e0a270655836ac10d60deb04d58246c645639aaa68ec39d42e8a5e1d328ec2c548a3b5b910fe38309cd23b0cab06d587e6c13561f870fff8e664c7095e1d8fff9b0749fda097f051685efc19ee0c010ba48281414222c6d1eee8a1cc45fa0949121183522d83b641d25f69fee470ee0e1ab20ec28143ffe0b430bdf8a1dc1b56176b070d85bec184e0c8d3afa8e664fbd94fed8fff834fc12fe090d30ba82864e18a0a2d067b52fb63ffe09190bdf54fb61c520a130b768fb2afbdb3e6917ba577b62dda08f1113e537b61b560e1b3fdc557b6133a43c5063a821d42e720e5531e2527b6ddda5b910ba296f943ffe1ffd2d2896bb2dddb1fc70613832ac1b56087b04d587e1ce9e15aedb276821ec1cf6097b065585eac10d60b8705e38396c6f594ced863a821d41caa3fbcb276c3004b6da0c75043a832ac12aa1f9b31a885d02c1db1f99069c503b61156369504a483524802a0b15320a55db62e3a1715058e51db6195608ab38c856db611560b8736c852db61366236505d954db62ec60e8706139139445415d6d84f483834aec94d6d8f918e162eadb0b090ba0555b617ea77e0b2b6c26ac733240f4bcb6c5d24114a1f1513b4838a42fa2416cb0b6c290c10ed416d850e85c24876a1f1cb736c7ffc8cd94e6d874e82974c7423f490ba5519b63ea637b1061582f4c15160e4b05fa8d2041aea085106b6571b6ccea0996b636daeb49f5a0b870bc387e1c19560eab06d583aec17f61ec7071385eec180e0e1b061395d34106d4fad9f2093fd4140a5dad0613836ac50ee0836b5d6c321c1d0e0cab06d582e1c3f8e0dc71eed576b6ebea3ddb250687b1c138e0dc705e3832ac1d560dab0bd585bac12760bbb04fd8201c164e0a6b051d8241c2ed608bb052d95cb2f55b4b0d06d5825ac2ed60e1b054d8356c3db60b3b045d83a1c1c8e0b4706138349c3e4e5f4d0f638271c178e0cab075585eac11560d9b040382e1c2ff60a5b251655cb63e1a39992d7a8d294f6ca6af5269687c74da5a67b50bb687db4124a3e8cb696c3a34aa594d2d850e83074c899552d8bb183474d25a0a1307519eb32d25b0c010ba485d8c19c60aed06c98c2cc3e2a096905b48b23c1782502cb316d89341c862e9abd16c37c4b45b0ba9053883622945b17490bb1970b43d8a09c5056b9e122b85b67cd060085d242ec61fb10438831c4186e482d060e96ed2905b4891075185f32a05b099d1a528d3d42e620cd105cc85f741b46177d0fe659f36e79a0a051ccc8d2947c826af506e75cf362e924dcd2448828741c520a051ccc8de2a9b9b0c010bb18338c1d460c1d0f8e99ed43eda0da53e048354c19027ecca0e6c25c41b117ecd84ce82814733234f51f209ed94b5ea097d06ec5eb362e92099d1ffe83a341b923e710be698934106a0e7d0f8482a941aa574cd8615828ac1c560bd30fe9830cc2de60af30ba587f642fb22d093cfa87d62be9b628d22a65bd3612c6) (ReplayFast.packedGroup 6 0x1f1d042c87e3440be4e0ca619c364413725833065582b6c4e0578339c658d762b067174906f58321c1a9248d10538835a4a9221f28afe9c5d241c520c1b050d832ac1d560deb0f7582a2491a16bd385a485d242ec641d3067182694610a1f153c2e85cec1b560cab0bf58306c1a920e29053885ea42fa2378d2fe18272283a717492369838a4b3ba0c1b1786832ac17f637f2a369c5d8c1d4a378d21fc8de9295a73d2d3106836ac2eb60c5b0755838e416d61f3b0b98835e43e2964d38bb195d748eba75dd2ba98dfcc142609a50751830745d2e1f15040389da419563c2caba9c2fec2ff60cab07558306c17d64b14a5a9cb4441cc209890be99e48c788d7d53aaa98ba5c140e0dab0f93881daaaa717490bb197c4c91c6665329f192db4952659dd07148306c12360cab043582fec144e22cb06265994e10ca096538c993e4c13660db30bd982f4c3fa60a3306e98282c1a961ff306459524c4d2e0cab06d5823ac17f60a0737c99364c1ac60c2307378230ca3b96f93a1c985d229f27174922c9821cc3fa60e0b134b9078c1b560aeb0ffd8281c9b264393acee838a4189a0d231cfb5364e143a0dcd0631833c4129945938ba491a4c19560c1b2549838a2e3270c2b0515824ac17a61fd30499826cc1c160a732a49832ac8d2708eb05fd92a4cb3ba5a88a549c2d242f520ea50be882874139226b3047487bc4839a0e6eaa49c5d2416860c1b056d8201c128e0e2904a183a9465ee0a1d27ae88ea2be27174906e4824a43eda5e1305fd85fec3ff677e3065583aac1b5616eb060d8201c3f8e0a870b8d8391c1a4e48910f8487f3456fa405129ae8c97c17a609b3381189a5c51220a72af09c5d242ec60b4305268313414e208a906548308c1a460e6f050987f1c19560b5b062382a0c802609650b679883419320c850bf987fcc17a61fd30fd9830ac1b6655e2a009c2d24a7c609c906f892db41b1177e385fd85fec3ff60cab0755836ac3f8e09c7242892242a7c70a733bb2824cc125637b0aef1c3a8c5d2e096315998201aabc7174906e483094e0460d1b065585bac100e1fc70f84884da83c717490bb182d0c91c6096306b187c8c5a960a130fe38209c144e0cab0755821ac11d60bfb064d85b6c1a8e091b06788293412860e29068e83a942fa2445ca471c5d243d8e0dc70655836ac1836095b056d8251c766e4890abb1c200416926b0d0424837c42fe22666a5b1de98ce18a1f7d13f882d2c3e9608cb0fe9828cc12660af3070582fcc1c66716305d69b48c12ed7163a252836ac1b8e09630f919198c87862d1107029b68c10ca61f4a331dd66412ed7a638616912941b560aeb04f587fec140e486304bb8284473ca3e3116429618c151237e90be896492b0c72e9707048d02a90c7176305168237c3ebe4063974b95e8c153a0c4d06438348c676157a38bb185db43eda6c0d050956e8e2e9208a9067852e8e1a96174b05e9830cc3d960e2b1bd8933c2db471f7d067e89fc41a960b4b0ba58232c17a61fd30619824cc1366090b0fe5834ac2ee60e0b0639838ac1c6637b120519328c12ee6d232252836ac1b8e0d6306119f6941cde6ca38fe29f88a99470bad050897f9473ca25490b9c8258c1ac61ef1042c87c8c18466e64a051c2d7cd646097705d682844bfca50f11cf28258c5fc234b115c15ac8e1d126d232252943c41b560aeb0ffd9ea243ebd6d23861687cb41a5a42fcaa91c2fe4a2e9652385fc9dad28a4717453ae15e48e3fa6086505798382c10561783042185d647d117e23840082d2416c608e3071187c94fb4a17c504e4837c4103a6bc2a511d33c43d9609cb05e582f4c3fa60a3306a582cac1a165423874e85e0c6c5a0a5d0fe28288cfb494823849a955b2e0470b49049487db41aa27a2d04e457f0e2e620e6d144753f0e18560e2b05e9830cc3d96174b13f890e92d7870a6904e88862c1b1153c394009acc4e5b943c3b86289fc41196258b3f285370e115a6674bae1d7b0c9bda463cb2e1c25141a8a086ebce1c30b4deba0a2d041b828dcf55a61c3943b836ac89497ec386e39c832bd871fff0418918f41b56176b070d85c6c15360d5b0f6d838ec167608bb0b7d87c1c1d0e0e4705a38309c1a4e5b913c4185bfc13fe0e17059b9c60c19ee554304308e66411561fab0655821ac3d8e08471f209d50ce18a27f106a585d2c11960bd30619824cc13660c7307198ac44cc857543861695bd2aa871fff3a219e90c185a70c513f88352c2e9608cb05e9830cc126609b30639838ccec872b1116889990e3ede464386a28853af48717490fff82d0c7bba3e693621838a42fa21731322e87f3ad8871fff061287f3ae88717490bb187ffc3e2a08a504d283a941bde0a130714825141252638306168f7742f7e3e6914c58a32c1a461eed06b182e4ca6ba08f5384e85cc2c70770c513f88352c2e9608cb05e9830cc126609b30639838cc66822b1116888f42ae307174905b185d8c14224c830f8a82294134a0ea50509838a41c264a830616941f4e1894a83860085d2458da705d06a4825245aea08a911b65320e3ffe64830fe75520e1b8231bcb241c5d24d8ba7510bc41c5d24cafa09e5228192c0c175a0d2d3d0187edc948a0c251ccc85b841c520aab358183aac3dd60c88b581cacdc7ad14b038bb191f74894a4e3d0509997f47c8242450423821ac3f56399919e35140e2e92176307449a3f4e40608d93d01938f4968a0a131ccc8d2ec117209250fbc836a41ca61f1cbd01c30b41a5a70c50fbe9bdf2e407080105a499ff4176217b10f9b83adc1c0217573801830b4e18a27f13ede8352c53223894b801c5d8c8fba44a5271e8284cd8da65fd051b87df4145a70c4b3fec5d8cadfa47dd2252938f4142665fd0fbe8f904e18a08470516821acf55a1fab1ccc8e59acbfb17490bb19f8f4184a0da915be822e43e3a0963072987b1c19f20cab0698822accd4956fd861687cb41a5a70c505f387bbc84120e9d05b18300c85fb27f132de8352c119616e905e9824cc13660e3306df8b4444b55)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2d30cd53e6e10020b49047e89fc41a960b4b0ba587d2c11960bd30fe9830cc1466093304d985c2c1096082b063985e2c1c66719b06d882ec4f38621a2b8cdcac44fd36619b85219066ef1060aaebf4dc28b48c86096f0f6a9da6e10862af8ab4dc200416921f11304a82a9c15fa27f1188e997845c3a0d4b06d582f4c2ed6171b054d8356c3db60e3b059d87c1c1d0e0b470613832ccee9a0a433c418219abe3766eb06d75bc6e8ba27070a78dda394e999771b85a482d8c198a0ac50b628359c3eae090f050f82e7c3ec66611068f94facbc360861228d87cd42e6a6d64a28dc227cbbd60c771688838cc699609332cf58232c145a56eaaf0dc227c141a08012ef5831dc62ce47dd3d1085c7ca08259eb051687b54bd421f7d047e89fc4994a0d4b05a587d2c11960bd30fe9828cc1266170b07058212c1056178b0719832d4151a0855044087fc4119a1f2306518258c1d0a66a505ac824baa7d70d0d27758227cdbd65deb87449370adbd70c7704f493294d3d60a2d054f9870cb3d77aad054f5a7aedaca27f106a58232c17a609330659826cc1c6652a4a775c238481ba0c76ab75c9fc4dac966eb85ec9148a8dd70c0104ce83a54132a38cb12585cbae12ee52eb874e993ac173a179d06278377c17fe4c912a3582cfac9d70831385e9952ca1d608950b879a514ad2150ebb1b582034894a74c510588e7947c622c8506d585fac18b60a7b29b5893c4540a2e830f8a54dae141a5b24b1b5dd5ac134e08e7264882f64eb8616e6bab5c3004133a7a6b0b8c87c6419ba24f1062d8296c1b5617ab0ff5835241d1e177117008d82c134a55b2b335dd62417ed466b98be838b2f4d7646b263582d7c3e1a3db9119c882c4a1e22c61075885d4454f14c6ba64899714a8d70bd92f61591ae1cea73cb1bdb961ae1802174904ce83a54132a0b950b6b8360410826bcb0faf9b5cc8f6659ab0fb2823941cca45ab29f1933c413961fd304b99af4c13ca7e65046c935d41c5246cb0b67516ae3efa7aab3f32566aed1561f7d13f88352c2e960bd30619834ac18e60e2b1bd89aaac178a09e53e659eaae5c0208d90b9c5aaae16920b631ed99074cbfa617930bd489a346f1a08e304e48358c1cda1f0304128308c2e2568ab85a485d8ca7c66a2b1ed99074c2dde5fd30671826942f5217d113468de347d1a30850f8a827241cda0dab0b9885cec3e7617eb062d8364419560eab06a48252415b60a6b053887e343de20cd107378398cb17217c50f918214c10b24e0d1ff5933c447520c651e415a8ae2e920bc504f29f32c150a2e01046c838e41932702b1bd8933c43d9609cb05e987f4c13e61ff327e55c0ae2e920c2b071582f4c186617f306f993f2e66b20e6f26ba82c141c520a71136e8306ad7970d5f1c6595892e7970c0104ce8339415ca086504b285d946f6e0e9504ca82e542dae08410b6787d7c2e926d733c1991ecc11be1ed52e6582794f99608d926ba838a48d970c1b070d8246c19560dab043585cec6d320a27151c5f32ee29616eeae65c2d242ec63db320e985bbcbfa60ce304d285ea42fa2268d1bc68fa34610a1f150b98836ac2e7617eb062d832ac1a920949056d87e343de258b907378358c1cc608590fbe87c8c170a5e0b07059922cc079654b84ce85d8c13ba0ddd05e185f0c95e9714bb725820343e1a7c4b044a85c3cad216e4ba2528ff3473ca34052b8c836ac156209eb0be882a248eba0a9d064e83074af457c4bae39956cc98956c4b84298258a98970c0105a485d241d3a099d05b182f6410c679f3071a9d70c1d2a099505ca8239c2dae0d81042091eccdae669f32fe98237c19ca08650bd485f443daa16cf25b1828943e1a0e6f05af9102cbc16648b04e487ecc10e60c73053982f4c3fa60c33049985fcc2e160e0b0419824ac1b06178304219c51414ba08e306d587e54144617eb055a92344e1ba0d690f918800c7859648b846185d8c81160c2b051582f4c3fa60e7307059482a81171749074e82d8c1b06178304219c51414ba08e306d587e541446096d0bf585c4c91a20d2b059585cac3e560d6905e987f4c1866093306e98282c3e16080b06b982ad4b66670dd0655935b2bc170b490bb18352c1696174b05e987f4c18660e730705831cc1392520bad99832ac11360adb0fe38284c1c3a08e906c1935b44751440b85a482d8c2ec61f7d13f882b0c1a96174b05e9830cc1ce60d2b0639838ac13925b33065587f1c142617930471825b42e260c2306b18371c178e0dab0bd585dac14b6173106dc87ce2f3e7783334a28dedad3e70c0105a482674e8ea0e9504ca82e542dae084123d9970d411be0b5f3c1993f0ccae60d4b05a585d2c3e964ba305e987f4c18660a330fbe8242c15160d2b0425831cc2f160a8d36b997f4c2f5209c90b6791dccfb4a0c2306b18371c1b560d8338a251dce16920d29059485d0ce4e60b7506c185fd4166a714506d58a0aadae717710fb6835244a260a4cb2b9c2d2416c627f129f190e9413960bcb0fe9828cc1d160b2b06859f1cc108608e30f81909cce4e609c90bd49cccc184a16ceb939c2d241a520b290bba509ce66060e9cbe39d508c1cdd5c7386008267415ca16e51bd8830ac1c56092b05e9830cc12660e730ba5829cca56655b323599d1d41d2a099505ca96ecc8f6764d323ae88832b7670c0104ce952cc2ee21f6d06a482fac58da0eab074a82e542ff60a4caad9c3004133a17190f8c87e0449e21f9b052d832ac2f5616eb060d82b6c3fd61779246892c542fa20a88a359c2d242dae1f49066493244f8ea3842a959c2d24134e08e7046482b24c12a4c9113f88e10aa9670c0105a482674e66617a90be882724b6660cab045582b6c170e1fc72b9985c643e321778ab99d2ccc2d9e3e4123528861ab6670d6b104a960ca96670a253a995ccce18021749071497f4c1c361f810420836ace2e9753385a485d8c2f5217d104e4930cc2e620d6b0bb587dac19560dab0bd58256c15b61fc70bf58316c1b8e098705098352491a224f1070e87bc45c22) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x172f0b6797894b2ce0e7504869559c1d1245673a739b594145a08df0faf9ab9c5a224b53041985bbc186608a5046c85e8c1c564ce6b573df69cd34e09b30b7782f4c114a08d90bd1830ac99cf2999134b5d39e169217630fbe89fc41a96174b046582f4c1866093304d9831cc1c662d110faf9e59c145a08df2ef19164cefc609290fb6830946fe609c905268284c14e243f906c4822941be216eeaab3c25dc142272eaa2b3d1a9cf2cf43c307375659e16be28e10f868b6845fc20eb10508839bc12ee46a721e15399e1802099d3b8d93f1c1d2a099505ca82f7411ce16d706ef8360410820b5d046e9619c101a44a506d5829ec141a6d5106af5619ed94e6d65315383a24ef4e0b5f0f86912948d4e0dab2ea88357aef4f0e7529f18f11c56224aa705168b44411be1f5f25b691a9c7a627da7b4d385bbc2f4671a706d58386c153608bb07438309cf2d969a7854282514faa571a78ffd8281c3f9a2e970f7885c24b3ba0a4d0737829c41a8a0d88a353d12941b561ffb05039218a954f0d5f1c65824446e9562a784bb828447a620a7939755b29e3efa6b272252836ac14f61ffb050382ed41abe27f106a585d2c11960bd30619824cc13660c7307199198c90c62d1115889190c1cdd6b27841887c3471960b5f047e833f44fe20d4b05a585d2c3e9608cb05e987f4c18660a330499826cc1216170b0fe5834ac2ee6084b0415831cc1c56178b07198dec43ebe622704bb828441486586b0b975889e2ec62d11158897f1c11be5de33bf18dfcc14261fc7065587b1c12c60d630bd18308c2dde0e6f32e19a8eabf8f1ed505169da6a9f8f0c010ba4826742ec60b433d1d82c642e321f19044c8269c2f2e0c4f04c087e042eba0cdd2add82034bf0e098f07479031c3efa09390fcd8216c18b60a5b246a832ac1d560dab0bd582db42eda1f6d0b758306c113617db0fe385d6c14760a470ff582f1c14260e2905418358ccc763e8d0fc6824943f720b31049883524191243b4a063db5943e1a088d06478223c974653e3051685edc169217490bb1828449f0e24f10fcd8216c18b60a5b065583aac1b5617ab060d82b6c13f61fc704dd85fec2ed61feb04c6833541a926d731bf9829c41c525191050985ea41b4a0e6911668fa341cda17930429827243ef2173105e287fdc1b2260470b72933c44dfa09cb0f8187f4c1d1642730bba5811e949a3c830fa990e92bf0f0b4d2bc383a3a9f0f0a1122f2838e2af0f17633b4385edcab0e1f7d3ec3979ec1ac60d2305099bbd43f8d7d878bb18338c183a0ea322c38258aab0f1fff23359b5928b0f1ec706e385f1c19560dab04358201ccf6a3a2d040d838242f9a0b8d288c5da1e1d12088d0bb18223c8a0e0ce3060e83a8c3e1a73073e439fc1c181d7c8785a1998ec154a17db0fed820ec19560eab06d585cec190e0827054d82d1c3e4e796d17c65fc1e16860a853d83832ac3f360b5b062382a0cf9f57b078b7582b6c177608072a9d5cc1e18360a1b065583aac190e1ec70bdd8301c3e3a0e6306c6989328a0f176328bd8303c128a7f7b2e7d9c7ec14260e130bb68348c1ac61f7d0f868323c788e31e53df88b444f80e0c1b065583aec17f60cd536035f01e900e0a430ffb5b01e189a3af70666829c49122401306d5824a415d60cf0a403c2d0ccff643fb05fd85fec19560eab056d8251c10b60943317d59fee10021795055a827549cda0dd50b8182204dcda362ca1fdc5d24189a3af7066685b343d9a0a7124489004c1b56092905038cbdc1c5171fb8fe3832ac11d61f9b05ad83aec17f60c470bb182d0c3e1a0cd53e7d82a0c13063af704c996e8c177162fb847c834c449e17cfbb07d893c2b9f7176305a18398c1a460a130fe387c3419561f9b05ad8311c15060e39307dc2cc43f720bf6bfbdc5d8c16861ec704e38371c19560eab06d58306c15b6093b04a387f1c2eb60a470493822ec91220a13202882874128609930f8a82e943e1a08f904c1824c41771517b8bd1939ec3efa09632f3dc2f1c71e60938a73dc5d8c3e1a0c8f1e239efc496da2d11040783514af760e6306918284c3f8e08270613832ac1d560dab068d87e6c3fb617bb0603837ec188a0845061a838e43de209e516688f9c416625a2cabddc5d8c3d8e09c706e3832ac1d560dab0bed87f1c137617fb24488311414260cd505668dfcaab7744a506d582bac13d6083b06dd87eec3ff60a071f9083a24ac76088f0ba485d8c82ca43250fbe9b594145a0e8f04c7944ece67657a3050982a741a460c8705439245419560eab0bd18306c15b6093b04a385d6c124e56e53b9d87de41d4a08f90714838c4ccd5773b8ba4978ec1b920bf705128ff8419aa0cf11d7b5ccee2ec60ce3060e998ec1d460c9d0643832ac15b6553b84a385d2416860c35041687c241cd209691126544ee3f8e6c0d065587db455b15e3b8ba4838a4174a2e4abb1dc5e8c8be1563b8ffe90c92cc7709a3055282112f4775c3b3308928ead4776ca33ed2528ee1c7e316732f09e884623a2e1d3562570ee1c6a0a0d32ad87efc17ce083723ed82184c0766d65212290f6cf55a34cab01dc2bf44fe208cb0499838cc5a2267db256d985b2cfb74adb239e51f6e17b24adb3eed9b594848a43db3d5688164599543db978485ddafbb71f7d047e89fc41a960b4b0ba587d2c11960bd30fe9830cc1466093304d985c2c1096082b063985e2c1c66473d041891f74799648db3d569cb6c2eed4adb853c9d70ae5b7311d14398b8741b56176b0b8d82a6c1ab61edb071d82cec3e0e0e8705a38309ce33548db8bb18e6642dc208ab0555826ac3f564b45065583aac1b56086b0fcd85cec3d8e0b9b069d8309c108e096306b199fe43e2a0a5305d28284c1926258cb2add77acf44222912b4d9456c8fba0a4319e35456e17b2311d32f08b8741b56176b0b8d82a6c1ab61edb071d82cec3e0e0e8705a38309c894a7aad041891f74ff360e610bb09c16c4fe208cb0499838cc5a220a433c418395ae0b76d6505169e70c46a2419abfcdd3e6cdaca) (ReplayFast.packedGroup 6 0x4d2f84ce93f3c15ba16dd0ba282464140a4e2f0b9f89fc4e45e16f7050889494101a6e2faef5821fa9c5f0c010ffe8223412223b0106d5826ac18b60a7b3e0a5c8be1c6a2d112a9c821fc145a0d7f3017990bc3d7e090d3817590bec8a20b6d06d582a741356399935445c0be10025c77074e580be10020e9d040687c34b8ee1ebea7e7c20041d3a099d0bb19db3c13ba0bc30be182464a39e09f70ba2828144f4a7cf10f63822fc195627f11688822ac73327215398a82034b8ee09bea8e7c7d144f4a1ec70655822ac64565f5ca767ca2248e9d76cf8ba29a33aad9f0c0104ce87ffc1632171905d38215c1a1e0b8f0fc78293c1a9e48cf0fbe8218c13a617451abb9a944127276f5203b5a33e12324bf6a467d7d3c10c609d30ba282464140a56b6afa7c30b4135a553904475dd3e7d9217d9301293c6a8e9f09192f5b5ed3e95b60876ada7c2464140a54992f5b5cd3e180217490fd8821c47f6e0d96aea7c5c5caa456d4fbf9294eda9a9f0e9d364787be413f20df90672825942eca091931479c2f4ec9e1f9d054b836dc3e7e66eb0bd75d93eaf1e0b11067385c5c3dce0c670f8685d14591e0de70430828441d4e0cc338629313e145a08170bf38a1dc1b566f8f05339013c126a4f8f134b8f084d31d404f855a87e54677e2696b7c7c5c2c9f1f0bd3061589a5aaf1f478f0f6b9723a8f1f4b8f045385b9ccdd60866a5c7c30042e9217453d56992dc13621fb10438832dc17ae0e37216c8365cf31f0a2d21e182d5ad31f0e9d0fff834cc3e66170b05458392c156a261f04ea835c414ba1703074c8c4b43d820bf52411821441ada0974b147c5d9c19ae0c5f2e47c5d14bd6d6c8fa44785d9c19ae0a0f060f8317c1232174505029dc6a911f0801385e93c3c16020b1104538225ce0ee16e6a787d903c148a5b0f067387b5c12324e90ad87db03c180217492b0783a443dce091905028b23c14220ea704a28259ce21e1f7d06b187b1c19560adb27075c43ee18a0a2d040b85f9c50ee0dab0f6d9383efa4a0a4306335583e12326a0f25078351416ae5076b507c2f5c901d4a0f860085d24a0ee0a050fd8821c485b20d96b607c2a5c1b6e091905029c6dac81f700f054b836dc123217452407c2814a76d700faffb8339c3dae09193ffbc5d149d215ff7abfb85c5c196e7077059f55fdeb0ee091939fb82f5c3dce174525fbc2814bd6d73f7860085d241d3a176305a19d5dc1d221f0d050285d141bce2c8f050883a9ce9ee624525d1828b4102e17e7143b836ac3db60e4706138349c3e4e0d83052185e0c18ce0a5d21a8833e45d361fdd041c8279414267897158a5d3de16c617630fbe89fc411fa0d6306a582d2c2e961f4b046587b1c17a61fd30619828cc12660cab04d985c2c1096082b0639838ac2f160e330fe382c9cbf8e0817052188a5c18cd7577860085d24a0ee1fb1043887c34140a17450feb90b64f55a2c8f06cb838dc10c20a2d37f889fc41a96174b04658b62c17a60c33049985ba413660c7307199bc6ab8ef17830fa1829743f2a0ab506ea9b9b411017877a7e19288ab0ef09b106538375ce0ef0919283bc5d14140a5c3aa03bcb504bd6d7fb79599822aabf6f0deb0bf5832ac1b561fc7045d9a7e28f6f091b1439821ac144e5b90a5dbc7ffcc0ba0d3ea9dbc3a7410c65eb70fce82174e36d6db78455826ac3f563ab50655836ac10d61ec706138211c705571b7b308906dc3e7d61b7862d9fb0a836f0bd9256d89a42bd6f70bd2b5b822542e1e4e90ab5bd399c13f20df905fc833942eca77e7325b8243c125e08cf23ee918f4cc420dab317283094576d64b7ac9b994dc1c6a70b723ee99bac115d70b7860082674163217190f8c82604191e1ff705fb97f5c3e1a6b45319885d441d12432506d585f44ec621f7d057589784daca0c250516833c497616537a49b87c3491e247dcac9bc39d49c6e4937ba92998443d9e1f2f3778918f4cc427aad2072538de1c6a42d727eb9b0dc3fee0e573eeb9f0dcdaca0a2d280b832bcf4425040be1bc7df4e06e3ccab61bc3004133a4adb0bcb87e0419ba5fd707449f35ca06e0e8eb81bd705cfa2d5037abeb912941b561fbb061a57f5e2f6e0a11297553f5e134e546b043355f5e1802099d36eb9f75c95b60b190b8c87c6413020cdd1c7b85edafbaf1ff7239e821dadbaf0e892ceb8395ca02e5c1705169f45cdac959d786008267495b66117058c87c642f2e1f810bae8337417ee1f7d3e6b9b594186a0a2d0fdd8263c1b5640973c4b82cc449e142d7862797c6af9af0c0104ce9855cb82e7d1736b2828b4a02e4adb308b82c642e321f19044c826043f02175d066e82fdc131e0e8f204b893c41a620b313c4b836ac10760dbb06e39d8ec19aa5b972cab8348c2eda0a25073182ee4199a3ec10bad5655efa1a0c1d07519ec1c861a0e62b0abc3004133a17632252836ac13560aeb062d820ec1b760dfb0ffd87e1c1b8e720d058c85c643e32089904c087e042eba0cdd0ffb82fdc19aa5b97074682634a276763b37cb8284c62720c1d12fa9ec1adf2f176306718ebdc72f2176d054e96e8caaa15b97b0cb912941b5609ab062d87fec140e1f8706e383004133a1763390682c642e3209390fbe9b594145a098f203183a3ac32f0c0104ce9705cfa2e6d6505169405c95b66117058c85c643e32175d05fb83a3c131e4097071c834c41662789706d587fec140e37f3174b9f432f12f176305a187d6c1c8e1fb905dc8264c150540978fcd8216c18b60a5b065583aac1b5617ab060d82eec100e1fc704dd85fec124e0e8705e395d32fa2f1f7d13f88352c2e9608cb05e9830cc126609b30639838ccc22e5017288bc28b4de3561178600826742ec64adb058c85c643e320cdd0747824e418b60a5b246a836ac2f561f6d1df982f1cd896360aae0bc21845a2208330719830cc12660e2b046589fc4daca0a2d200b9405e3fee7aad05575005e95b6098f12788316c1b562696bbf3c3004133a0e9504ca82e5417ba08e70b6b8287c1bbe0d81042082d7411ba)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff4a00954e4166d94018fff95b3caa721eff06ff8367c3dbe177f25db660063ffe5539070b6a0063ffec00104d38239c182e0e17058b92f7c2dcda001bfdb89e9380031fff33ff826c42f2e08d70b6b824dc927e0b36b3ffc26742ec61fff2b679d5fcd3fe09dd05e185f0c17c617e305db837fc3ffa174504e9826b414c679ffbdcf91db43d8d69ff860087ffc95fe717f377f835042e6e0ab725ef5bbfe3ffe66ff0f6f82f7cb1fd66ffb9bf91bfe2ec61fff06099a8fc3dfd4aff84ce85d8c3ffe54ff0b6e8204c156e1eff04d6975b4a07d54ff8fff9bdfcd1fe1edf2c7fc26b4bf5d68ffaeb6983fce1ff1fff2a1f85dfac1ff1fff3cef9977c135a0cf6b7bfc30042e921fff06a0820a42e6e09ad3dcf83444bada0d96b9bfc7ffcdafe1edf0bbf85efc195a79deb6bfc26b49aff5faf37375d5fe3ffe0d3f06af85cfc127e0bd7045f969fa92ff1f17223f5c5fe3ffe0d37056f85dfc11fe0aff3b3f9c314a87d767faa9c8357c2e7e093f0447969fe94fe766eb53fc2eb411ed4a7f861695824d8fe0bf93e3f509fee18a0dd6be3fc7cb4e18a0e3eb63fd91fc167e16e727f88a9c2c8ff08313862511fe180217490fff829041c820b11064882a4418520ca70bb38245c2e2e0a97074b8923cc37e1ef904fc82fe412ca1765063382464e37e080d0f86822341bce1ee72a9c8274c2e8a2c8f043082844989e0ea6b8dfdcbc42e8a5498b0dfd3afc101a0a0d0f7382444933d4ebfa35f99afc1bcd56bfbcef87b9acd7f1f0d2ccf51afe1cea3c47371f838d410c65da132918274c12325d3f1688828b42fce081705b185d8cb33e174535d68a1dc9a9e0dab25d18c79418460d2306138284c14ce1793060e87c741cda702f267893f0c139608e30fe987c0c3f8a0b2b0b89574fec9aa0ea6b69fc2844591d4d3f8ba485d8cc95e6baeb29fc2b9c13ae091f056f830fcd75d493f845b826dc1bae3ad504e9822341232699eb71fc5d24f7be1763311f8204c18261f170b9f9a8fe135a09190ba282814adbd623f8ba49b0fc14524bdf0f735b0fec87e0aff3a1fc24fca87f09ad3737590fe68724a5f23379b97c122208bea41fc23dc1b5a6e6ea81fd297cefbe16f7070c83844111a1745212f5df7e8cde7b9f0708827da8fbf09112ecf5ef7e10520ab735efc2f5c97bf09ad3cef5cf7e2e9209ad2eef828a43e2e79deaeefd297cb4be6caea6efc24443ffe795d3b2f5977e1c6a17ad3cefc2444f73d59df855685efad3bf099d0bb19257cb1be0add07018340c10260c13336f85cfcadbf09d3271759b7e1c6a5da1356f97964f1bd6adfbc6f8ac44145a0d7f052182ebc99be17ef3c3b823ba99bf17a30452823643ef229990f6d5e37edc5e16f6ac6fd237cd1bf09d31b375237e133a1763372f838d410c65da132af8274c9f8e0bc30be18208c4f4a4af50f63827dc19562b11051685f6c16fe5459052187ebcec76081f3c3b833bacabf17490bb19e57e3d8a09c504af909d292bf1fff0f7f837fc1b3e177f25db838d4ecbd6e5fb7379ee7c117d765f8fff87bfc1bfe177f2ecf834fab4bf08ff057f9b9ba94bf1fff06cf8217c12be6e6ea12fc5bdc81da0a0506179417c1bd617eb0655836ac2ed60eb10558884a41aa27ff0a82fc3524c9a20948a02fc5dac1c363e68afcfc30043d8e0bc7065585eac11560a5b1b7c5ee7e2ec61fff2ecf87f8c1d2e0bb706ff8223412327214aecfc7ffcb3de499f046285d9c19ae099f3ad79dcbab33f17453f0f5a67ee7ea0836a4cfc2814fd3d719f8bb183a1c184e7dc511505fa7e180217490fff9787c19220a910748830a4122e0a8105c09547c1c2a09150ff292c7c1162099d06b582dac2ed61f6b065583aac1b5617ab05dd82e1c1336175b062d829ec130e43c5054e831d410ea4a1f072a833d4146a08790bbe983b2963f08b105b587dac1d5617ab0bad8291c130e0a9d1ed687e9aaa3f591f3e0f836ac2ed608b0ac8fc22c41ad6176b0655836ac170e7def2df75f87e10c64baeaf0fc7ffcf43e173706cf85d14fcde0e752a775e87e2e926e6f0fe49307a943f099d29b6836ac14f61f8726765f07e18b60a7b0fc3957b2983f091904e985d14133a68511564836ac1d0e0c271150832743ffa3531043a831d44a921ec70b9c87ce41956177d075e90bc2b7df43c504ce836ec14f63419063a83af42da97def84ce8316c14f61f8721e2821d418ea173906aa98f12b3df1fff2377822342e6d71ef866c8e8aaa3df176305a1830949dde298b0f8982a0a9ddf0c0106128354444be2a2ea377c7ffcd5de088d048b5abbe3ffe52ef04468367aa5df088d0ba285c34a9dd7cef84d585e6c18b61f8722ba5d3be95060e28aa77c7ff4140a47b73fdc914742e922e1d1eee8c4741b56176b06ad87d6c16760e4706139b5bcd1e27d6f0552832941c5228cb06b18258c648617851ade5f5be3ffe4d6f0fe75b5be13ca595ca6b7c7ffccade0ea517ba595be2e92099d0bb182d0c1c52298b06a882e9419720ce31c945f9be3ffe49ed0b5f5b9beecde73af049f5d9be8cde7faf058f599be12327848a337d81bc111a5a6f848c941bc2fca0c15048a82c543da628010fe38209c184e0cab0755836ac3f360b5b062385b6c13560a4332b2541be2e8a6a0eb037c246413a66ef0bfd7c290c8b5d5faf8600826743ffe0e9504ca8247c15be1edf048c97892d75f09d33b6752ebe13a65b4eb9d7c5d242ec61fad043682464111a58af3d5785c72eb5f0e15068a95294995d45afa8d78247c15be63250488824648dd551afba57824442e921763255787eb410da65e5355794794b15e7aaf86438835487896aaf84469e342955f772f070a834545a820e1b06d582234a6216caf846991cba995f17153d685d2be2e9217633257c7b14138a0919213a562be1222088d0502942bae15f172d05df542beaeda0c870743832ac1b5608ab2b9753cbe128a5762bb97c244491c9572f86009f4bc1339472f85a98dec418560e2b05e9830cc2e1608330ba5934bafa5f0c5b053d87e1c8049) (ReplayFast.packedGroup 6 0xbc70613832ac2f5675f505c38296df8c3399935ba6f1863ffe9da0ee30c30042e928aa107208324415220c290b8b911fc3efa56bf071a89fc411fa0d4b05a585d2c3e9608cb5ed09667c17a61fd30619828cc12664d4f0f86826cc2e16084b0415831cc2f160e33048c8379cbf8e081735d6bb6842ec617e717659bc341a460dab0f638309c3e4e0cab05218284c17760c67060e89034cc5993a18fff8285c1a6e177f057fa2a83fb439201045f6f686ba9ecb20eed0ed4842dfd9da1bcef834fbdb4308070603832ac1d561ec70bc38209c7bb595a1871a8218c11fa27f106a582d2c2e961f4b04658274c2e8a0bd30fe9830cc1466093304d985c2c1096082b063985e2c1c66eaa116888ac444ceeb6a10406824650d41b6a1848ca1a84f55a1f0d071b97f1c3fad86a1ae6c9445c1c6e0c3726889c67bd5430d97070c82eb4941d8aa18ba485d8d4e421fad0436831b4182e093706c78337c15be1f7f067fa8084e87e27f106a585d2c119609d30ba282f4c1866093304d9831cc1c66a0a1047b83864175a1f1d064383a1c19560dab045582e1cc36da0a196888ac44515ee721064382a1c1d0e0cab0755836ac100e0b870bfda51048c86176ef390c24643e39a721b85eb2c841cbe083f04e985d155642420936a76ac86bdea2d40e590c20051a420b0105b38239c1a2ea0210fbeb74842dce1745650082f9bba430e350ba282464140a0a4327eb63487ca421f9f5a90c218c13a65a093b67794862e9217635d1087b14138a08d7070f8247d40421f7d6310a98844fe20d4b0ba58232c2e8a09d305e9830cc126609b30639838cc56222d11048c909d4140a0c2d0f8a93cbcfaba0aeed310d50fc163dc621853b8386413a65448dd10ea0841c6ac42179108218c13a63f853b677c887a042b221d0108218c4fe20d4b0ba58232c17a60c330499826cc18e60e3315888b44413a69421288b8a99ced9d942186a29db3c3e5a0d6ee210c20043e0216d704318274c452a5876f410dc644f73da821c4109b5fc1abd8821d810890e4ecddb0218ba2a4803a043086304e996244ed9da021ffe0a008380430e353cef600861062afc0ffe0c30042e920c4105148369c92fdafc1860085d243ffeef4105a98234c11ca37b10615838ac17a60c330b7985c2c1066174b42e0835043f9208290fcb85cdc156e0bb7048cb7704185a09ad38629d5fbbb83edc123ef82f5bdb830e353862828142e8a734f0516b57061c6e0c37143b836acf55a719ec2e0f73041c6a70bd3862830b5d582091970e0a27062ec60813060982c5c116e472ef0e0f0704a4126094e0e0c5d8ddd828ec10bf187f8c136e472ef760c5b5c123e0adf269763b07ad8208d7049b961dbad8317490bb1beb049a5e1fad0436af103f58317490bb187b14138a4274f560c7ffc3dfe0dff070b82cdc1b3e1edf0bbf85d143ffebcc1050292b6c5ee9bcc185069dd3bb9831fff666087b7c9bbe0d3ee660c246529820b0f06c78213d6a0194c1cc6082d9c11ce0c17058b8325c2dce09ad349266306133af0c10b6e822dce7be173ef860e8305218209ad3abf64306bbbe0c3f26bf6830611ae16d7049b826dc1bae09ad04469a67bde8308010fffbad042e0209b1046b85b5c126e0b37045b826dd7682b64106eb6ed061c6a086346809c313d6830c010ba487ffd62820d410fd8821c418e21fc9041487e5c2e6e0ab705db82464d7be0e350431954e4185a09d372a08365c3e8a4a0ef2a0c28b41c6e0c375ca085d14f559b94184ce9c67c1b561ffb050387e1c1b8e174533066c506133a17630fffae90415ba16dd07018340c10260c13058b8213c3dfe09196b2085cfd6c83088d6420759062e8a0a056420820343e1a1ebf29f199b7b748317490bb187ffd50821fad04368363c15be177f057f82465d0820e352a9c830b413a6bc418f8e8321c1d0e0cab06d5822ac170e0c5b06e385d14e419944184ce828b41cfe0bbf1765908342fba0b230b9e83133d08370ff049f6a10610c6b580e420e410500820b9707078213d3f01904184008240416ce0b174fc060107df0216d7048f82f7d3f03086348c07be076502f781045b8218da501f7818ba485d8c3ffe08635ac0b700418261eff048c8274deb020a050ba2a3604145a0d7f043f990bc3d7e090d29f19a77c733208ab04d5832ac1b560c87070d82a7461620c9cc6c0d55242dedf581a37f85cfb6b03ec816940a12042e9217630fffa46043d8a09c507078387c123e0d9f04afb7004123209d306169e12323031fff40c0837fc1c2ea080c0c0c2465dd0208950587830fd7901ee81d3408393c3fbedc0104e9830b4e42a96818ba2a80047331a681874eb2a0418ba09d33b67830b4175a09ad3d04839db9503a601385e929fcd75db2818616b7003a50308010fff85c043e0208d7059b826dd7903dc0104e9830b4ed9dec81840087ffc101a6095624085c042f2e08d7059b82235ba01c481fc40a12061a328600fc40c7ffd61020e0f070f8247c1b3e095f6e00830b49a7db081c840824653e0190818fff837fd4103178f0b6f87b7c976edc01071aaa8033e03088d0f869c2f52e02dc01044a87f7c13a67ff6cb80c30b58e021fdf35d771c0613a6653f4580af404133a176305e185f0ca39e09f6c580ef404117e09bf051694f8c140a1745246f9ccc4ff6e3998de80d41dcb4dddd01840087c042dae09b7213fa340613a60c2d2c3b6d4063e1e28193cef654062e5a0c9ef280c5d8c3ffee90158808204c2f3e1eff06d6940fbd20317630fff82f8c14bea10106ff6c40722020e9f6d00644063ffec6013dcf68407bc020dad5b00ab805cc027b9eef00c23dc12ee38393dcf6b8062e920a290753836b4f73db60185738275c187efa00f300c2bfdb401a601871a92f7b8c030dad2cef618062e1e56cefd00d7ebc1b5a0976ed00c7ffc1a6e483f0bbf6a806185a79dee500c32b4bb3e719104d598ee4db6d920184ce8274c135a6d7f04ee9e7fc4f49bc0186888365bb8031fff5400838d53002f4012a9c85cdbe803)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8671ad5b62c61c6a4522cc58e02c43f3e095f455082fe419ca176505d6829dd81629501058f702c687860a6ec058c2eb5d6620e350f96a5cc413ee0af74550b6d443df209f90ba29ed3b2e630bd90ba2a1cc417feb520c398c29fd64421ef904fc92b6c195deb31c598a2a84135a08bec598c26b56261f33184888c4acb01a43c50600826752a627d3906cc82e6480be60f10ba085f741b561fd506dd829ec2daa1fb4ca98c3004133a7d39202f836ac18b61fbb053d834e415b20cd90bee85d042eaa3b38d898c2cfc117e0cc33b3f784c63ffe262f0f7f704c6133a17630fffa534518620add0b6e87b7414060e0306818204c18261f17055b8277c2ffe1eff5da885bdc1c32ca310b9f83845ca01ca31871a85d14142209d30502a3604101a6e2f04fc82ebc185e2c2f06d5826ac18b6656d5e28be14318631fff7418834dc171e0cdf0bbf833fd2742bb510f7c823dc12320b45346f7a0c71062170f04a7b584310630c010ba487ffd4fa20d410be487f243dae173706db82edd76a20d97070cbdf4417aebc013dcf7df4610c6174504e9baa843df2734ed3e8c7ffdd3a209ff06ff8245c1b3e16df0f6faed4419ee0a190fa282844140a47b756e885f94182a5fb73c2e8352412920dab1dfa9f3bb5ba30c010ba48c4747bba2c6d06d5835241292176b201ea67441cd20c092a418b23b33a374ef0ba47a74618021749048cb7b441c820c91054882a5c1d2ebed1050285d1413a66d3edf68e83441d4dded185ec828156da2091f041f830fc10c66baedb68f008555a20e1f0bef87f7d154209f9059782b3c2e8a53c304319db3b55a317490bb19e57c2e8a099d0bb1a73441b860bc30be18274d2d024af55068827db39a38aa104fc833942ecad4d10bd79d70c3e7dd4d184e9992db29a308010fff82c04162208a704d382d9c11ce0c17070b82c5c192e8aa10f7c827e410cec021337585b9b41a31fff5da88225419ce1ed70b878387c19be16df04ef87f7d1a421ef904fc82cbc159e09190ba294f0c10c64ecedda8c5d15d6a1db5186fc82bf54041eb518fffb9c443df209f906fc82fe419ca176576a882e9c10ae0d0f05c787e3c149e0d4f41487b546133a17630fffa9e442dba080305018380c1a060813060987c5c156e1eff05d7830bc585e091906d5826ac18b6656d1ccc87df5b4a2173f044688de460320d6b05b5832ac1d560c1b056d85d6d4ca217e5060a87de4187217b8d328ef1445ef20cf906128b40442c1da518ba4838d4988a0a2d04e9835fd78a290517c28832ac46f20c9d17bc8306c143a7510de28c5d2413ca0ea538dcb3e4419560d6b05ad93bbc2f720e29061c8286c72ca0eab0b6d7e1462e92905106558306c15b60cf90fbc824c42fa20c393a8892b4b20a30c0106b582d6c2e761f154fc887ee4e3de0e38cfc8c30041b320db9151773e462e920c1b056d838a472ca0d51061c92b4b4f231fff6dc8834dc2efe0919346f76e463ffedf117ec8837fc122e173706cf87b7c135ea391071a9d70b47231fff3b2f824441a7dfd91860085d25cb220d410be487f24176e09195cb0838d413a6798f6ae079646180217490bb1b8a441c820c91054883a4418520e97223f87e9c18ce1f7d0f6182464e37e088d0f8687b9c10c627f106a585d2c119609d316479353c17a60c3304998218413660c7307199445c102e17e7176582c8c1a460dab3c4b87b6c184e08390509826942ef1e291de488247c187e829184318274cd19dbc918ba485d8c10c609d35a4887b14138a095f33376d246133a1763048c93b3c1aba1ee34b4087ebc1c5e27a5398a87b1c138e0dc72fcf832ac1d560dab04558251c2eb60a470bb595b94a3de7144ef88c7ffc2e2e0cb70fcf8377c17fe16ff06d79bfd4eb860b3ef388c7ffdac22ab114d888200c2e2e0cb7610866c4740421f7d65886ac4611fe93a0e588c30042e921fff7e88835042f921fc90b9b82adc176ef960fe88c7ffdda221eff04e9ad843da2317630fffad84416a60b1504e985b4c19a60dff048b8367c3dbe0a130fe38309c19560dab0fcd826ac3f0ece11071a89fc419fa0afd06a585d2c17a60c33256d8242c18e609af1588bf1839c231fff3b2f9c6441a7db6118431a5843ac230c4f2b6765846180217490fffa3f84101ab21106a085f243f9208290b9b832dc156e0bb762b06c8463ffebfe149d0bf0442e2ec2118fcf82ffdbb41fc118ba487ffd40421f7d0b61ad04418520917074b9667b68231fff4008837fc1b3e1edf5e30838d44fe20cfd057e87cd41a96174b046582f4c1866093304d98242c18e60e331588a998300238aa10506bf6837fc3099d0bb185b7410261f170506bd6031fc3099d0bb187ffd45c20add0b6e8200c14060e0306818204c18261f17055b87bfd1382a0210fbea0f8456220c73061985d2c4fe2f580c1f0d1bfc2e7e27f1067e823f41a960b4b0ba587d2c11960bd30fe9830cc1466093304d98242c2e161fcb069585dcc1096082b0639838ac2f160e331688b1b84140a1f0d0f5f97f1c1afe5e597b708358c1b8e0dab06178b0bcdcb1f6e18611823bc14860baf266f9a8ec2fddc6e1848c828147ade0d6304b18308cbcb2511706bf85e8c2fde087f3217823bcd4761ebed170c26742ec61fff49d0ab58413ba0bc30be187f0c3fc60e9705db82ffc1aba0dff13d2a80843d8e09c705e387df419560eab0bd5822ac1836080704dd85fec14b62d416070838d5d041c0e1860085d24117e27f1047e8352c1696174b0fa58232c17a61fd30619828cc12660a051ccc826cc2e16084b0415831cc2f160e33322c9cc543e7209bf366a97f1c16fe0a7f0626825343eda0d1d0be0838a4eada17ccd6b0c30042e921fff6cb0835042f921fc90b9b832dd8ac3a0210fbebe5872b42b961bcef82f5bb2c31fff6e3085bfc122e0d9f0f6fa80843efabc61071a89fc419fa0afd06a585d2c11960bd30619824cc1366090b0639838ac1c662b111bd88b4454cc31fff050292b6c135e61f9288b825fc2f7e2ecb3786836ac3d8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdd73cef822342e5a092d799865ec63ffef3b1046285d9c19ae0e9f04cf85e7c18be0a5f04318274cac1276cef9d8c7ffd82620c2d51d88d5dc3f1da3b18fffbf6c4491e0916fed8c7ffd3b6226770b9b676c63ffe99b1060b8337c2efe1f7f047f833fd27420bf9067285d942eded9b13857824fbb36343c3353f666c63ffec9b127b487b7b93630e9d0fffb84c55d621f9d06e18397c13fe8aa10f7c827e41bf217af6c58826b43e7daeb18fffbd2c42dfe0dff070b8367c2dbe1fff05ecaeac41a7e1fff3cae6eac63ffe0e350ba28281495b609af04fca80844fe20d4b0ba58232c17a60c330499826cc18e60e330fff85efc3ffe0ead3b21833dbe96358914c5882d9c192e8aa10f7c827e41bf2) (ReplayFast.packedGroup 1 0x70bd040082d243ffe97b10f80826c42d920ca70bcb8235c2dae0937059b822dc136e8aa10f7c827e41bf20e57062bb62c41232))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 111, 113, 145, 169, 180, 193, 206, 249] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 84 ||| 2 ^ 90 ||| 2 ^ 111 ||| 2 ^ 113 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 249).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h111 : (2 ^ 111 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h65, h79, h84, h90, h111, h113, h145, h169, h180, h193, h206, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b72 b84 b90 b96 b103 b124

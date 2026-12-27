import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738238467)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 2348867587)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 10939949187))) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (leaf 110511187435657) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 119691183116071077963448452)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25840603766799) (leaf 43432789811215)))))) (.fork (.fork (.fork (.fork (leaf 43433863553039) (leaf 43432789794823)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 96217938911367))) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 97316511015053)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119309428007063))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 3959676955) (leaf 3959644179))) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 1302559) (leaf 18144022454295))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351)))) (.fork (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 33538124898317) (leaf 59927477723179)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130304812884133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 34637770743823) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 64325524299827)) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702859460757)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 65424767508519)) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161687) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))) (.fork (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115943860034904130) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 56630687948871))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 57730333745223))) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221)))))) (.fork (.fork (.fork (.fork (leaf 57730333810761) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 128107132035271) (leaf 128107132035209))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625469003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793800333) (leaf 139035177055746581992079500)) (.fork (leaf 52232238784527) (.fork (leaf 52232104534087) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 52232104534031) (leaf 100949364644900102929465414)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 1712209) (leaf 62127843434573))) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 62127843418129) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 140244250453817950360633488))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 121510330671253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623)))) (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))) (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212113) (.fork (leaf 141302345474265) (leaf 141302345474257))))) (.fork (.fork (.fork (leaf 123709890896033) (leaf 141302345441489)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 7718396003) (leaf 7718330435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526599))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147497805479605312215908520) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))))) (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423))) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528440295513) (leaf 66528306077785))) (.fork (leaf 66528305946681) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 2089087) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4235779) (leaf 4268551))) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4210987) (leaf 4243755)))))) (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4243813) (leaf 4309349))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4505997)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4456927))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4555259) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 11274616843) (leaf 11275427880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11677319179)) (.fork (leaf 12080021515) (.fork (leaf 12214255627) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 92368640737296) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880))) (.fork (leaf 123154966773776) (.fork (leaf 9664552976) (leaf 15771762704))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664618512) (leaf 16308633616)) (.fork (leaf 136349106503696) (.fork (leaf 10200743955) (leaf 10201751576)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851))) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 14698086424) (.fork (leaf 10201423896) (leaf 15771828248))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 1335403) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936))) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 11275165736)) (.fork (leaf 15771959336) (.fork (leaf 11275231272) (leaf 16308830248)))) (.fork (.fork (leaf 136350717116456) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 116559910174766)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 109963242962996) (leaf 112162266251316)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 117659824472116) (leaf 12080472116))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027)))))) (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116561923440716) (.fork (leaf 117661435084876) (leaf 13691084876)))) (.fork (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (leaf 117661971955796) (.fork (leaf 14227955796) (leaf 15772319828)))))) (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 136353669906516)) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))) (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1925339) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xf140ecb03cd189d516bc0f16073f81d981e7e079c03d103d181ffe07a0479b839f81e6c627b316f22b5cc4ec8b7702df01df90f4262e147a3814fb0e3c3cf90f3cd79ebe3962d830f4a1fa10f108b7f30810ffe84ef813c009e204f202a0015040a72053c029f03ce916fe0b7b05bb045950f420f4703d223cb91e5eb4ee03bf23cf90f3c897a1aba04024c52262821e6205cf10dbc86e046cf0369c0dd00e0f3153a75b91ad4958e6fe4033ac0f308d1b069b014a015348a66313e07998249224997580973406c321b1919d40cef069501a681a0c15806f8d81e6113d40528054d25ce014cc049a43cca24db13f58a2875809abd4363233bc1a0c04122b011d6e46b525639bf900ceb0c00a346c1a6d89f2085c15900ac0275b9d38c24b90c795b9e0c7967da0b8205c0313b01f9822ed7c72a1e81e921cfc07a2079f83c580ecc0fff03d0389a81cfe0f4708b2e1e98457825e81cfe0f36079b83d1cc3d289df0278013c40a800539029f01e701e8c6256079d378d9c06a624c738550f43127a1e91152c0544051d9890d052543d00f488674ad610f373103a28a80a92054a054b015101e2c0766073f988e80f442530711e387b909e43aee1e8e1165c3cb08af079f894c10f440f3603ce188bd15ae0f4730f4213c2e08c3ce9a1e807a103d2228e81e8e61e84278013c40a800541029c814f00f308f2e4797b42c116cc4ddf479f388240b1c62144374236780e3c587fa21509267108a22a8a2841001124cd87f27f8222380890081e6cdb049a8bd222c6ac3fd87d109e004f1078b01e881e7e0fff03d021d981cfe61f6687a01e910ce80f3608b2a3d1ece6c3ce91e8f70a61e2c07a207a381d984a608e7fc3d30fff03a603ba80fec8fef079f81e281e8c0e7e03d083cd8c2a08ad70765987241e6e6148687a054b5180c0d6b5052019d80d9014df03ce01e910ce8058e30b3a1df90b4404bc02e0977d59c8688afb0230484079b98521a1e80c060a96a18180d688d6a46b5a1ad919d40ceb033b033b80cf00cff068781a301a5e0d3e06a3035681afe0d36034281b201a5c119e0a6f810c00f3807a4433a185c8ac70617545af015c016d4619f4457ce428655b3bd41e7ce16743aa3377d0a880a37051d15fd80f3287986b6c358bc0da40e46039918610150cddca452d819781e5e8cbb65a822e9c4b5039ba09248cab45378291c0a48092e432d223bc199c090f465da13e00c640a1a46378ca69c32967d06ad5859e14540a2f30b3a2d98c2cc079e42df177d516344e434457d821b0a98f3e82c718571090a615b0a94a1318155c082f457322d1dc02c23699a1c12142a528aae044302b9983540b47062f0b3785bb95b40c1c177d61d96079c079d23cdcbd505fbe5769980c43d2439fcc1fe613d4463839dc1d940ea6709f9845876fc2b5cb3837efa0f140bb74655a3ffcc2488bcb032e032e80e9c0eef03fd23afdc25e61161f9d0ad72fd7984a916fe61001ff75bde3093980ec7fdc19d0163c4f99713b2530708aa3a5c0ee807dc07f783aedc22e8b5e2f8e22b5cbeee8670c16f5dc842c8d0e18765984101cfc610f43aa2164653ad8320bee2df7043b0b8424c0763ffa192c61052fd4228ec3c4425be77442d781cfd84060ce180c6bf388670c10308af305da19b819bc0670053b029ec14fe05420a6fa57c01b1c8d8f436421b250d948cea0675819d819dc0cef067f81a481a8c06bc03550359c1ad60691068701d9b06fc2c6a761583550f143d2245af094c10f488e7e076583cd81e7f674e4a60897a03c5039f8176ee0cb45e583bbc1f9cde601ff760c6306437d5efb8579790fc17dc61dae0edb03ba03bd81df48ede45bf81650c06a602b2f113fa2876581d980f440f3fc1670fca7019b7aa0c0637ddec1426092451501e284a608e7e305297dc1a1e85f8345af01e701e6c0f47b86d0ad7305117ea43d24325b01b42c681cfc078a129821650164e6094687a17e0d16bc079c079da3d1ef6443f1920c97acec120078ac1090fff040701d101d1c0e9a43a7181f1192c50f4301894f41c06a1cf21d96608103d16080864b603bb03303b2c1e2c0f36129821e701e8e0e7e079b981b00f145f1c6f87981a12b02606f2f640f3bb036a1212e604172a6efc2b5cc0d08f2b45bfddf2afb8a2d7afce43ffc16340e7e302ea10200ec80ed70775a165302143c581ffe604f478f01f200f9207d047d517e710b280b2705af03e59bd901f324a60897a02ca01e28c0920f37bf390b5e079b81e910ce8079c07a395fd879d410241db60ef6077d37b910ce80b5eb0550f37287a01e881e7487663018dfbe82e0010daf1b43fbcbf963f2a09080519079f81e840f1460294a610b7625b8de36873f03d1cbee28b5e2fe8235ad0cec068508cf180789deb806216bc5faa6fe833d402f7a4f763a810cab479b03ce90f3807545a771771d16bc0b7b05bb17ea9bfa0879e479f2301cba7c06b446b5235ad2b2087994675033ac0cec042e067f81a481a7c0d5a06c3036581a360694034281a400d904edb08cf17f20300207986ff103cbd2b3a04d405330d5d020121efa4291014a00a540f2e684f8cbbafe98269c20f0065a462781941bfac3550446b81718091285a4166d0a4e082d211e1d2257f4514df7edebf9e2a1a3add7eaa6aa08530032d2313dfef43a5c0ee80f9ebf5b06b446b5a1ad919d406760677034bc1b0c06c806974acc873f81d981e8e07a2079b894c10f397ec209248a86429281498125c865a42e8cfd6a7735dc882bf01642f8a43ffc1dd45e950fed0519bed30f47bf3b0bb743d2219d016fe5f9d45e70eb950f10de3643982408997a41e72f5443ffcbefe8ad72fc117e4d118e077667e1141f0753412491ffe5f834232011941dae07740775a3bbc1dec4ee567e117b44a15243cb425e0ec6af8e253087ff82038be263a6a1cfc0ecb078b17dc11e8e076603ce01e8afba43ffc0fecdea80ff10fff03d237aa03d041e72ee443ffc1f968faf07e703f281dbe07e8be2b0c960338143d04a60df1c47a381e70bb8e8b7605bd83cd81e7c879e67bf93cd09dce075444bd5f5685bf87a48338014640f3ccf2308cf0e819085c5f464acea58d91e7cbac046c3233a81b1c06cc9dbb0cab479f2eb011b0c8cea06c701b30b2ea07996f8f04024be3a5f1f6f9683cbd14cc1efa4291014a00a540f2e465da33380cb48c279dc90cab4b46ae6ed9dba4eda0797219690a5024a5432f01b8119768da7029a14b48e858798a1d6c0b39ce09801af898f3a846d831580ca48d87467581a60e40d7c3eee3c4192f58d3f080ea88591073f50e1824922d78bdcc8e8703e8812500f94cfc2287a03abd1f5684f202c882ddc0b7c05c12085a3e6d1f34878042bf05a702d66096f0218854c91a8e86a44352a33ac0cec0cee06ad81ac81aee067c0341154d114fe08da10e25ee0af70a13caf71d3b9476f445957a443ceabdb63cea176c8620445b220a8472f3e52a1e85ed4474d97b55115e059183973d221d7d4fc22f68839faf66c124908c804652a1a3aca83d2217040efc875444b7d938879b01e91b3de06742f5c2121008600b66277a97af4a83364c214540a37051d01e65b3e61e62b002077e451d966bdb04373020f380ecb2f3a85d880ecc5ea343d1039fcbd4e8fef07e522dfeee457a90bc740f47bb8d0b5ebcb95e9b03a403f380fd00fca03f4b7721bced42160f48de7a2f4217a4d1fdc0fef03c321702ee457a4516bd7952bc745e8a4787b78fd085c0436218b8ebfaee3378d90f10842e021b10c5c3b0c249909320e9e03a8039e90b805e354217010d8862e39dabcec0e7f07a381e8aee442d7af2ac19c014f60a7f02a10537d1b1c8cea067f81e910ecc04926f3001d20bcbc8b5e05bb853c50b7c07e447e3ae95dcc8c2dfc1cfe5e3a2f1e5bdeaf2a33e1cbc96bd222f2a81e9116fe3cea0a337912bca45e500f490b7f1bb194f1a87a142158d2e85c01e45b912a7c39791516f60b7f03ae379003b14dd8c75b51bdc0ca297bd122b1d40828cc6f783d117721bc6c1fa21fdc0fefbb910fff03e823e981f5577c21e8e5de203cd03d180f420fff2f1021504bc52874403a283b68bbe01f424a60876603c5039f81e6e0ecb073fdbdea5ae117a876343ffcbbd45df64278013c80a72053c029f01e81bbf00e7f079b13bd40ecc0f3703c504595206486d2079da39f81e5e86d1038601c381c8c4b565aba07bc4180c10091cb6817691e7cc40e05cf01e79b6f407a46dd05884873f81d9a7b9439feefa4325ae1ac39f84a6087662ef6a3b5c1e3c07c8bb91078a079b83b2ee9ec277c1cfc0766076581e284a608e7f079bddc883b303ffcbbba84f21a7707a083cd02ed91ffe5dd445df817800cb00e9f2ee68ff683c5039fc1cfc0f3703d083b2cbb9094c21d960f46073f5dc8832d218b8dcbc3cfc1e6c5bde2e9ea2c681e74859402c91765514540a7e029c1768c0f4885180517176d169dc8f3b6ed25cbf9e45a12f0a7b49009439a239ad0e6c8d9e0369036a81b9406d106eb8cbd0704226460f7138c382e306742ecb21210097856ce5a772e275891cd77867dd01140a6d0561521895d3a0efd5d84464b019d0bb1e84842e9cdc1283bf212f0147656ce6bb701d511e76d77867dd01140aee15dea0f48dd7c425a012f00efc8754479db728ae0957584baa8077e43aa23ceda766842e25ab275b90d688d6b435b233a80cec0cee0697834f81b2c06850364034b828b855cf2e5f83cbda614851ca49d0ce70339040250e688e6b439b236780da40daa06e501b441bae5d5369870754aea893ba43bf475b90d688d6b435b21df919d40676067711e0c833a382121ea034bc1b0c06c8069701e790f30cacc1e7d0c06b6275d38424203ce9b85289cab975389c2e9903ce9a5b2877e67810f3b82bf17301192c0f3a420021df9b9d48a2a02a482a58146c051c03cca1e61ba0807545ce1040c93bfa4b564369030183adc86d106e301b900dcc070c038701ad11ad48d6b42be22bdd19d40ceb033b11bc80d780d9a036402479a672883b0ff20fdfc475c12490b20536b2e6092d593adc86b446b5235ad19d40ceb033b033d81a7c0d96068d834d80d0a06c80a2e11bfc2bca9020054321969148f2b2eb9a085902e73210ba9e750744b9888c060eb721ad11ad68cea033b033d80d0a145c20b883cbdb97e53024804a1cd11b3c0dca070d01245951a12420ea8b9c227a5173113adc86b4467501af016364e450819244321c0d3ba514fc0a77971b042ea76720a4b86d419c430a01108ab664a9295fd0f3603d083d181e7e5bde2e5001d5112de5caa2e5103ced0b244f726e1b210b80a336c7214545ca2079da16489ee4842e2d8e02c7aa9141640961b57b6115e097a02ca1712514540549054b17239085c4b712e2103cf90f48d9c6051b828e80f32d5040f314b565253277f4180c06d21c6981b440e1c0e46079dae5b41e7c8b1b2e2f01e918bd056d719708cc900f30879943cf2296c11ec08db2e34a29e8233c8d074342233a819d60d2f035c834d8b4025a00181f3a4067ce2fb0819fe86814523833a80cec35280683834febc0432583adc8c0705b38e2fcb62606b446b5235ad233c18014675033ac0cec3865435e0346c0d280d9a034801b229d3570d90a325c4225bf2301871a65c341e77042e1bf5b2dc40da28f3e436902d9c1cd643cb4804875b92b20e7360f488674b2e7051925bf230183adcd343435a258d919d40614035e02c6c61f570491454053e053f029fc145e0516028c81e701e8c0f3f079b01e910ce85973458d01648b82656324aceb067196643cee9f70415e0f380f46079b16dd40f420f3f2dd016f78b7e284b402a60152812f4105743752375d0da40daa072301cd80ea8dbf603d236535adae40f952522cb16d96c3258a5e652d3479da2c6a7b056f75115e096f2df423258a5e652d3479da2c6a7b941e910ce841820a7d83ced9664419c2ac6228dc14755e660ce167be2b3a07544797ad3b8494c9d1f25bd81b48201206d1038601c38ad9c8b87220701e79b77e8c96033812df916d61e624603075b9154e06b4467503568b6261144300359ef03d2317a096acb2ca051b828e896c8057c43cca1e611e7c8aa7047b0236cb468853a08cf2341d0d0886854687233a819d606760677835681b340d6b03650d7cc59d4277c09e204f202a0015040a72053c277a92d59180c07544797a3cb969dc24a64e8f8f3103de24b7b0b9e2e34c0da4100902ed25e941e76870e05c382e780f3cb96d079f216c47d78db7a03d22e90125f6fcee3adc86b467eb233a81b2d1a62085c5b4d4457825e80b2837eb4ace81e841e5e8f3f0368ae0b42f483574036903ced1e7c900920732e7350b620b872a7b90f2d2b201d6e03d236d5d0a8005397e770a37051d01e650f3088f6046d968d16686919e4a858cffada2a277c152e05490acea25bc1e7e07a1b67b07a108b281d511e7e096f2d9aa15300a945b36464b019c0a5e60f3b42c914eee7b8d5d903d256c700f4886742b5ca28dc147407986d9522c680b2457991e775b2842c85799879dacbb8659405ca03cf2236c163c56d42b742cdd908ec081f708d0670297983ced0b244f324eb721ad119d40b1ea77504926d2ea2d780f489d6e46038181416ce0b6b064d832680d688d6a46b5a1ad919d40ceb033b033b80cf00cf6067f81a301a5e0d3e0350836581a360694069b01aa81ace0d9a034281a400d900d2e08cf16aacb5765ad8423c823bc2be4092e6d6d105c00f44075444bd03d1c0f380f3e48bb23ced69dc4b71883b0a6f0523961fad68a29bc1434850e5a75026790842243e09248fff0543229780a5c065a45d3024b9b58c88d60e40890f8249227a84862899e65a901084084c090f424f03319186e2c5e0924885e2d568cdd9b55c0a864297011b0125c89ea049d090c596a4116214df6ab211df01b27392cdda092489ca052d96a61150cda6604f504249121c08ef0243024b90a4a093e0b1b01318105e8ab66979b3a68249275b90c0a0b6705b5832680d688d6a46b5a1ad919d40ceb033b033b80cf0068c069f01a840d780694069b036680d0a06900364034b8150cda6604f504249121c08ef0243024b90a4a093e0263020bd156c857e297981d5112f407a208bb23d1c0f3834ee079f32dc699cc124920400a47052301969125c89a70334a2568274412490f489d6e430281ad11ad686b64675019d819dc0cff0687834f81ab40d7f06c301a140d9006ac08cf168d511ec08ef0597024b908d439fe4413168ec150cda170527012800b35681214de0a5e028505e7d0cb48cbf0ca11a0d122d0492446d8122519fe86804340a33a819d60676068381a241a34069a06c701a200d300d5b069f90648b4308a5e029701969125c85c6062d106a910542ceab3fa124a09249d6e435a235a91ad68cea0675819d819fe0d3e06c3034d80d0a06c8054324080148e065a4e9c892e832d218c00c74194211b72a42176c85f9063f050e8543240803b808a47032d32d48835224ba62a015f23b810516a1e543cb48320e94016cd5f420cdc0cde053b029ec14fe05420a6fa57c01b1c8d8f436421b250d948cea0675819d819dc0cef067f81a481a8c06bc03550359c1ad60691068701e910f440f472cc8166d5090859c0b397097a0ad0d6bbace1222bc12f43fa15a7703ce90f384b5c25b1c5d783aa22c7a7ccc10c0b37888af02c8c91da77a90f2d16cc4ddf42c715f6cc0a4175087ed669915ae389c105215aedb356079c2c9aa1d5116355fda0b22085f08b1022d910fd0672b3345801105201d51b34034eeb1bf040045dba15440aa4081728ae0782905201df90f380f3a6cb9a12f01634430d6b1730d0dbc7418702a5a079c1c303660c4148077e6cb9a12f069dcc30d6b173573ebbc565e469dc07546c9aa25e896b84b6303cf23cf90b62e90210bc08b6422d241465a1c23d811b503b6b26c88af073f96534ad768e7e03cd01e28b2c80ecb2cb395ba879d416440f420f37a1c3096f2cafa3b2c0f420f37b2710f37079d23b2c0f4259556020ae6f50da44f6642175951842f165450da44b3fae5b385a6bb3228bc0a2d3eda096804bc082bae62d1bae86d206d501cd80f34078a073f03cdc1d9607a103bf364e01e74d6291a7635b98657d5d920b22043196a30e7f03cd039f8b1be8484277a81001124cd8824b0e0ce540ea8963643c503cdc1d9607a12c8703ce92c003eb51c2d306088bd006d221a5a36d81b760dbf0375038fc1cd60c0602ed2e8910af8840a020e16201096422ba15ae590a079da2c7ec7c417280f3ccddf21a5a30182a5a86b446b5a33a80cec0cff0342846780860509e285201e6196941e661e76d8e96b6c21b480e6458f102184c10860314fc119548b66063501e61145e579da1614ddf21a5a54b50d688d6b4675019d80d7806c80a6fcaa3ac0096209151e161c19ca839fc0f140f3703bf36350ad9e3cea15ae058e03aa239fc0efcd3ee2c4e162fd0da406d1037301cc8b16c356d024832bb919548c0621e5b29d1a472eb9a1c7e0e6b237d8176994e8434b4603056b0b102520208008926436881b986ada0491424836284b150046044af010a8103c88de29bb09264655a36f90da00e3606638251c2e741001414c08362362b0cf044d410012274bace1e902511c705a3ae4045b8223c0da4081e437301241726446c9447d129d01baebc5d21a5a36a80bb48c06039b1480905201d981cff5aee6adb1b32ae5211821cfe0f37073f161e80ecd5ac2146e0a3a1052245951e7487a1076581e610f328b27285823ced16d4586a4a96a15c6c1bc10c0b06e049245db3614d0d788d7a46bda33a819d606760683819e40d0206a42491a2b1c0ad805e14262811b0121ececc105f0aab05db360e519d406b806c70d8440bc28ac7061d22b9d184c0d474352a196919d60cee063d81a600d80068202fe218b808d82fbb4507890f86a30d850573c12490d688d6b4675019d819fe0d0f0342811b0121e88ef04972221cbecc1e680f140e7e2bffa28a814fe0f3707a3039fc176cd81343060306c0ef00ebe4ab7a25e81af4d6ce4675813d01a4c3cd91eb54ef5284e83cf91e74876603aa35b39164e0f3b6722a1af119d406b41c3010f2d94e88b6629f7077e825e025e8753c3d181e6e07a1076593bd41e748e7f03b301d51164e0f3b6bd8228dc147420a443cca1e61af3a50b045b302da8af901064287588cdc086057d0466f0537d1b1c8d8f4675033ac0d7806aa06b381249176c8fff030f218440bc28ac72762a2b9d174c8afe6fe350bb1d09b43650d7c8a5b237b233b8148e5d6a0ae2152d456f818180d688d6b4675019d819fe0d3e06a7835fc1b2c068503640537ca1be852408102309882e0852e065f9438082d54274a9ec9636430a15e7c0efcd3ee253a0e9092a5a86b446b5a33a80cec06bc03640537c61f41212b1bd4298a96c467974a0868548bf3860824921e610efc879943d083b2c12de4f99658494b5096068cea042f05795ada80cfa467701a80af040a8642360291c25b0cdda0a5c0a5e9f5f0492481002a190cb48a471a97892ea5ab357a20b8d0671ab660442030a12b196c9e94df420937e882a113eea9ad410b81cfe0fff1a69894c1ae50878a079b15ca40ea8896f2b9903cdc163c574c482bae62d1bae86d206d5039180e6424a4607ca1cd8659456de1ab2954200f3c8f3e43cc216c411b75ba2ad9c96002b9603ced967eb2ee03690cb280e1807321252303e50b9453e4207b81e791e7c879942d8823d8656e8681433b019f02a54552283390b1a02c901760ad9c8f37079db2c24abda4b2583390594add3078a079b83cd87138562e6b7522c6815de34ee61942e275ae3485421bf414dfab7c81df965e8d6e5036721b450da8a4af43ccadfa02bca8d9e0369036a819ec8cf7467d21cc01cd60e470675033ac19dc0caa6a840341c1b2e06a0031301e6182e08a462af4419c825a014e814f4145c6b172341d0d0c8cea067701a480d2256ea458d0e275ad7ade3aad9e1dfa12f4cb5a163d5b4e11dea39a1c8d5b2e65e8d6c94368a15180a900a9703694f9882a50415d81f2a4a446eba5049aae4e62d98a428e881f2d508494956d119ff403b448ba33aaa87c152a5b7428edbe3d4f69192c0f46ad7740f95962a4a48655acbd1667886ce4368a92bd1b3c06d2064381cc01cd628281977045027dd535883c503cdcac6484f00278813c80a800539029f01e700f3409266b49845951e2c0f2f43d083cb9ad228f3b422502c9c7a40bd0343690eb381734077e4baca44ec150e05280230a1e61115450b0424d22d989bbebd0f1e7d057e2b47845951e2cfa8e15ae0b1f03d0845951cfc0f160797a3b2c1e5cd67d03bf345656ada86d15f4621b48a13a48bd6bcb04842b35358dc176ec0e64369038bc1c8c07322b359377c8796d0b0060301e610ca88caa43009584ab300cab88b2b58dc81cc86d20713838bc0e640cab478b15955acb643cb45b303cf999fd43ba180c53f0465522d9818d450b00f310b2f2b1b903990da40e2f039903c581e5e8f2e6b1d90f2da1600c060a96a1e610ca88caa431a014a018d40c660a8207e650f3c8799421750a485b31377da1e03cfa16cd50ce1e2c509d079f22d98a8410f2e0f34079c078b562e85cbcba9aa7b158a1163c15815bbe0754821734ec9f5183ce91cfc0ecb2afaa29f814fe05382affa15f80f42561143aa33ee808a0561502742269da6d10d0e1a4e8cea067b0a9acaf2c1d51ab5a85160517832ad1e5e879943cc2e29914cc06d20707039ac81cc8a9a4295032ed190f2cfa0ea8b8bc428b028bc9dd08c06079da1e650f308592969555c06aeda1e84abdc075444b78217aa9141d5112de4b0927c3b2cc896048bb6467b233ed19d40cef068f035f8134e15f42752a30f90bf20c262ea707545c4ea1e84ab9e8542029d051711a0e8cea035e12a8c08a14d6208a043436ae194da09f74417144d3833d919f68cea0677835fa55b429d814f615f04f7107a12ad8b56f112de1d52ab44b89d42bf156cc1e5e877e69652cbd16ef63cba0c2804429db1558d2ad12e2750afc55a4421703cbd0efcb2f45bbd83cb96fd014df958d0f2f6915077e849323a9d1d56d2ca5be3ae02465e88aef036721b450da8a4af46cf01b481b54073007358391c1954b55c2a83465183aa221789f328c062aa4a15f896144b09259282ed9176e95e5696a0dfa019ec8cf7433e233e919f68cea0675819d819dc0cef034d0365c0d0206a006bf03cbd1e5cd5566aac14fa80f32b5e543690391881f2a4a44313031bc0c88417042f4229bc0bd2063402f0a1e610bf20a4726ee050e9aab21b4a589c3cf9aa68079e6589a1b4881f2a4a44635018c818ce07984a82154283ccd54cd19ec867c4675019d81a0e0681079db54b80b2432ee048b2245d81cc96001ae581b481e7c8732207cb4f91252416c65b7c1169113e43224675100ed1e7685921977103992c0006d20399103e54948d3e4079f216c5dfe42ed97f988450022d233d919f6b8b90675033bc1a3c0d2706c7035f8134e09cf4a6f817e4187c85ea9d4b0681433b019f008b4889f864508f60236337685dbaffe0655c24bc2e1f456aaa0285421fd714df847b0296ca9f28cea068383638233c3cd183210cff02363343853fb9e7856b81638a8c407a1073f03b2ca96e842e2a7210f2da9d0cddf5e593427653a5377d0908548f253aa8e58603018102a5a86b446b5235ad19d40ceb033b01af01a36069406cd01a400d9014df02180217c0ea8877e653515325164e0f3e479db4e98a5923cbe81ccc1d10efe91b30445694764369019511954c6df236aa7f901c8c1f400879946bc658a167b2c8354806a48352bda13a17a42a56ad5b4180d29aaa9564a74879740e65abd3cb28603054b50f3c8f3e653a01ad119d40d462a48903992b5806d21ab681b981c8c07320248212459f0a1f400efe8195119549fe40b3d8cb15744c2c9ea34d43843aa42499a13a53ec25352a55472ea8c060240011f854ee049a5957a2a1c2c8289caa58b547e2a2a877ea6ef90f2d180c152d43cf21df90d688d6b4675019d819fe0d46034284678a13c50a403cc21e65a8ca0f3e6a3303ced0aa80ac615cd0b279695509d03230e0ba07354fb8a88407a1073f01df908600ecb2a2915111a13a40e643691514c0ea8896f96a3463fa7e30c060a96a1ad11ad68cea033b033fc0d0a119e2a0b21b4881ccce434593d420a1e5a2d9879f410b8a852543e073f543c82d113b0a9f6d50c90efcd42d03d0812499c8684640232942a43a94e749cff50f2da85a0f0e076314288753c2d981d748fe60773d0e18457839f8a8208b2703d0950808796877e45b354198a96a1df91e7686b4467503518a8304ec21e7d0b6605631f1d839914fc119548b660635142783cc41249176cc0e6436901cc8a7ec43cb4603018100c0c53f04655219510f42077e4765817850c640c67063505410a15807985cff2d401126f42c20f42077e45b314fc00b944c101e770c061aab0f3e824250ad9c1840e682d113b0a5f5c191814cc24a443690383848a91946176eb565432201cd10bd08d9e05f581c780af085a90bb553ac421703c580f3407a4433801e281e8c07a129e653cd8407943d0747c13ca9dac3cde9d3c2b5ca790879c29d7916583ce14ebc1cfc0ecb29db01d51a7720f3729dc225bc1e768592279fb3d41dfe433da9cdc14640efcb8091e77075442c803cdc862e9d6e46b5b4900af4416506fd692d781cd0f1603c514e681e6e07a4687a0f3a861f21850184c09a7032d241e10a600b9f0210819a50c7c267e9510116a15ae530a29a914e2915360e8e076d83e3c1f760fbf03d8b2bb10fc4d32c4278016429b5d4e1c0efcb7f90ea904924457813c80f48d377451f814841f1c07d107d381e016b2c9d6e46b5233ac0d2905e20f420401079b83d181d960f2f43bf2d659180c384e079dae6f4718638bf0a2e4171868f2347d0d2086914675033ac0cec0cee035e01a501ad606c9061f33ed1213c14e828b886844343233ac19dc0694034890c483d2219c00a320e7e299414cb00f340f3725ab23018709c0f4629a201e869a1c13c0797c75b90d688d6a46b5a33a819d60676035e036680d900f2f43aa23ced69dc24a6436901b440e1c0e461cb683cf916364eda6a65040045dba15440aa54bd609e4096f2990a2a6c1f760fbf2979caeca98683cdc176ccb5646030e138a61e8c1b077703dad1fae85900ab7a35f919de4b05296a033ee588c3d18a5e63cee1f1c07d107d3d30884e501e6a9814146412de4b566082a75b9229e34fa08008bb76977a2a6c0aa2055207dd83efc95d887e2433814bc1a5e6075a5a9894c782790164012df2c36a5941e0a0f4252cc07a3039f80efcd2d8079b81e910ce0051925bf2301869dc075460732fa3096f63e95436902d9c0e1c396d1e7d4f721e7704f204b782c781e6f4b4e9608341ea59ccb0a258481e913add3e1e1e7685929ee5048407a352c983d0948041e8e0f1603ce148f86b2c8c0603c514afd8323469a1e6e51a65c2703b2c22ca0754473f14a09126c049243d223ced0ce01d6e435a235a91ad686b64675033ac0cec0cee067b034bc1b0c0d1b069b01a140d900d2e0a2e024b92bcacb00079722958172e079e694803cf96bca86d20373106680922cacc046f87988655aa55452cc0a9a452d0299814d60799576a032ed6742065e032d218ea56441e911d960f3b4338075b90d688d6a46b5a1ad919d40ceb033b033b819ec0d2f069f036181b2c0d1b069b01a140d900d2e0a2e0579596000f2e6928010018ca2879e436901b440dcc419a0248a124108ec5251079f32b300f3089ea023884078103c8799441f818f28555305c200549242cda0798443f8104808225244508b09264473014a00922ab9b2b390a470543227dd8dfe6b0e0cec068528b9522a03c5148bc1e6e5237a46906e845ab25a8858d107b4737ec9861e749165073f03b2c94fc1d5254eea9fa458d039f81d9739126768520d150a82499a416b336690b812450920d215447d012690dd48dd74369036a81c8c40f9439b355c86e533e224b2c100108e4081e43672ddec1b3c0dca16dd849094810cb2a535519450da406d10373039188c0e849142482cb2896da935e115e078a07a383cdca3d88b1a20732fa302988222b4a3b27f900da406e60387147b41e2c43810fa00c9e454d41639fe443c58a38c51e528f38dfe68d341f89a1e92bb208008bb74655b471d0aa40aa6040d01f65164e05cc1c01277f4298846cc1115a51d9218410d02872232ed0da408c6423121b901c5e044a04550d7343db09485120f3d031e77057e03ce0dfe4a34cd1bc553bb45d908e00c0624b28491a8d7a16646c604f9219c6ad8a87d44494d288fa12450920ad6f6543d118a328a1b480da206e606f30397c0e64049168d2849088bb3596a8d02168894d4cec206033cb2a8c722a1ca338ae8e4c8d51991744a14a2326432ad115408fa137c2b3d51b3c06f8039a083181976866490870400574e9461514d408aa047d0f334103c8836117f09264655a12695d1286e846eba36781b540705039b02a6914d60cbb6421a18c5a5042499125e2a774603045d953f4ca6a0b8794569a2d486d214b190308655b45690da406e403730396c09228490553302378120ea8531460a32d8b3fc3ebd6a62fe7e96253e620f380f2e5bfc83ce9a1e807a4689101e790aa851494294029588ca286d206e301b998b8d4490672446514fbca1e650da406d1037301bc01bcc0e270717839181cb607322697812411e7cca74023b02b187a448c060302054b50ca886b446b5231bc19d40ceb06a30346c1a6c0ae642872c5404cf42499125ea3869f24510005cb824995736049a4374236780e0a2dbc15355115458d03cde884503992e1e222b4f920f0b40da404624372022a8120ecfc802ed22e9e877c3c58a20850f31bfc8f3a856b943d0a200079ca15b0cab427883cb90f3807a4452b0295c9f240cbb5e748f39d0da5199215af42726a62728209249a5598bf35cd0655a2e58172e4ba9197706b446b5a33a80cec06bc03640537dd09c32ad3bfa14c421a304f294eb0887160f04924317105c1148e092e4477d0b49d09acd046fec06bc46bd21af919d40ceb067701a240d4406a6036601a200d300d6e0350142cc09248a86429702978125cce0f432d22358171c05060250a10504fbc36390d908cea033b01af01ad6152d187f046c121f0a6f02920d34832d4f4892a5a843070cb0b7e94cf0516051787b88af924318242090b92ab53efa98be88d76a010516046d39fea3b9a54b50ae329ce7d2ee7ba145ed7e60b453b0a192c0670060701e281e8c07a1284903ffc0f408f3fa10b051902db14220a11884f202c8cb5483a901ce81d5e5087766f08af96ab04f225aa9165879d341ed12f404bc039e03b180f000ea74279016463b9c3cd89fe689df0278013c409e407a207a381e709fea0766073f03c581cfe0cab61e5a16d00efcc77143cf21d511e5e8f2e67e0924507a064ff65acb21510151c500a280b0fb34a0a68d9e037402499172c0b970b7ba47b820022499176e8cab46d581b781b940deb072782e58172e0cbb681512235093486d20374a38bc1c8c06d0037c839bca0648454022e020794ffc847204eb0336d191c05e842b046658200232ad117e888e040f223fc123c8b3ea03504004655a22a808fc500b445fa24791bb686ee444702cf80da40da7040f238bc1bec0b5a42d6219a810b6277a1b3e86d1436801b481bb4500d1bf6b2235115441d219568ba791e34ff908010400449321cd11cd48e6b439b236780da006d206d501b781bb406d106eb82e5c0bac049a44550259d9d9c22fe9fde5e8a16bc4fc222cb077e473f81d9a7f441185195686de4370236781b4e073403903ece87a3839f80f34079c02c713f7516bc4fdf478b4ba2878b1299e7e7d3f080f4443cb45bf08e21472a885f0ea90d6a46b5a33ac0cec0d9a03640476c32d53f288796ceca42da13f043ae43f7d0b691e860e3c8e3f46cf01b480dd006e68ecf08af797f1009632b2d5e8735c124908c804652077075282210185276841ba90da407985c53079985db2405d187c85f902f505e182492341c1b1c085e04972196911ac4fa3061f235f919de0cfb86450bb642f503098988288f60487a450a191423d814b6117d0913085e865106ea0707039ac952cf31e185485ec2ab107344735a1cd91b3c06d206d5037280da20dd71ab6b57d921f32ca82c8025be585c124109228471046f91ba03edf1b16233c8b670683a33a81b0c06524328a18e418ec5e7216ce085e1cff211a8abfc3cda7b8419c27a253da10cdc054c033a0439d9e888f3f060338d3a7b32152a7b053d591e7e38d3464b019c0180d3d127316cf534369032580ce04f44436881c381c8c0c06702710e7079f905f83d24e62d0da4385a0f490b6b0eb721ad119d40cff042f15808367290bc09208491636722a5e37443cfc1e6e078a03cd01e709e6c8a2a029f029f814ee0519078b03cd81d972e821e8c0f369e650b67042f4069a7932277c09e40766277a8e0b471a886d2038703c5822cacf009e250f16278801d9a78d42ed91a0e86854675019d81b0c0d6b0329218a6021c39f896fc897a03d081d511d964ef16779bbfc9d8b84025f04410b81cfc07a1024933bfd118e0464023293c000ea48b1e19a08cdd81d8c84bc1c16b2f484bd399282e513bd00ecc4ef521e5ae0b49dd237eb0753a2dac3ae425e83aa42c7a1944217816d6e81a1cfe0b1e03ce10ca1085c077e425e03c5a5bf4cbd25bf42c7a275c2c69cc2c17003bf4f4883a9436191b0e8cea0675834781a4c04d473dd32ff276d065a8210899f831c814c254bc29e828b88d074343233a819dc069203489cc88228118c461f422380902207a11de0887125d0c0e21e5a16d80b6847660eb90ac714a6ad8f8573c32581d964d404369036fc0dd40ddb037a037b81c1c0e37073581ce09baa87304398a399d1b3c06d006d501b381bee0e260717037ec1b9e4e3b460301d9a750c2ed90bc28c0f5bf486b4873f03cd81e8c079a272222c9c75cc0f3a430201e841e6e0f3b43bf254b50d688d6a46b5a1ad919d40ceb033b033b819fe0d4606ad01af01a360d3603550359c0d840d9a034281b200d58119e0a6f82cb808604e5e44ef813c009e20539029f03cbd1e5cb5e06703a22e89cbe07985afca2b6c69928cce0535831fc6fea488d5e8fa2c5d0904047625a9014383ccc31aa081c12499c8a0c3e4613018500cb48f2e466705dd170b20a5a05979377c0f3c85541bf782b99125c8562134bad76d0c808476046d0145824552a8cb1b445941e748bb64303018100ea887a1079b91df02f0c39f81e6c4e0126f6a277c09e004f102a0015040a7c116545938eb980f420f3a47a301e681e76b76e4797a3cb90efccddf6703a10b8117404926446adfb5172c094e1352b1ebd0a50047603cc3383c6bcc8d8e4365233a819de0cff06874e08824921af11af68cea033b0341c0d024dd6125d38482446a2e58172e08aa1a653a88820022499119c08cf023401db00edc0778077b83b7d9a82091f075323b1d797e8b6a0773217586fda8c8616b50f46079b90f2d9bca8f3a64bcaeb9808601dfa0f424de224bcc7699d7303ce99bba079e45b5077ea6edb7ed8477905a8655a32d8174e0b97040fba88846b090f873f01d980f340f3a479b136189a8e07a1079b83d180f3cc3cb45b501df99b8089df0278013c41e5e8f2e66be34c985dbb25e5164e0f3b519b935d5085c29022535336a90be2356026a5a2fe89b560cab465da1739174e0cdb42a2aa7786638cab820022499176e8cab543a0329d9aac8c86083d82f9819768b9b032f012690ba8047e024822e1c0ccc0dca46cf038581c4c0e2e0597816b194fa056a44d58215c6ffe09675f49215140c2804e21e5d37ed45dba3218174e06544653b22350be2053608824d4b85dba32186b1486544653a2fe80be3352e09084a6703cf2155015ce8ac726a90537c6c82ba1342f4818440d788d7a4675033ac0d500d6e26ab218989aa835be45efa1739161e04c4049b05c3c95781636080a0f2f86552a1d26a5c189818cd2fde176c8d8e4364233a80cec06bc06b5aa2e85dba30d80bd09ad7182d0cab46030195119548c8606638cbb82794773836881b980de00de60713838bc1c8c0e5b0399131fd13be04f00278815000a7c0f3703b3010011cfc1165479d23d181e6c0f2e4593934440efcb56d0248a124194d4b214047f8935d180c0b2f040f32b600dd0aa771d97022381b3c4ae425f8a1b780e0b2fd622ca87a1079b03cbd1e5c8b27079da10c0991643cb45b501e796aacc63a231c932e4999a0b96267ea321a470c1001124c8bb74655a32ed0e688e6a439b236780da00daa036f037ac0e220e4f06ed01be41cac0dd72334133740bd0907b26682a540111c045c024d220790ba80a6a0b750967849322edd186c05e202ff02ff8185c4cd054a801170093489de44afb5ec84932139173ba22fe124c8bb74655a2f98213489965a848223899740cbb439a21cd91b3c0daa036f0375c117e88aa1aa4049a82cf3b2e820022edd1174045e26592106417cc265a176ecc9f42f10a1d117fc0bfa1a849329976668a6b039ca5ad84ef432ad186c0cbb439a3325d1b3c0e4f185d0bb74655a17a14888907b0643132342d9687344735236780da00deb037c8395809c8c668054389de8200210a04d342edd180c152d5aab019511954879e432202da80bd0b865031a079885dbb30b9180c3556032a232a90c880c860323017a10c620634079b83d180f420400449333179119c08cf073b81db01dbe8ee6476b21da57850152d451583b1d16d408db021839fe859783ce92a5a86b446b5a33a80cec0cf6034281e6898a28e7e02184c4f873f1311c1e6c077e653532eec6ada075465f791e8879dc1210233c079e595f01e6116d4e19609248bb647ff8341c0d4c06a906b301ad094d805e142fc016290b12889f05d3224b980d88a5e052395f0873f13099085c0f3a43b3010c00800cc180efd0766079b81e841e8c0f3a43cd124751e6c4c1c660abfa58200324750efcb56d0248223fc103e207a16d44979459383ced0f3ca33705db3300d29be8d8e4364233a80cec06bc06b582aac15ce8ac7545d3a1346bd233ac1adc0aab0573ad9050bd20611084d2189818d40bdf42628798852b8598d1534a7f8117f0cab54aa8cbb8493232ad1976bbf60e6d46fb648092f85090006d2037e01c001c4e0e2f03993d1a8655b1bed2f4806d206e301b980df806fe0713838bc1c8c0e5b0399027b8165e3b2e25dd92f152e1e4bcc542c871e84932176917360947048fb242416aca752124c8cab65d4812696aca8cbb4374236780e3c0666976b040042ea011f8785085ac420c3d10820022edd195685da466384269194e8be605ab014047850841811d70926439a21cd91b3c0daa038f0375ca0dc164494cea4f615ae0e7e079b81df9080084bc25c8210b8086c08670435839fc0ea88766040f32df613043d181cfe076620e881e84970488af03cd059b57294b9ba436902a5c808307860ea8bd824b36a2a5dcdd517561e5ccbd1086d2dca0e448e464723a36780da40daa036f01ba80da85b9e25af010612f417a46fd7096f2b011057437421ba91bae8d9e0369036a80e600e46039b3565a5b046fb8bd211bed6fd606d20387039186594e5b6662886d2036881c381c8c37eb6649463487970c0e8df90670060743aa842395f287a34b4985dba2e9c190c0cdb430c041206535031259fd2ccd29be86c8433b035ac2a5b0ca20924892e42550209d9bb4e62dc6a52cd596168c06032a21cc10e648d9e036901ba2598d04e508624b0189d7085e964b085e259292c8d833895e5467b233ed19d40cef068f035f8134f2ada0c283fcf187d0f3603d103cfc1e5c90571bf40579519ec8cfb4675033bc1a3c0d7e04d392ad81e5eb5c2187d0a6b66db0492422810660211890f696141d6e042f403ca58206b4853b029ec14fe15f096050d274675033d810bc579694e654b60c280442257a12af519d406b406c7075b82a264ac3655112ace544c29dc957a8cea035a075b883c500f20ce846cc194f040045dba15440aa407dc03ef01f6586883ebe1bce86f446f5236780da40da706e501c140e3406d106eb0d7e22f7c10011bd686f646f7a36780da00da7036701ba01b960706038e359482d84a988497218e8674231500af9050e830a01108954c08b6420912a641a3c04d42553c279835e0c3e82492341c1a3c0d2704972269e0cc4114036728c26187d049245378297c0a60092e432d21100184e4aa6022ca1398137693e8187d0cfb4677835f861f4185061f412490a4c052504972227808b284d804db06ce5263030fa18ad2a4e173e19a6124c84b904bb049a8ecdb85f8683ae368342c2ed917ae0bd609fd040042be22bdd107690e284402a1a113ee1ba124cb392447d823f814ae049a64fa01ba90da49be21e8d29d6124c849a5338a175014d4169e0322015a82d651df63b9c58403cf41ad11ad68cea033b033d80d0a145c8ee90bb6460d0afa94aa8a40869b4d5960b320e7e079b01e88923243d324bfb28f1180c0c0e02b882b7841484a4064b283d180f140ecb03d091be0092084915c3023cf908ec04700239035a90d6cc6c54675833b81b3c0d5e035601cc00b2c065446378b4e87fd03cac9236085f0ec54a3703d083d180f14491b92f30c96051d8ce356c6007a103c510f2d0adc0f4624bca22bc164e0ecb05db23ffc0f340f3b64aa03cf993da8a7f029c029dc187e86bc46bd233a819d606b406c701aa00d640d9724ff8ccc5486e0bee03cc217851456061103ccb2804103e3e92420801048206085c849f501b48126c16361e7f8f2e831602e1c66342edd186c0c6f143a819690cbc49f403cca28ac0f3088e693110c8703228541170bc2838423901582329d26e809208491423b011a408e004722362a3678939c8a7b02a10537d1b1c8d8f436421b2919d40ceb033b033bc1a1e0d5e06ab834380b2c27334637816a10ba017da20b50c3f435e235e919d40ceb06ab01ab81b1c06a802cb126fc0cb48b9f02d4231bd399c30984e668c6f1475a2e39f49432ad1b948dcb46e7a36780da00daa039a038ac1cce495b4acea58d92aee1080030a018790d788d7a435f233a819d60cee069381aa41b1c06cc03540365c1a2e06a00a6f90ce4931e1f1b432f0149819768a86452d911750f32862629030cab4667014c0173e0cbb4334a18c9b0b431a80922b36b46e7325950be40da705fd8393860b41e2892448c96051d8ce3592e325de0f42079a923b07a103cd03d181d96075463d59814859392579180c496502482124508e004722362a36780e6005a019550dca46e7a36781b540722039a0399dab1d0f2d925c0f4692b52a77929b079a24aa03cf91e768ac6119bc92387ff8168816de8d5f46750363829bea77a124c8dca46e5a373d1b3c06d006d501ba01c4c0722039a039b80db40e67024d216602da62b9b649b211c88d8a3a730b94c64085dba32ad8f6c2b1802f4232ed0c8405d62a110bb647ff818301fae861e46bda19d80d4806b005b7a2b1815562b9e0f42491b08b401e681e8c0ecb23b9875488b403d1a3b35237d9202491408b40172a4874d5b591ea8d9f4368a5e91174f23a60f420f3b47a301e681d97240a080086e6048fa213c090047f2420c9008a3330754833a028ec0b940cab6478123d491f016cb461b486f8493232ad0ba91fd21956b56d4368a1b49bf651d2c65dc3218174e48e45ab6a367d0da297a4436801b4811740dda083a488da42e038bc0e643b2e42cf0ca783c512351152c0a3b02e51228c9186116821e5b1d988ed71fb6919087d107d3923381f56c76b8fd509264655a30d80ce805ca23f1489783d0922859186867402e548c183ff31db63f54249919568c36244bad5b50868043203672367d0da28da6436a236780da006d206d3836a81b940e2a0398037681cde06ea07358cc510e280e47045d022f80b311f1a1ff4c76c8fd5489d433a019c819cf1e82124c8cab461b017288fc447ed6421121f08fec8cb62446a1b4891168470024d32140374424990dd45142080086e403730389c0e2c0732048fa1660109e481c63db11fc92a080534020d481982002249919568c36242fa1230109e095f23f92106890dc0b96065db214039a430d890a00bb7471301c880e680e6e02cc120690da4071603990cdbd8f6c355c2a13485b1e1421b990da5206a08008c360239023988fe484280427121310a6c09674376236780e22071e059585da9bf6a1b480df80700072f81cc809ec419f02d00a1d105b41001124cc82e44b3012c0903486d2037301bf00e000e5f03990247d08e408e623f9213d80850051102d0210285dba32ad90248cda066b120690da406e4037301cc8488886544653a2ff818d41770240e0168048fc1001109e241e186cd72a176e86e403990cdbd488889075ab406548200232ad8ffc48011e142213c8fe4c7f04319032ed1cd487364368036a81b8e0dd723d18907837321b480baccc52124c8470023902398093486e846cf01b85a744249919568b971a72049a82002e77c437410010834385866df47e907eb31e147edc303a1e5d1f91181c376363b791eae3b943be88f561d8a6ada8434021901b391b3e86d146d321b511b3c06d003690369c1b540dca071501cc01bb40e6f0375039ac662887140723822e8117c059823e3045a23b342499176e8cab63d9a12308f6c05e8543a31e8c172c355c142fa32ed0bac065444af910485dba319c53ba1686124cbc28423801269172c05d61352a2a1c4b3d19992a5a86b446b5a33a80cec0cf60342c7a2a3a48926842fc0b69e5f8ebfa3ca90f4d0a3c0ed703e901f500f9c87d64607016c88ee71e4e085c0f368f253cbf0eb10cab465da39ad0da406d11ab6845d88796c76b23b931dbc8eda476c86510c0e02d943cb8655b0f4d19768e6b436901b460cec54b50d688d6b4675019d819ec06850a2e0217c542ce1ba10bf0ca22cfc1d8a1e7c85b20f490ee742d90efa991087fe990f8ffa87d5a16c87cdc1f2886503ada48e0249a124c8cab44578f4898e9087a203d221df91e2c05b202da0d5b51e7c879e46cfa1b452f4886d00369022e81bb406ea073591d2c19768ba7083a14508655a32d9bf6c23eca2843c580f440ecb03d221df90f34067002d9016d00b1c3586079f21e798e5e37f7523b8c8511b9486e646cf01b48662888bb05cb02e5d23dc28a80a92051c051b01e610f32c726079da2c9e31fc1249176cba135bfb05da00d788d7a46bda1af919d40ceb033b033b80cfc0d1a068f0349c1a5406b4035c036380d980d6e06cb81a808dfe46c1633c82a198d1084a902540c8b0162e85e14d66015b00c22062a17bf053a052f0e72032d416d9e6f41ba81c7e0e6b73c5247764290b6b81670b1b1d280d5150cacd45208008926442d02079083808c643702369c0e403d240bb50926436721b451b3c06d2036f01ba808c4c3b2118d092646e521b991b3c06d206df81189118cbc2d04af1471849325b853fc806e0424d2369c09606aea0d9c9081721509264733a9a59082c1001124c842a047d3c568200224990d9c06e8664d0492428e028d81e74879843cca16d00b64079e479f31abd184c05240810218a0198c8b8e234b092e820022ed90cb4b8284667018e80c54066942f0a2e7817dc37ed43690207c0da206e607178397c103c8648047f82d69167c247a184d106e28bc7732092484a902540253c162eb22c02b60d9050ac8334e5423a184413d48c978b9d04924497212708cfe8656061303319192e34a5344d0bb6432d2e0a10c743499431534a68249319c8125c8a4e0523819690c74d266092489270229013a109d289a744cb813300a4c13294ea90bb7461b4377842fc3178264083e820021b440dcc360e4248212450dd28dd7423901b401b54081e437c81cda329419d087a843d3539b336b09232dbc2dd509264375038381c6e2bd2093506d1037201b980920aeb14b6b8560c1b3c0907436c81b7808a8089a117f0cab4efe8eb4c0bb485cc29510a667a030bb74635014a021348be6698f0ad722ea83d1a315c1af11afc8cea06778341c19f6a55a0f42079a07ff91821115e04f2087381e9183040ecb1cde83ced2ed043164a2e021784148077e62470e84d53bc4172035e216e50b708f2f4675016640b440d1e2303a13500da4428b1af28f2e8873c5e8820022edd0da206e6038501c300e1c0e46207ca9291092284905965117d4103c885a057b22fac2b0c1001176e840a041d82bd90c022b5a0dc20dca1c1081245498823ae1dce85b10ee534ee03d22e1e80efcc5dd436901ba81c7e0e6b1ce6ae78a2eb41b440e1c0e4619650cc9072da079e42d88f3e864b116ed13be04f00278813c852971736098a2f7e124c8cab48b2a3cbd1e5c9ef11aba0f3102012173c42ed21b792f4a0d9e03cf21ba00b601a271e7d44e922dba2c6c163d13ba89ee857e03cd012491e8c0ecb03d085d882ed04592628301df916d6119e22758e84d0ea8959d435e235e92c6c8cea0675908800c284167068d034781a4e0d8e034401ac81b2e455e622b8114888ba56e6176c8fff228d22d9c16d6119e079f21e792f4845514804a1cd10e6c8d9e06d501b781bae44eb1d09adfd886d68754435e235e90d7c84624675033ac19dc089b068d034781a4e0d66035a036380d1006a803590365c0d40446d22af0269c889c9b3960cc0273d23ce065605d3111b82f0c1249176c8614222b8327d88ba3a5a0274a24b96a8a8bf602e91055db0f432ad739a86d2038601c3889d63a1343aa21af11af486be4efe85310881c0cea0675833b81e5e8d1a068f0349c1a5406b406c701a200d3006a803590365c0d40446d03ccb14883002079845cb032ed199c05340f8da2a69184c0522029402a191e5cc45788bb444504d391139192e062813aa27c6d148e459e0efcc5091abda28d80a38079943cc314450b33106a0f3cb372431d031dc5e0a85c402920c8add09d0f5087a639870f3d0926454b8152483a23e4803cf2e61d52aa440c5cbaa386911fe047e06cf05c1882a41e681e8c0ecb03d0913bc0efcc4ee4bb43907a27603ced883a1d5212de1545042f4325858d016500b24443b224221e681e7687a107a303b2c092497622247056752c38272114ef0e84d6fec1080075521af11af486be4abb9088019d40ceb067701a241a340d27035c036380d100d26035401ac81b2e0d17225822dac6a044457064fb1174150c8526029287c6d125c8638066781148265284ae421204e9824930ce489504491452d82a1909d085254b790fff224e0327d88ba0a864293026b87c949f1b4a32215600c722dba1ffe0c97222802a190a6009cb032d268990bf88c4f05658b6ea2272325c88a0e7ba7426c343035e235e919d40ceb0683834781a4c145c85130f46079db11fd0cb20eee88fb0ecb03cd447c83d085d8888f08754442f43179a772e84d0d788cea0683851708882877e451b0147221f42fdc58bc1249176c8a5b20b382a19134e04e844e7211480998092e42f0a1280127c061102ad0b078249229bc14be053004972dfa832d41249192e3e90222802a1914be4169125d06600292a75482492327d88908a6f052f814c20b642ed928b03a58139d0614052304bd825c86cd68650885e1abd877e83cc21e657217106a152c0a970804a1cd11cd6873646cf01b481b540dca03688375c0f42079a07a303ced2ec40ecb1d09ad3b98650885e03bf2e6e87044360e14aa8e61c5ee2c41a0f793b2802e5440a82e2116b87ff8a77874268b6e435e218f019d40c9f46c7018a00cb48a5e50eb09e71aba3f7f82002e61049341001176eb8d45c69ae0b465dc06d206d7037180e1c0e2707178f821165e0a8f02a48279c7c8a32bc61f5017a12ccc8bfb02ff02ae816b6881e4215017301734058408680460820022edd195685f102f902f980af28acf040f2223c107c85cc05cd0434011d484605a63a53750ba83e5a42ed2323ca18c2a59a65c2a58201287344735a1cd91b3c06d206d53765a1a5a19b8152c0a970804a19d00e688e6b439b236780da40daa036f037281c34072503688375c87588b1a058f10ecd0eb4bd22834f0f16876304a2402143ae43aa2f489ce541d51762ee6ee1e8c0ecb8751096f21d38c3f83d0c3a5828c8217a08ed0e6909e004f203ce10e781e74bcde22cb0ad7078b10dad6fd6459686c6079a21ca21d697a443531834f0f1621c6b0e416fd61d52871cbcde0ea939ca1d6d438042420a5547042360e21c2af48887030d5a0ec4875643ae21461cc3c1651cd4c1df90f48851921bc210c06680235752142211a1bb0f3a85fd0619a1b425d886c2040b30329218811af48ceb035401ac87d2834ee03aa25b9c797d0d950b2405941d6f07545d8b8f3b83cd10ca1085c079c042f03c580efca95513230d8380f48879e576a398783c803c190fd2a95513230e0846c1c07c047bb23f1d1456e61e7f4a4197424203d185ef4079c078b434282c938ca9c5d4172a13521e8422ca4278076590c5619dc367836cc1e6886501d520a740a7a024922ed91ffe044409f521310105c05e14583a1270097084a9025402c5d17ee13a6864215451add81169113e174c0683c06c82a10537d1b1c86ca4675033bc19ec0d0e022d2227e0364d7146b7700f2085c079a2187b09d9414886702ec50754618641399c4e87a482bf0facc0924ba135ac301af11af48d7b435f235f919d40ceb033b033b819de0d070344834780d6806c106c7034980d3006a803600365c0d400cfb0a2e105c809a842891acb2a9dc192c0f3a4797b0a2c1e5cb77b2168a14e014ee42bf42492249c0882041104130c9796f0e0b8e133f81969199c3495543a829987d4e3cfa09248bb66156a17704cfe42c1453781040104c0459444f824b909400a4e1236216213a5c1249857a092e444faa6b824922499124e044102088104864bc85c505c701e790c5c04fe20b801e61643a42844d050bb642f0a17a40c22429a054330a91088208266f0f049259be024b90cb4852e032f0daf80f32879e4a82333682492148814de339203ccb0a34125c889f1a620ce84095cb39f42e80c7f824921281f4941249850cab8a0924c19c5bc72a5810a4a53f2124c8dca46e5a1b991b3c06d0036901ba01c6c0e0e1e7a849a830a09ba83aa2217e138415240a3820a443cd01e610ce0a76a1d96079a21292150829be95501b1d11652117210b8847c0754612ea29f814fe425f20ceb00f211fc1e682a8b09261d96079a2124109611477095e84a841b420ceae0b6084cdf181e749545212785172124c341d0d0a8cea033b035181ad70586466e55360a8414df46c7233a819ec0d46205d85794833ab82d1e770bb64306019641ddc0ebe60e5818790fcc86bc46bf2e02419d40cef07eba341c19f702da84448a2a02a4828ec0a3807a12113219c105243b2c0f48879843cd29e0a0e881e6a10ec1a8119dc06be187f41d703d083b2c83ec0eb65abe0f9206af6876243ae22a3c0ce041d8075bb02cd14ee051803ab256752c3841ae5d09a3aa94e42104f435e235e9173c0cea067582e1c1a340d270354035b81b2e3d5743148313dcd8d079c83d6b7dc0bb11078c1e74be4803d22e4483cf4cabd150e5d661e768f3a5cb48d5f1abdc29f814fe0a7720f0acc3079d41049361cd659151e0f3a60ec03ced82e4419c557127975d09c15f9cadd072c8376c1b903aa2d7207d61066a124c86ce4adaa4d291b3c04b052a30bb6430603bb81d7c861e435e235ed1afc8cea033b033bc10be0d070352033ec479c2bae1d9641b559c681d5110be23890f3d41b243d2219c10df41d892d1a06701e6abacb828e0f9200922b9af09210a4e22cd053102e884ae820022edd186c055102a902f180bc83a071f5f08fb05338511997a0f3a879722798797c1e9178f859b614be13a282f68a2a07a3045945ef506364921063a709c53ee20403ff6431f065a85db306150c180ebe47872187982ec096f823b079a0765906003aa4e1390b2505f60efc896f82f9384e597732ca842f4117a07da2c6882e9058a1ebe845009d10ebe442f0f0e83aa221783bf4455808a09ee209248a86429702978125c865a45c72e458222811a8250c296c150c852502930d451aa2c45960b04eb585db4124982b284640232824ac1ddc077a668f415607a341448212099f85db218300cb20ebe47872187912de06bc46bf233a819de0d07067d904752bca0a7f209ca8f3898fd04e114fc0a7f209e83a9d0f002337825b079a03aa3031c8078386f1e754132075783a9d466e34ee5ad33cc6a08f81e00466e412d42a135bba09303c190b240f075bf40579529be5516176c954c1ad302ba9116c8ac708a80cf684b781e6a08bc35ed1afc8676067781a0419f700e60924c03b46750341c1b1c14df061fa35f926c20cef0497233eca8541f296eda3e5e0f488f3b43cd019c205d41249147e5866124c8528054d229a814cc049a44f70239c28143c580f3503be1c8c0732662b040045dba19140c8c05e845f5815e108522b5a1d9703ae0b22d8da0a3211a8091340be429f029f814fe40de0efd0e0e071f81769124c8cab5bf02437919b45c520a3205160517902d01e8c079c03aa21e910f420926606381e611e7487995c5321b4871a840411fd48fed41e5e90de4253401282c88551420a2554a0da407320655219510c680c662a090f4603d0902d43bf41644aa6c16406c2017680a8985170af2d02c910bc1d520ce0e61622ca040045db30108103e406e03ad01d890ce0143d1d03046a01d56875c598a21b480da20700040f30235233c8d074342a343919d40676067781af01afe0d8606b581b280ca49813032d274b4230618c2176cb9d1048ba24590eac846a023b101f51a0e8cea035e035fc1b0c06524c098460c97cc1249124cb5cb049723ae9129c08ef07572299809a00514464785674296635170935096f203487a48249224b9163c4146092486700a1e846a073a20917448b220ac104e046a2022233a81a0e0d1e04972135009540458467ba19f119f48cfb4675819d819dc0cef0693034e80d8006c40350035f80ca49ac04c098293d345a4be6163d00ee2336178680801d5271a853ee12de3fef03ce0ff3201bc5514af2c33d819fe08b6441389178797a2c78805494df46c72feb819d40798467b10049116c8528043f0f2ea0103008c1e76b5f94340a19d80cf8579677f888db19a0891783cc300490a5005290797243790da40e46039910054436c3cea4948b2ca1fee8caa820022edd7ff20f3b5bb703ce92bc81600054d229ac6fc086d20385039180e6434ec52522cb28195486340635017a10c020578420d056185cd1759831a03199aac41249150c9020052381969125c85d169ff3fc95fe60fed565dc38d4436901b600e64079c0797ae03113cc32ca125223cb919548b1e7fbb0c274d170bb75fe78ff400f30b8a6031a031a80bd0879e45f70191073ce35872b373fae20bd0d7e4677833eca9542c7808a0115608b53fad7f87040045dba15440aa405791f5f3fb55c6a21b480e1c079c197803cbd1e7489e602c8855491e5c84400a9d08b68797ae6f41e7689e60797218500884dd9e70c8363a22c4079c1a9a0e350737a0f3b484004559bc8c22bc7a440f16076583d180f38fe22124c843602bca531d1c348e1b4387238790a9204f406cf01b400da40da7037401cd00db40dbf071f837380bb4849144a394e79f60a28a80a920a8e079d216507d9807a103cd3f738200232ad3de23a0b02ed22079172c055e0a25232ed2ccc0ba715ad3f4f1ce1092990da406d103870f8204148bf6803bf228d83ccc1df90a380f3b43cc2fc8531da04f00278814e40a780f2f479727bc42e7885da4bd282e1c173c079e58d6231580c7406694329244f83664fcb9085c37eb4368a5e90705a06d2079f23ced739aba1205c38e84d0a8005390ac70fcec0f48b9d10b0a9801851d0e9010f308cff43402236c19d40ceb06c701b301ab635f302ac8b3a925321b480da2070a0387039180e643e081f8783ced7e2e07a45f8d2e84d16361762035e284610ca48cea79af18015cdd89dd8f7dc28dc6594332403ccae5b40f3c8f3e5d283a518278013c40a803eec03d223cbd146e0a3a1d04acb2866481ef103cca1e610ac4057c5cb681e790bb48aa7079f2e90111b60b8705cf023d819fe86804675033ac0d5c0d5b05a7a2ce918decb7208009abd42610fb74103c84121ce8860052c2a0bb74797a3cf97416396d4567a99a85dba32ad186c0f2f479725cf1111c0dbe436801bd80e5004e44665059ad0be830ba0bb48b96295107a103cd0fb10494c86d2036881c387c10fad27394b82d7d6908f6748f3d821f5c2277c09e00f3a42ca03cbd7d2abe8c6fd73e965f5923ce90b28cb5a1e768b1b6fb93ea3427a3eae83690e35079dc3ce90b281600197821b4871a8081f745b048003230993d486e99c66ef83cea124ca477190a237291b3c06e803760126914d408aa02ea3cce8613a42c9f468f3a84e51eec8a1eafa40104c0410160f0cbf0f8da89c497b41651f43c1b450da437e0486f229acb8c4f96d085c04361bf5a1b391b3e86d15c1684d292f480d9e036801b480e0a0e3b198a0f9c47cd607a443cf23ced0ce0ea26176c860c07fd23f791e1c867073d90492451f014841f568f9747cda19c01636176203292194518ec1f0907a7a586c6bc6437a0f34f902176e85da45ad22d5d0e3c8e3e4483012080bfc057606cf01b4028e205e8470f81c408a5436386414e6c6662886d20368b3719c168e3510da406e60387399883d221e840ce03e1f0329236190d888cea033b0341c1b1c0d3f06bd8e84c1e76b82d02e50e35172ce079e436903cb90dcc070e1f04256757330077e48cf030ed65fe065a5ef6116783130f78c1e76b2ee1c168e34d0b9438d45cb381e790da40f2e43148313c18ac0dc6037301bf80e1c07985cd401df97c0204005d6a22e680b08088f089d8e45c2bcc2ed9151e159d5ef22f7b07be611b202f0a46780d688d6b4675019d80d904ed2176e8bee02f422f98140e881f05cd04748249229bc0a4a04d90a1a21148125c919b2643127328c13d8903bf22c6c6fec17621d09aea2474183a500bb409dd86c200651435e235e91af686be479f21e6119d40ceb033b033b81a340d2706b3036380d100d3a035401ac80d0206a01ed8258d92b3a943d5edb25d980a4a21ac0990a4ca508a4042129dd0492454324bd814be065a4c29092e849322ed91ffe32b51ece82a1914b41764054d252cc344c85290f92017e80934846244a70226c174c2c5e09248bb6429105d9815349f1b50d609ce144e2063a02f701e65160e8a66049f03cbd26428a4f4229013619cbc2c6c7512277603cf2e7350f3088e66c3f053e053f029fc0a700a771ea783ce90b2807a443d081e682cdaaed4428c81df97384101e5abda1b482c6c959d471f8e73571a805da479dae6ec170e0b9e030a0e84d0d788d7a4675033ac1a340d270354035b81b2e3d5743260313d3a5c2ed9198c39b142ee0156017bebcdd44d78b07864b03ce9092485941abba580065ac3d355c2b8cbc10f3416364acea3cf90da439cd5c6a03ced170e0614058d8e84d2a3c8927046b8111592f416506f8c32d607832de152c0032f0427a01b481b6c0dbf0375038fc1cd638d402ed2207dd12412c00b54241e15ae0f4679bd0b2771a90926454d25c3c093485d412cf0bb743230cdf5194e865442ff0a27116b684f646350b2f8214881e8655a1ba10dd28dd746cf01b401b540705073781cd81534bb332e3d0b271c169ab983230ecd59bec24990dd40e0e071b8126979ea0a67047d85dd1190e993e0a500a9a55cd89a884d608a67029b0f35169420dca595a23678397418600cd4ccc6124c8dbf03750383869c2849a4455029a8636022fe0f42f3620a700a2e04e7251604cfc29ddcf74f2fd298431dc0c74689a72248ade124c8490553bba08869fa19d80d02d7e608fc259e0dbc86e046cf0369c0e680e0f1c198a9a82c708cdde5cc24990da296354369024bcb7d425e879688b1a0593839f86ec63cee176c8aea4575a2b1c082ce7fe794e0e7e7487092642e08a9dc4456947648192cabd0da4095f03688cb7c24d415f878568a2a029f029fc0ecc0f3603d103d1c79108a97033a019c819ce079c02002249919568f3f065da39ad0da406d11e46a10f010f4e8c27912bc8a439505190efd0f166adb0f16762f0f3f1e30a39fc78e8851803ce0f1ec1e2c3c791c6a21b480f30901e5da90f161d67216f016fc058e03cf27c8879f43c580f4885c11c6a2e0b40da406e603990f1910f38356d199ea2a3c72640f3e42c71f2283ce0d5b4662e1e7a0efc8519028b028bde2ac24990e3c872046cf0369c0dd006e01cfc049a9e1d839fc71a886d20713838bc0e64079c03d223c58124c8bb743cca1e617860864619bea329d0ca88c6a02ff02cbc3ff0bb2e02410d0cc82c4f0c41f56058e119b810c073a80aeb47f5a2ab80b741fc616ee079a079f210c1cea41001085443d21cfc0e7f03b33c27851d891f9d9c2277c09e004f102a0015040f380f16079f81e8876e83bae479b010011d960f2f43cd03d1c1e5c844a1dfd8efd00f48881f1de4a36780d9c06e8039a0d5b4103c877e422a011850dc08da703900e7881e7c858e056302ba9747805ca0f3d09264804ae8c10e6c88aa06d50375c82c41001779a8434020c81df973a2079842940ef9808c2889b02c70e7cd484cd6da176e8cab436f236f90dc08d9e03680369c0e440734037b0383c09c88c2b030b017a119768618053582a6930029615079f22e9c191c5eee77928d9e036701639de441b79ddac100109248bb65ab6820790efc883f1ad70e7cd19d4067a035301aa40d680afa02f0ad6d9529a895a114d04004230a2138103c86d1436901ba9ac9c3cd81e8e3a7c1cf88402477428c961052a3cb908943ad442df0e7d03cf41001124c8bb74655a3cbd1e5c9b5d422501b48118cbad446d7037981c8c06de46df236780da006e8037601be01c3e0e6e038801ca015f605cc05cd01728667e0cbb424d21e7914d63b6c44550102812ceb9f403bf223ec1234091b170c2ecf4fcb410b876de8c96079b010c1052c3d1c76743b6b1e5f3a7376790400449322edd19568f3607972e9f03a3e1b5d422501b48118cbad446d7037981c8c06de46df236780da006e8037601be01c3e0e6e038801ca015f605cc05cd01728667e0cbb424d229ac115409675d9e210280860077e447d8246812362e184f7d21861d1b4ea202d10170a1e5e8f363c830f3f766d3b0c7599079a764d0ca74268b56785dbad559190c358a45fd244485dba2e9c190c0b57432a217f922242a5c762e40267612866e054b819d07598842e1d8ea3b5c76181f5a1e2c3b1a43ce3b179d858ec3d76183fee124c8734439b251191b3c0daa036f0375dcfbcec2c20128ffe42c73b05877783bd8804ceb81085c3ae7079b3b049d8022b783ce01e881e2c0f4775ff067073ad382d1c6a21b480dcc3af24547815240b1c2337021801df9726431521e7d0cab4efe8eb4c0b9805ca02ed232ed174e0f3e43cf216394304eab9d644d5b5295c841c7ff41cc11b3c06ce1ab6b87c85db2eb3129be8d8e4364233a80cec0d4606b58163815d4b5a646bf1447118d071e4390236781b4e06e074ef356d47a3b82d82c70eab120d43be90b823b1a1cfc15a51d5c8bb4c75788efa476322df9d37419490ca2b2c94627b16583d22e7580b1c8ade0f00b63a47d5a2df80b780cea033803e691f3686b40d6eb2c9824201e69d5542b1c26082baa0f140bb65d46a2ef80c180e9b077702ee8195c07e65d4c83fe90b7c0fde42c7018790860e84a0ce032db0a2ba35e91af68ceb033b01b000d0206c402180514c329439f81e8c3a5d1d378f3a858db985820022499195686ce037401bb00e683a73040f212691976848120e70718438ca36780da40dbf023122319111e0449020027c7c493434192c22cb260860e9b673ac1dca74d28409077d2cd11d314e98474c63a6442dd0e7507f5ce97c3f8c19c00b1cd6160fc2858e6fe139e71cee07a482df02ddc7482e8d2150c852521890bf6133f041002088122508f0092e42e294d3847b3a4d82a1046792a0ae84e748e14df1d09a35ed0cec068174890d8e4675033fc11b412261e768b1f6ec704301e750a3a051b81e61657e1e661a8c86a54675033b81a0e0682732311610a3585e8879d2e8c50b1c8e2673a81fba152e10095b0684619c2d21b481b6c0dbf0375038fc1cd605da479b01001124c8bb74b0005768662814e7440f2129408c0885702bca2bdd741285f20391253bc2b0c2c6c61fc1af11af68cea033b0341c0d02e6461636c4ce08a817a508c50b7f65bb095f0935060a0af108da098b8e7f8176c8652431484c442f0c17850d688d6b4675019d819fe0685261f044908c1046244632229c8f0c1638ab6c33fc1a8cd6c20e689d1f06cf1ba284dda105026e430ed65b60d7b433b01a04ac04150829be8d8e4675033fcac04249919568b773451081e48110daf845537e19cec8194911b44c5e0c521214446d131182c70472dc8941638158c8e2a6b96245a37cc065243140e190d73c1e791e748b7b662937eb1e7534ea14350492431401490184c0cc645c725b08a2f877e8d5ea1048df3416440b203f1a1e7685900ea90b1b1e77051c1abda40250e68873646cf036a81b940dd770430d8e08a7278082388237c5d628d9e0384838697b44e641bfcc14700922849042388237c5d628d9e036f01c241c34071e1ccb21b480da216e157b422a5c151ee4f20dd40e6b1c10a4025c854e0b5bf5c4678ac042a5820129476424827dbc39a42499195686ea05c31057879f216c02ec4e44a52aa3975447f811f8103c9706024d21ba10dd28d9e0368037281b8e0e1717b204918655a124128b28dca45d383678197686e866c9040045dba15f165f82bde151e054972c309264225013d053be913b449792e2879b81e881e8c0e7e076581e841e7e382d1c6a2e34d65dc06d2196501b900dcc070c038701728726a968d03d2219c07290966d428cb92b9ca32e4543cf41001727a38e00753a1d71092084915c89216c1c9041df908008490489d2223c103c885a02c2057983d2219c02af0e4ba08008490489d223fca1f4e4687252966d576a240783bf45da0721a040043ae256911d4e84904248ae47c5f503aea5ede05b003102309c0c249ce20a3207545c8a079e82312215c40f42dadc8942dac721e06524627818a539c4236810bc4c5e0efc8f47720f0c5671c9092642ed212c0adac51700f440f3b479f8e351705a1762036901b900dcc070c03870e3c9146c051c02e501e650f30879e462b0e39061fc100109208491521e01e7971c6100917b202079206008ff03cca3cf90b605a2e7040e0a252aa0f3e42d816c883d081e91717e38c30a2e0de4dc6ac33a80cec06bc06b5875b861fc4198249439adc624e139705a1009439a239ad1b3c06d2070d03919c09c15e51c34870e46cf01b480e68100970050cf648ab233a80d6875ba0d0a908048bf1d6e833a0e27dc4ec4200a2e42ed919ec867c467da455919d40676067781a980d520d8e035d035f815f437c54a6f830f90bf00612181f0bb7472301cc84948b2ca03228561065542499170c32ae713684bc0efd388c4200224991036040e04670233c0930077903be01dc51d8e8592051d8583848fc39fc0f380bb74655ae1ed179e0cb707ed21e210b240a3b1083a1cc11b3c06ce197a02e69082c1e89c3cc28edbe343c5870e407810783a164865dc32ca70d30a3b079b0df190b243cee09248d6b433b01a1420a224ba0f020f0f077d8e188783c1ad119d40cff6bf3384e5c04877e8a968f3a8b95065085dba32ad18ce06322a01070e65e13556436937ed84932580065e086d20375038fc0bb48ba702ea356682c90cbb87004b82d036901c39c09c2499344e32ae08008bb75c012e0b465dc06d2040f21c381c4e0e2f0214815e1156e055c03cf22cbc0bd085b1142c0f3e8655a33980ce232ee0da406d8701920950ca906d149a521b480dd40e6b667f06bc46bda33a80cec0d8e03622eff851b2646828e33a7835e235e91af686be4675033ac0cec0cee068381a600d8806a012480c9f820022edd0af88af742ae02ae8663617a2080084384205086f997a216480da286d270050492449f824e82cd41ba81c7e0e6b6add0d4f4354233a819d60d8e06bd108d82ca0d3a5862cd5edac7c5d30354c24991ffe0ba644a7145084ad058a86073211846b817142cd432ad1cd65b2e65a81002171c331a19d41ae609248d8e4365233a819de0cf6068737df852b049a9a7690de822d222d9113e42320cdc0670053d829fc0a8205420a6fa36390d9286ca4675033b819de0cf6067f8343c0d2406bc0348834386f883cea097815da661904500b150f3607a381e880f3807a4476581d981cfe0f3f078b02dfc6f2c379d1a7701d5112f43577451d028dc1476079843cca1df96bf284924217040ad0da406d10387039186648079e446d8122511de092e420801714250c579509248411020801165113e17d9125d378a5bc72de450820045008b3049248298423045b413501e5e89e60b018f2e83aa258d90c28187a0c220b87160f0782078781e200f128efb076383a9d12f405946af105946aef06ce4368a1b511b3c06d206d501cc01cd60e471965092bd1954b55c6bcb0ad76ed30fff03c703e386ec63e7e1e6e078a6ecd1513116d37634a610dca06ebb60e9b44a277c09e004f102a0015040a72053c029f045951d96076603cd039fc1e6c0f3f07a381e881e2c079c079723cbd12f436c242170dcb90860077e451d828d80a3807a443cca1e616b7e18ed1b990c585176c8ac702f0a1ad1082204120675034bc1b0c1ac10b880651830882aa80c540412265b043005db21df96dbc371003d22d6fc6c70079e42aa015c9158e05e1435a235ad19d4067606c301b200ca486514627831580cb48798431c818e81e7c879942de363d85db232580ce805c1153b8dbfc0bc28bee05638c5851a8c86a44675019d81b1c06cc06bdb6988655a1ad11ad686b64675019d819dc0d2f06a3035680d780d7f036401ab062c28ada056303cf9165c0c3a42088104852aa0c26032d2333819768a5719ca0d1d80f3084fe4c8d862e82f481844155436d9433a36d583d22d8e00f3c84126c2b05c1153b82edd103e041102090d6e40ae48ac6079f2a408521205e8543a219100c4c275803cc231a9a6dcdaf10c220aaa1adc8aeb82e20315c66342ed96b2a8d46435221a956c300cea033b033b80f488d07035481ad01b1c06cc06bd81a080ce805e145f70da81122c89174249211a820b489570255322c83bf21704147636985ab6a1b450da435c218752a77061d230980cb48cce040f8a0e114ae339403cca31ec0cd28b9f19fa0d2c879f43b2c176cb63f42170d9346c9885dc02f4818441554057243b301e681cfe0f36079f83d1c0f440f1603ce0d7200ea8843004bd01df9103e04110208010486cce94df46c7233a80d78d6ea176e8620435e235e919d40ceb068381ad00d980688035401ac81adc0ac605efa3cf90c4c05bc121201e910ce80a3b14810a42484bc29ec28e8537e0f348cde0f3436434a6fa36390d908cea033b01af01ad6d8d21556057245db22b1d10841e69ae342bf830f4d63d203c94f82013068a069f1ac985bf0d831ac7c13c80862cd1e176ca31902f0a2b1d8b0c1b791b7e8d9e036901ba00dccd5f61c548e2b438b236780da006d2036701ba01b960706071bb5f8888604918249230e90d788cea068381a250f0c8cdd0a7cd6fe18de329e0c22d83e176c8ac702f0a184461d41845893418a4996c2df9abec504436f42499201287344735a1cd91b3c06d206d501b781b940dd70248a3c5808e0339a424d21ec511540baf08c5046c122f04004493212410922a4c46ac30bb6462d831680bc2865a45cf831e8334c29a8115405d404b3a16b9190cce12199cd6621c1c0e376bc10926449782959904432ad69928cb605358d4cc2e741249124c8cab42d622d6d0ba80ba706378126919768936032f024b94d28196a190c0ba716af124d092507120595b31482790217c466ed6560a8414df4af38d8e861301969199cd3266b4a2eda0c221090420a0bdf8bb4145c918c8f3b8352219d81af630ea6b5c358e4675033fc1a8c0430048ba1058575c10c06b4c86a44352a19d819dc0d7b0362b34b85578aeb86a321a910d4a8cea033b033b80d680d8e06bd81b140ca2b597431c0909c61d4cd2c2f0ca9dd941c2aac575c931040f424990894046144551058953bb25785db21aa40d68235f0b150ba705358321866dc184831045d3034d4cd0044228bb6519b830fd15d48d7b42fd147899cd0491851db30b953bb0d7836901b45ab6c2dfc65ac16001978902b8200239ad3a3e86d204350219897fcccfc2ed4100108640434103d0a37051d07b885ff031a8bb84d3b424d419516ac032aa0ca8b55c19550470664d0bb74655a32180c88cb06176e8cab4633818c80bd0864219770bb7472301cc80ca88caa43221048824921ad11ad68cea033b034f80d0a119e26d104c804c702e5cb3fc12493e3690801a81030fd125c86bc435f2114819d40cee068f0349c0d4004e84543214984d3c1b49a764295854d4909c61f41d690b283ebe176c8d7b06cd830f94d2e861105f785e1824921ad11ad48d6b4675033ac0cec0d3e035e01a500d0a06900543230f9125c91a9022904e8922a232ad50b21c16092484f00822a42004ea886bc44972333c19d408ef022915148633018c80f30879e446d82da80aa853620a801768233d04302aff06695a7e24be8366412490cd28d9a46cda33ac0cec06840695834dc125c88ef0487acdcd08d827aa50101d522e3232ae0e1c32f01e7504f813d51fe428ed09264655a126911d68dd746d501cd8b65c24990dd406fa024d229a8115413ba4d0299c60e608e6746cf036a80d9c06e806e7a52b833a07a082492291c125c85d2134a2ce9518f6d30e52aa4026111c22fe66da8a6a2ee906fc037f027b8280c5171a59c467811de0a86425721144669c84c50236013e4121e843004130159817be858943088afa99d0b38999ba8a4e81e5c8f2f452b82a6914d4336d4369037180dcc08eb092305e14266014390bf8842508f9052a68ed0cab43752375d0da40daa084d21cd94f8c27a866e6850c4212047c829c0d17d152e0a8f176aa24991956b46144f78d1d868f20f8645cf89d2d18de3433024d29b510da40e6b065da3198194e87304733a36781b540dcf5d630f3e45cf818f93a5c2edd1956a90214aa89a04197684904633037291b968dcf46cf01b401b540df706fd8399c13dc0caa543a05af8280c1e6514561e6268ba8a2b0f33342b03dc2d150650687c64804aa5541f0c9b9350eb0bb74655a19d0687a8c6f134722e7c1f0ca90214aa89a040c880cbb4248217a10a540c6606e52372d1b9e8d9e0368036a99efc24991956b433024d29b510da40e6b065da19980b989cde195686e846eba36781b540730039b0a7c4653c28b867663283461fa1af119d406a91a1081ee80ed0d05e67e8294413a5ad05d18de24a7431f090dc0bd233c41dcf0492461fa1af11af48cea06758341c1a3c0d27036601aa06786092e43cc2cf6967e8274b46378929d0c7c0505121b817a46690107859e203ae9134e87ee5899018481fac888602ac81714583c2edd19568b9f079f2a40852aa268119ba832ed0920a6714295031981b948dcb46e7a19101b3c06d006d5017a11bee0dfb0733827b83db832aa1956b3ca134722e7c1e5e8f3e54aa89a0419768490429501b990da40e0e19b6a29a854d431bc494e863e121b817a41e7cb3604ce309264655a25384d28849a5253a1ba91bae85e90369036a821348736065da31983cc41649985c19d0201287be439a239ad0e6c8d9e0369036a81b9406d106eb8ce6c248c587075542ed90d6805e1463da8ed8249212a953641439508e844e0210845a930289268493283ec08e0126a208a9318367309e70ea92a770797a29985d3a0a9a4248244307074cc510da406e60399331782e90227c187e84ae4a6406bc8655a1bb11bb48d9e036801c141cd443520c8c91120924853a0298824b90872043a08b3096f121f0cab54aa96cb852f0a1a862b0c9f837301c3998c4389c0e2ccd96124c962619570dca46e5a36780da00e260715816602d0c249928b285d405cd849a85dbaa4084d02970f02f42a9dd11be286d46470151409228ba706e52373d1b3c0daa07370399ca84434680d34099e142f0bb64329217b061d41140274c3b196686b341453fb2f88244229f824544c0c340c146598d4249965c832ae54eec4ca176eb2f4436a292bd1b5406452ba904004493293244948a4af665924ed0200224994888a4f4036901241092286ea0238011c8093488fa103d0bb759650cc80529815f20800966659650157815ee8568103d130a11a4131f997a2fb58248a11c108accb2865542499195686ea071f839ac0bb48b9605cbb2e2997a024992c1c1600197821245092086d20375038fc0bb489470258049a832b0309c2d7a30ee159c0acf02f422af840f4150829be8d8e497d1d2282002219c10d6207a0da40e46039932d28493232ad0e448e4646cf01b480e3c06ea073581769173405cc0853849a872301cc996f47dbc374428dd9694cb2857bc1898653419641d360eee0a2ba54148cf410012bb408660435081e85dbacb2849488caa457ba15f10c020beb0bd11586176f0bb64328a194918ec51aa176e8cab43228321c0bd08631197708db3997077e428b0799995c81e1116ce1fba0b600b6b0f0b096f042f091682ca14c48655a9cdd0b9c8cb60663b29184932841421bc86d20368837180dcc0e5f0248a1241422a326f4200224991956a7105947a11f82dae08fb0258023ad0bb48836071f21b400e043290465b0199050e8192a41d414b2124c8cab424d21ba10dd28d9e036801c781c7605da45ab033585d5cc35c64be8b1a086f21b480da206e60248a124164e2892645438257c64d4849a42c88164021e63f1a124cb26d054d259ecbb4c7d000b1c0b1e1d6d092645438257c093486e84879836780dbc16e1075b22c7c75bcc95c3d2412490d788d7a4675033ac1a0e068828f7067018d22166464a2078a1911b2138200224991956a90214aa891dc64288dca4373236780da406e80376038b81cdc0712086f2126908fc05d40b698259d172c0cbb591988469114e045c040f211c9917c2edd191c0cdb45ff85ae85dba17a10ac08782158e2c5e0d788d7a4675033ac1b1c0d97032d230994ad43cf90b643cea1f9e85b20fe907e642d90fe6837421ba91b3c06d206e50124511cc0472081807b88821840087a30c6a590642ed90a9c0a9e07c703ee93c4c3ce91e6ec826199e196a0f34c81e590a2a6a124cb1fb4473012451b948d9e0374012690b942b9b42940a7718d2cc69563f0b13222cb07a10278013c422ca8ecb03cc2c73941f6ab9b508e01b481bb60e06167d2295c2ee88cce05d503cbd1154245004b3a7c6808ec08fb061d2c74c0cb48c26031401f051fac8652431e02b181b0c8cea42150d8e4c76833a81f0c8d8662d304004493212690dd086e943752375d1b3c06d00369036a80db206de06e501c140df206d1039b0124509208472040f223fc0854042c045fa2269635eadbc0276226f854d43d990f68b16a62d3065a4613018a09bfc14f80f340f3a479b83b2d2a1c2ed91d96318d431081888188c0fcf43f82a500193c8d874362a33ac19dc0d5b035285a640ec0b13203f621550166e841115d7310503c50c53909e40f3703cd03ce962de840044932c5d862128d9e06e5012450920847e047f812690dd486d20368894b040f427bc62128d9e0370837280922881f11d729cd03d08c5ad62641d5262c01e7a158cc5920ca486514eb9a18a00c724c6a0d8a8cee035282aac2b943cf962ac06524328a3ced0c720c7605630155050a8689a0d8a8cee03528554d104c0ac60ae504200210850e85db21e68624a29cd189ba1538153c0fba07d721f691f6e85724b61035190d4a86204675033b81b1c06c5032921945197c5caa53b2b12d58990a15848ac5d8e164e10de5115a51d9227694fa48540fc743f303f192d84275d03102309939c41001124c8bb65884a36781b9404914248211a408fc08ff024d21ba90da406d1040f211c4621a854e02a803eb90fb487ba42da276a94a08950c1eec87e653c10926437401bb061ec126a0a7c0518051701e280f340f3704932c38d0da406ea06ed8126961ec29cd12150f3a820022edd08fc05d40248299c51b948d9e070b038981c5c072e0597816b10c0230e5442b856a84b3a41d15ebc10010da206e60248a124161b0a9cd447f81200103c84710f71242a4e790492456b8bef10810040902328119812560eee03bd03be90ce02fda186281d49163c306d185c8772849321650494c94765115a1b480da206e60b70a7d000dbc967b21bf08af027905d886162afb242c90c2a8615c1daa1dcea97d122b065184932a40852aa0480614b09265837aa40852aa30870248237291b9686e646e7236780da006d206d381b380db806e8037601bc41bce06f806fb838981c5c072e073701b680dec0dfb0381038d80e480e0e070f0b06c24d41001124c847e047f812690dd086ea46cf01b481b94071a0368812450b9c881e432f011c40ed08c3f462b01af1193e8cea031d17518773aa5f4b45c1001124c8cab42cc8becc5f74875242c9013c80ee0976214ef0c0fd0da406d10373083ec09228490424d2239808e406e846eba1da12060081e46cf036a80ed488ff038281cd860060ee74767a18f05b782dbb464fa2a6914ae0628065da30fd199c9d26124c8cab46db036ec0dd40ddb037a037b80df40e060707038dc1cae0e6b039c012695736852205438bfd00ed4b0030767a84c42d3c0666065da33386032049142482239808fc07684773a18f0193e86283e370dca46e5a37391b3c06d006d381b380de20df7070b038981c5c0722039701b581bf60e2b0392039681c3c2c1b02cc2b4685db23ffc08a00a5b061fa1af119d40d27034d0928514348bf6031e018e816dc906e195688fb0248237291b968dce46cf01b401b4e06ce0378837dc1bfc0e26071701c880e5c0dfb071581c901c3c2c1b02cc0ac4856302c1d197709264655a14f814fc245a428c028b80da4076843b521ba81bb60e0e073584379494c049a458d016480ea488fb053381dc115348528029503b391976a96045d525cf87a32fa78eca84fc886f21b480da206e60387012455edc12420b288b0a080090de4bd201b480dc806e6038601c380922849057b22453820022499176e8cab57ad043790da406d106e301b900dcc070a038601c381c8c04914248211d85edc2f69489d85b845ec81030040f223ad11f408ff042d0126915ee857946eba43cd0be40daa0295017a10e6c0cbb45f7045940f140cce17bca2c783aa41e910ce02ec8176a0b7c45d8e241b5746879e83e123e190b605b0a08008472040f22168167e15e65ec8040045dba207910b4a66e0800840a041d859980af28ad6423f0120049ae98992c970400449322c680b24059416350124509208469023b0bbf50b44047e047f81200093486e84375236780da40deb038d01b44103c8472041b020e808e2166d08b2817390cbc07a445db219c05e322f1142a7015400e8c0fba03ec21f690eb287ba47bfa31585e50065a431d294a8249236390d948cea0677833d81ab406bc0687016710c40945c02e2816004db824ba1f34ac8d54a4a295c0d3084e446758307ca3341e280f422f0650d62bc210f328c7714a5231583cc43ffc53bc2dba0f32879e479da1e6142921762062b019690c74327e124c8bb74655ab5d55b7684d6171f8ba6841622e9d1758211c422ca2eb146cf01b841bf40705054d2296812be0a6b024d21ba91bae86d206d501bf01c8c0736065da1978198e0b870880a263c0bd08bee17698bb490f488a2e0f3306700f4907a457638bb205d928f9b47cd23df92ec405b02d15078a5d832e660fb50fe64a2ba1f1153000d7b431e1478975e01f090fdc863c143a9f1b975aa6e4c5d1a22114328a18a4261445024836865a42d8085247eb49a1049341001124c8cab5744a257c11f426b0454d233280e0a870646cf01b400d9c06da037102079416a083a09c90926447d82998973c1488150e0528052b84594124c966d03c50b9105d1888fb024d2b3d8374416c079f4ba250f4886705cfd04004493212690dd086e946cf01b400dc20dc70475a1028483c2499176e8cab44a7012c011f4095e167aa36780de206f8039101cd01cdc0cbb46670b8610c3005e842f48b9a00fb4b7425ccc0cce5cbb0bb6454f015401f6e8f7f42d8018f02d169448169d2e56474d83a590e84a99e0bb1096c8d6ac1249187e86bc46bd233a819d60d0706c70365c0f421f1a4497219690b6005c6062783f59184c331a1f568f9b47cd219c00b609d8e080089264655a166411cc0472170a212c012be08fb047d025785736a0fb4b5a820790a440a57036902e1c1b3e86d4465da1be80e7006d006d5033380de40e470b36845940f142df105dbab8610c3005e842f4ade685dba277919b68602134d0400449322edd1956849a437421ba50dd48dd746cf01b400da40daa038281be40da20e46081801cd8103cadbc054d25ba90a440a570b36832ed199c061802f422e1c0bd2078a08b28b79909248a3f029003ead1f368f7e4338018f0187e8a1a489e86bc85db2b745153c055003a301f851f6e87d843aca3dfd0ce0063c061fa1af11af48cea06758341c51d686880a2e210b83d222ed90ce00c3f435e235ed19d40676035a036380d6006c403d0817851ffe1f1a432d22db918ec0c9f4314079896d70cab8493232ad5b5aad6f15cd812690dd08dd746cf036a80e0a0736054d229acb65c24995b3e895f04af0b3e4176e8cab461b02a694d608705465b036781bce7bd20800892645dba32ad186c049a437421ba50dd48dd646eba36780da006d206d3836a80dc20dde06fd01c140e340dc7037c81c101cac06fc06f501cd813542b41054d2299814d60907465da10280854271f4663844050c3285e20995116415cc01e2859dc8a8716b1ad088655a23985ad0a0fb4369019981c0c14b2124c849a4374236780e02b4020a500a571694211c8080089264655a1758167e2d42024d21ba10dd286ea46eba36780da006d206d5038681cac0e5e073781b4420600736040f232ed10b42d2d057b2336d2208192608008bb7447d823e841f6881e436901b391b3e8e57039c05dd11b3c06d0070d039785a5a0cdb4324a180422082bda176e8c36030d2441017fe2bda0800892645dba30d85682871a471b238dd0e388d9e036801b481b4e06e806f3838581c360dc606db837bc0e52049a44d5823ad416a08fa041d020ec138c8c2e42f1017c1595c249959fe049a4374236780e02071a15a0a239967d4b3e541f688e6036903818172c14b259e896d74367236780e34ad061956866615a0a14b11c748daa1c0f09264655a82c459960a9a49bb81c150e0c8e0e46cf01b400da406ce03740379c1bee06da03710377c0e50049a5323026ac4d60ab9b0b6b827b80cbc0cc705c38aa3c58f02bb41646859b55484249919568a5a04af812690dd086e94375237591bae8d9e036801b481b4e0daa036c81b841bbc0dfa038d0393c0e080dea039b026ac170e2a8f15da0b234591c8b960473032ed28320cce16190a5cd0ce029ee565027c6d0a4805260f4d2c904f8da30980c4086bc46bd233a819d60d2a034d0365c198c864e03140325c34581ee2562e85181eef2c7859090492451f014841f568eaf47cba3d3d0ce0ab8a499c32ae19568b8702e72331c551e0cb6032f0aed014dc901e050f859b5548c12490872043a043b012581d360751439d21d290e828e9654cf019c02d8e5b22124c8cab46e52372d0dcc8dce46cf01b400da40da7036701b700dd006ec03788379c0df00df706ff038581c4c0e2e039101ca80e5c0734073701b580db406e206ef81bd81bf607020715838d80e480728072d038381c3c049a44a70b06c0b302b6d161809ac115348a6a05c38332813562aa203c50af590ea286705145052205438ad0556e62b9803c50124957ac8876024b03a6c0ea2873a43a4a19c055c42b1203a025dd1199c0b87564d04004655a11f80ba82be055cda2e582da60cbb523daafd52d3c081e423901578580621e04226214a0137c2c041600aafdd333c323d327c4410159c2bda176e8cab42f428781099009be0270017d915dc05ae44d3019a84ed41001176e89ab022b210284aae8acf044b83238191e05ac42f4227b80b3c0b3e059d82bd917cc05f0050302718296432ad165e267155a0817390b588a9a465b02b3814ce19220b302b6d15d60af4114d42b41153504924655a26ac57302b41135822a6914ce0b8706650aa8857682b61453f029fc14ee2bbb429083abd1f2eaae21e9f2973451703d391ebc8eae43e0a11414b042ed918340ffa475f23f5d1eb486700221280f82492166456e62b9815cda1488150e2b9a429081f441f568eaf47cbaabed0ce0051815712abd85cb26b0829102a1d5cb41f850ce0a57a09248bb655c3a18301d7c8fd747b5a18792100045006bf224b928b80cef022096a895b0a29fc1ffe2b8007eda9b0553bc16e61956ab12158c032ed568c8cce05d502e1c11f42b2604b3a3add11365ac219568a6a109885a7815348666568d0cab4278813c822c88eaa4535084c42d3c1774454d232d8568cad0608008bb74655aaaed0a440a87157d8ad0c0ccc05d615a0a32ed568c88fa0b4f0259d13562973442b814a055920af6427b04410561205e842f885a182002207908e4acd60ce02b40125d8cab8200232ad56242b18065da333817540b87159525a78103c855e02d0aacb80c6c852804ff0113041f42edd0bc405f1056b0af6959303add1ecc84502d610bb74f8da30980c4086bc46bd233a819d60d97066321898344c85a145f7294c83330cab875ba4200187e945c09ac06be8200232ad11cc0472027b0207911f42b090333052c8200230d814ae17744b94a2ea811560857042b02cfc15ec85110882019252d64100109248a3f029083ead1f368eaf47cba19c02ec42ac307cd2ab881e9e97745570a2ea808e4081e447d0259d113608ab07afa474861fc1109409410010a500a570bba22ea855ae855e1564a20792d3c26ae08008bb742d0a18980c6c8c9f42f1017c418de063c057b23df915ac885a4c9f0c3602af02aec112e0c2e04cb09c682d8019450ca48c76062b07c240f7285281e9f0cab535822a690cbc0a5a053385b4c14d40cc70665027b813562aa21553a3e691f568f9b47bf219c00b60aa4a5522297354bd014080ce0aa7a0800a7fe4271220dc44bc1249176ca7384bb4017704eca892e520da9dd1148e1b9313b8aa7b8bb1168b95478aa354b9c9ff92cc6225e0ce02a824b31811c452f4296f539c27c05261427654309144f844b823ad4ffc050154bd013290bd29ce21d74875c42d805d8936dc2499125e093614f7a337819be067002a08a7c84a60aa6a0f49045a4208045994fd2a8540f422a4c1e7508df0248a37291b9686e65529236780da006d2036e0379c1bee073406ef837ec0e500e5a06df838380e24a9021b948dcf46cf036a80e680e6754652a2d07a302e5c0f34065a479f21e7916be16b403aa22c9c41443cee08008cab461b014a418cc0634054d232ed173428041456230b81356040a4e5b0cab543a05c3c51f2402a46321786124ca95514b30251c1956849146e521b991b9e8d9e0369036a80db80e2e06df81c481cce170f054d22e6c1976a8f4447fa8ac842f950a9503a1c891c8c8e4746cf01b481b540dca038281c680dd406d40248a935024849c551b9486e646e7a93251b3c06d206d501cd01c1c0e670b878a7e454d45c3d42542edd19568cd7065daa0a00bd08cc750e929f04a610c661977170f5357170f53a729e6477d23b9d1d9c87684bb1055dc0a3075ce52e6a9db03d723ddd0eaca96b0f4d17624ee90b26118d13030d6105f2195504f11e5d1762028c2774879301f911f3607f40773a54390648bb79471aa38852d2253054e282e5c53920feb43f2216d03f74a7180fd28b5f0fe305b22cc50b9714ddaa6601f3607f414df0a6ad4da413c009e204f253530fab03ff0a6ac536884f00278813c94d342499128e049146e521b991b3c06d2039a038394d542c694254a68054d41ed11d74a9a30f590f6f47ada1d890b281f994ada9e2d84932a65d053c1d450e9485b01d2d0af742bca17c82b0c16c03cf4249919568dca46e5a9c6d1b3c06d002c9016501bce06f6039402e6c19768a6b05c381294172e09ab13ff0a28852fa297a47fd23f990b603f7a1df4877242d80ee794b7aa5cd0b600fd643da23ae952d61eb20ec48fdb47b7aa5ac7adc3d5d0fd4875c47b3a11402100a58652aa296614ae8a9a87072a4e90da408de037304918a2e018500884a56e26ac1ec252b2881f5279151308b30628198d0cab465da2e6d2984517022cc1cd149408d9e047f83728248430d8112c044816570ac70b130abb0bd105940ea91762193f0492451f014800f728c5613f50bb6454f02a7c2c4ca4f479d41ff90fe085b41f9f05b40f3d0cab466ba937820021c152070383a08008cab5488012411b9486e646cf01b480d9c0e260717036fc1c1c0712040f22a6914d60cda05ad216b9165e8857056782e5c1ffe0c3603fc83fd81d340eeb07cf83da91f9684f008b101d79117e846242248b2a82002249911fe081e4367236781b94829e080087304733a36781b5406ce06e790348391239191c8e8d9e0369036a81b9406ea036a252b8655a1b9949e886d2066b90d285dba32ad19ae0cda127a219510bfc16ba1b1c06cc258b0492468381ab8125c85d00b51052e1435075c45af8eba94132a2f52984a12951ae28530655aa325196c284f4321099942e0e3cbe0800840a046f012451b9486e646cf01b480db80dbf070701c481534a8ac518128c0142e210011e5ea8c1040f21b450da4405211fca1de195688de142d049182002a261081408de0248a37290dcc8d9e036901b700e680dbf070701c481534a71b544ea2499509e8642053589324094a0b9a1451a22b845fc30d8595c12490872087703a4aa03c3a044028655c2edd0c8a065445ff0a278493232ad50a6287b465b0a13d0c842665138122a6911be05340535812451b948dcb46cf01b401bce0df706ef81bd81bf6072804d5827b8094a0b9a13ff15b68655aa1dd206086d22e33286d05cda87385cfa68e884b0bb78655aa10919768470039a290bc248c32ad11be049146e52372d1b3c06d006fb81cd01bf609ee065da319828142ab8ffcc1001103c9301120f0cab4248237291b3c9c5a0c88056916b707e64b650ebe8a26857285dba1788509e0b9b507109264655a9a6519ae271315352714054d29c6d38ac1a381a6e852a0924867c0342a6de85dba32ad1976a838439a239ad0bc40d9e036901cb0b3fc100119568cbb439a239a91cd68d9e036801b481b940e5e0368840c0488884905229864a83188182465543ffc3fc8049146e52372d0dcc8d9e036801b481bce0734037b01ca01c1c0a9a5403aa05150261e821e569ec2145ca0320c28062049f409bb830a018814f162c1a19568b9b065da14d03ccc165079d41e284f60a7f74a610cab453582998197689ee0663850285dba32ad186c09c74270a3328b26c13a84d5c9c6d163427ea4278013c44ef6857e0655a2e6c19768a6b04d589e843d2c2ed94fc6854e054f03e381f740fbe4f2f0bb653f021884f7dc9f3109248a3e029081f4419568b9b05cd032ed1f2e8534053585d881efc89ab03292194518ee27a10f848f4f824929edd1d360eee0a2ba950c0d788d7e43f3233a819de24a602c90341c19f60ebe47eba24b928b8089f043f845985db232ad17360cbb46670906d0bb89d9e1ffe0efa07d581ff81ff40ff743a881f844e368b1a13cd09a6d0afc26eb53a402499176e8c3605cd812944f0e964d09c30cab427809cf47b7c32ad4f1407d845cd82e5c197687da466707c0d183e061413c387a8898e0d7a82c903eb9466e15ca124c8cab45cd81294197689c7453589ab85db21ad01b1c06cc094605e18655a2e6c17340cbb45358f668314018a939c419490ca2862a4cff0d864362233a80cec0d07069f85170543431580ca4913f166f0ecb133f976383de218a4f7dc1249147c052007cd21ee518ac6b8a48560fc743f223f192d84438a17be84fe46b7a33b834cc1249187e86bc46750341c1b1c06cc049729a5c32d430fd4d1c13440d790cab4248a37290dcc8d9e03690379c0e680e0e04d5a2a6914d6402a145c051812d4a40787bb486b1108c32ad4d4426b046638ca78655a37280e3407300248a9c10653c2499195684a604a382e5c17360a9a5349831b9197684ca029a160f87552185075bc100111fc042c04ed8a6e8655a3729209e8d9e066d01cd08054829c493424991c1c86d2037320a7820025c3c21bca1050369037180dcc26f84248a9a280814211511d70cc702d005ce84932251c172e049146e5a373d0da00daa072d0399cf19c1001176e8cab436881b981cb6073212222207909228ca742f101991293c12494b54a69b47ada16500c2807624a8981881088406bc46750341c125c945c044f8459936589a6d35aa2118136a21b484d9e9a960da206e6024825b5c11f61ee21c1c0a9a4533817303e0c9ad50da40e0e054d229a814ce26c1508c0799830a011089f5412494b548f6f42ca042000ec4892e4a2e030fd08a004410b548d7e836881b982dae166d032887a4849329a950da406e6107d8124112be0a9a438321b401c6c173a19568e0e0735976b849321cc91cce86d206d5038381b9e82a24b5485921fb70926527a20a78298a69486d50373d053c1748334c24991b9686d0037b012944e3c30fd0cd294de0d7905c6198d09264248a27fc194e873046cf01b380dd016d709350400533d89268637891ac2e9a07a24c95047e047f812690dd086ea46cf01b481b9406d10ac1881e8493212411b948d9e0374038981c5c049a4597817505ad417500b3c2d6a080089264382a1c191c1c8d9e036801b480d9c06e8072d01b980e64049142482329d4a4e081e447d0126911be047018dd049046e5236781bee0dfe269b25bd42a3015201e8e99120922a5f709210f3f020022edd1ffe263444bf813040f2886740804a1e591cd4a478036803c6d1bfe144a124c8bb652fa894c10ce81009439a239ad0e6c8d9e0369036a81b940deb03688375c0922849042348935c4bee25fa07f5a1f190ea224a7126f031f80cb48fdb42f0a1ad11ad68cea033b034bc1a7c06bc034281881183e0cbe03310309c1eb6a60303df25b5c11be126a145604fe44fd21308141c04e445432112828b81d8a48f02211463b0f8684932937c81843ffc4bdc07a0433a017000fd2a53544230bb6464b091e0442285fa063b018e0187ea33712e9a40250b8005bc05bf017640e688e6a4735a3e190fdc8d9e036801b482d7a86de06ff81b452e743ffc0fe48b7a12db8fcb844d89678b36a39f84b8c05144b7b2970909a0161e1e5f0400447f023ec2cc0207a080085144b7b2215808c41d521e8e96ee08a424ba4b668f3f07ff896d83d048eb8575417000b8225431e750f3f4b63051848ad0f164b5d092e4297102092a1096ad29841868bddc969d108c950c3f4c90ac3e0442042ed42ed917dc05fa061fa1af11afc8cea06778341c0d520cfb12cc8965918ee1e920924843a043b858a92a181e9108008cab463b018e00cb4865e12aaa95ed4afa049046e5236780d9c0e26071701cd019768f3e52ab82e9c103c8b5a42390b2f879f212003ccc32ad09228dca4373236780da406ce0378837f81c5c07340707092981976a562075723ae90a68048005d38955c0a2897bb42692275d22841001124c945c079f21e6509002557029a02079153484a649110ba7056785ae8200232ad0f8087e44240012411b948d9e06ff038581c5c0734065da2e9c0a6805ae428a2216c2b542b5d215c93984a44a52f129e2529836901b44b70c884517dc0c7e1276893d00920a4d71e7d0bb642fd08cdc0ae4882615d50fff0f4106ea4369094a1222411c43cc4124549ae12424a4a124617dc884608e4047118dd0bb6527a22fb910841001176ca21145f7017e84888a3370369036fc0dd40e0e071b893b449e80491424829431103e081e447f01f0110be2baa0800892647ff8940c103c88de127d8126911f63e1e080089264215023e811fc049a47572128845fc2499498888de024d2437911f60b271d5d0bb746e52373d1b3c0daa03910399d220c2edd0d9c86d446cf036a80e600e47488324a4525781b480dd424c90248a933c248423ed248c2ed9494e0c7e032d21785184c14650d6904004493223fd249c1001124ca4b142c909311265c9334200433685d5c2499103e081e447d15ad86e7a92e91b540608073386548493232ad092284904239023780934895f054d219982e742edd1b948dcf46cf036a80e440e6702f42182432a424992c1c914a176e86ce436a236781b54073007238561832a431ed108c165081942c98b6c41cc8488886080ca90a5b09d30400449321cd11cd6873646cf01b481b540dca03688375c09228490440f211f811bc126a09248524081023168141c052e04fd211b849742edd09228dca46cf01c880e68247b42f42402411360abe022ca21ed0f0424990dd0141a210f0c7744230926436721b451b3c06d206e501ba8092284904238011f824d421fc2c0c28a814760a36028e08845187e86bc46bda33a80cec0d8e036201e9118ee0638032924b903dc428b80a30076a480f0768863b018e520dc5c3c54d423fc40f41245128e437a124c8cab43750376c1c1c0e6b065da29ac174e1074054d25c3c24d42edd1c8c073202f4219510be2329e1b3c1c8a12de116608008ab70239015e510b4207a18d408e60653a12451cce8daa1b9f0a1e429c0a1b86cf0dca8218825bc2444333832d43cd81cfc079c4827238947230c260cb50cea03530afa91be02f7d456e9a2643260313814fc0538053ba22c912c226185db28cdc187e8aeb435e233a80d688d3a176ca3b4460b8183018340c1b079501ff017740bbb0657032bc1ff4861e433801af11af48d7b46bf233a819d6067606778341c0d820d26035401b000d4806c4067d88f4913de05180d6fa166447ba0aeb457528f38158c0ebe47f3220a8105c0aab02dd026e81fae8b270efe88b083b2812d51e1d0430042f88ab51e1c8ebe456d02df8458484100593816087ebc3ded478c0aeb51e60aea8a2e020a845b42b18155c0630064f21949145c19060860085f078723af9455a8ada056303f990820041202de026e80b040f5a47eba14a008940b272275237403d2219c04710a39551d622b1c466e8ab6176ca337061fa1af11af48d7b4675033ac0cec0d56035a0356c0d8805e145ed017b00ae48c9e51ba81044166e1e7a197c066116750bb651a408e2444208bb6519b830fd15d48d7a46bda17e919ec8cdc57548cdcaa9c18810d788d7a46bda33a819d60676035a035b80d48235743cf28de8155c15ca176c8ada020908d7d0c522f7e168c2cba176c859910e708cc4469a235711af08d9c29be06204a2621af1158e4542176c8d8e4364233a80cec0d4606b582ba9158e178646b094df46c7233a81a8c21e315d721e3263f0bb64338018812898931f435e233a80d680ac7055785e185db28cfc468a8670110822ed917b4233715d70bb651a0017850d68906c1ad7061143c5233705638aea8675819d80d8006c4064f26b55107435190d488cea033b036381af6417a176ca24f115b81e581ff60ffe03b128c6129be8d8e4364233a80cec0d46035e035ac0860078945bf08b09164e0fdb518c88aec2f0c184430f41249176c8fff116f08ba80c4086bc46bd235ed0d7c8cea0675819d819dc0d2a035a036380d3006a80359035b80d8006a40350010c00cb4878945bf08b09164e0fdb515d8178515540410020881048160e8bdf42e4289c418be849c04fba2a1914bc27ae458c0bb6517283f6d0c228842164e174c05db21ad0086005e1430920a5916308b6d08608aea176c8620435e235e919d40ceb035a01aa01adc043002f0a1e2516fc22c2459383f6d15540410020902c1d197e2f7e187e8d7b433b01a9115dc40ad28ec86d2023801b440dcc17a040a30ac7455b0c27061308791052c19c045588bb6461fa35ed0cec06a40362019450bf408260ae50bb6512c089850cac1764110822ed9261422a242f61efb85db218810d788d7a46bda1af919d40ceb033b033b80cf40d1a068f0349c0d4c06a9035a034981a7406a8035901a900d8806a00e96815c90ca2865242110333c0c740bde04cf8104044dca271058382be8162ca2764ba9a4ca426428525134f0492426a02299345a0927149f049247ff812802e4412491ffe0a8649f50269c21282263058b22be9160e849c0b910492425408a685db219692e3a8cea035a068980bc2865248a6904785db236390d908cea033b01af01b0c0d6b08f48620853f029fc0a700a770218088350a300bb65111018810d788d7a46bda33a819d60676068381ad00d980688035401ac81adc06a40208020980822041202b922b1c0bc28bdf462701930344ca2290cd3102b48860490824923ffc0ba4092e4250a2e3d161c160a30288611061308845187e86bc46bd235ed19d40ceb033b036380d8006c4032d218c00c70327a176c85e14ba606b4865f063085db21d89082008260209030fd0d788d7a46bda33a819d60676035a01b041b1c06cc0354035b80d8006a402b922b1c158c05e150f384fa817bea0a1459383f6d21208b074587032fc18be865a451581900334c18480c2220a145938fdb8555017287edc12b849741001176e849146e52372d0dcc8d9e036801b480d9c0722036b01c081c1c081e42f422a6922d420fa115e116210d5887210df41df90a321e920ce00a7f02a1086d43c4c21f8116c867c433b01a9043702bae10be176746750341c28b8130544150551445b425bc0862130e0575a35190d488cea033b0552d0cf8414624e230fe124c8bb74655a2df8172e217845e7818900c4a0ffe47b7219c0430e049a507da29a80da40e3f10c9017690b942121447d811f842f21f16124c84b002ea012411fd48dca4b4c036782d160dfe051307c5820021ba10dd48d9e0369037280da204904248a11c82060081e43e2a23fc42443faa42840f1605dba32ad42d8a11c107da1b480df40e3f086f2845c2ed41001124c8cab424d256d40dd086e943752375d1b3c06d00369036a81b94071e037c81cd80920849142ed211c8172c081e509e210b00854214e065da29ac0cd85baa176e8cab4307030784edc267828742ed91b1c86c84675019d80d780d6b21c709265099812690dd08d9e0388a11a8200245cd0f1806700818020791ebc88ff109107b490950847907dc2499176e8c3605d5012c82ee809aa2ec307964338084980b94848611f6047e078da3c9d2d305a2e186c04904a8386e6836901c4908d45b4d14d41eda186c05ca16570a2e0ca3060e060f20c28493283ec093486e846eba36781b54071e039b084202ed41104250c35580d5c6afa40c632ae176ea0f5195709264398283cc86fc2edd19568caa4653a2fec0c480cd60c950400436881b9809208491447d1040862381890653c24990e648e674369036a81c7e0dcf02ed212c024841001124c8bb74655a43790da40dc60373037981cb607320b4001241092288fa0258023ec12bc08eb42ed220e80e3c8e3e46cf01b401bce06f8039a01bd8197689c644d5a8318194e865442f88c6e8655a19080cd409a613bd092645cf0175009640fe7427702b180f6c96044228035a920882c5e0c94329e080088360475a172844bc24991bd686f646cf01b400dd00dcb0383012692cdc1242128e1246094a249a414287a4451d877e82aa1ff985dba32ad4128207d4623818900f108ffe433a0170420568ca743690732849322edd179605e607fda3c3d0ce805c10815a1b480da206e60248212452dc29fe4036f21b811b3c0da7037401c802cce126a124c8cab50078808840be878243f123ed90ce820320819277f428ec86d2023801b980e6417a002482118912bc049a4374236780e3c05da45cb0168019768cd6194f2050433a040250f1287f1439a239ad16fc0d9e0369051d90dbc0dca036885b84248481100f128f5b43f8a2df820649476436907f900da206e60fa01f799019040c90da406d10373080e01dfc8f574a3b2124108e017a02dc320364fa0077e901827f9028ec0b970f0905be02e0878484932808c0f0885be0bd0053102f440462454d212c40934964145cb141982e09f79849322edd178e0bca03cb21e491df6867405bf040c928ec86d2023801b982f40149802482118912bc126a08008bb742cc87db43ff48816020602f1c17940796477da19d00b8210324a3b21b483fc80dc60475a59ec294e574e3fec1dfa158c7e1216ee064616b7092645dba7f8d178c05e403f1219d00b8210324a62051d90da40a9a43730124112be1fe40a4c049a84a38926849327f441eb6867402e0840c929881476436902a690da206e6024825b8512be06de46cf01ba0ad6c1001124c9fc04804a1cd11cd6873646cf01b481b5406de03688375c08c488c64b260112080b47ec1089008c6436f236f91b3c06d006f381cd00dec072805cd832ad3f320cbb44d596568200224993ef285c102de03eac0ffc0ffa07f5a16383f181f960231223192c98044a0fce82a693e401c16124c84b1024d26b64374432ad3a3e10c33df509264655a1b790dc08d9e06d381ba00e680e0f0bb5849a8fc183f6d0aa80ac60f7783dbd09e011760f9096a5822501858118c86de46df27bbc1b3c06d006f381bd882dc2499206494764b3d81b4809349635037301ba109208d9e036f16e182a401e913e768b770819277f42f4806d206e301b981c4e0e2f0faa87d740f040b2f3e9d04004493251d93e808946040b81ea50a5023ae08008816078ba3bed14ac0528047594768200232ad3e800efe452b82958197690d0064302e9c08c4964c05ad210a840f4249928ec849044a307c90b70c1001124c877e42e0840c929881dfd0a3b21b48128c0dc6037201b980e6404904f9201189118c895e0215020d8120e948a11d70cab433310d0855716a58a86857286cf01b380dd0405a08600aab15cd174d0cb506bc46bda33a80cec0d8e0362019690ca48651431407c310a5007a80f8507ac83dd03de918ec689a176c86140ba5a188117bc11500d7906700b5e862087ab21e991eb68b1b062b019c02ec4194a2e700a9a4ab22383d08a80da735c109aa037c01ca8bb0c1c7920446f9614ae17380b1a9e2d8819253103bfa06d2036881bf00dfc070a038601c381c4e0716072301c980e641edb3da70be60a030f160df28562879d4249919568cbb453587b2054d4249919569e4f0f3e832ed199c0a6b054d214883d189ebb0f5fa38f90e4086d006d381c080dc0052c425208c6849321769094c0baa3c630400449322edd195694bb02948126921a006e84374a52cc118c8d9e0368016600db2071a038f01be40bb48b87033607a800b9c975444bf813004ed41001176e85ca044d22058106c041c02d0a189818d605e84b3301fa51f9e07ca03f3045d81f8c8670030a137f8200224991e2e07aa4df281769094c0ba7086801189118c8454040f210702cf8531e08008cab432f017301e2c0b96033306e45198e0b9b054d21ba114cc0d9e04f701b640dbc08c6444d220d8083808370503051d83cc41e3242789e608603015f08bb41e610f488f463cb704d4497406bc833803cdc3cac0f9a07ef1c52862b019490d88867606bd8515c0f34714a09ac1e4c45cb1e308655a32ed3c428a6b02cc82a690a501d9443b203c7c3c183c6a08008bb7461b015180ce4100947352747d0da0097f026002f280df20e5629ad0c6e194f1e301e5d1d8309351e214f16a78a83c845cf10dbc903b3723040045dba30d8102c0bc705e5018280af885cc0ac30bb74655a30d819769e0a053582a6914ac10d00231223192e78964c022a01128178e0bca03c8215840c140ad60af51d29078b1df68493232ad19768a6b05d382a690bb48a56038f243401b3c0462437416f7839a21cd91b3c0daa036f01c781bae40a23a3e10090eca251782f7a1d6d0ea0275d43b989de40ef3077a00fd285be1f8f0b7b05bf87f1864b019c0ef141fc116f63f3e3b728d8646c3a1b1919d40ceb06778341c1a54069a06ab01ab80d6806b8034c03418233c05960eb70742d0a72053c3b950f0645bd878485db276e93b7e05e14cba0770d0c78770a3b8009eb026296dc847b050e863b02b2c0bf88b4e447b18ff8eb59d808eb9a1ad11ad48d6b435b233a819d606760677033fc1a5e0cfe06af036680d900d2e03560766c0cb4859605cf818e40cd285a542d3229bc14bc053102128754447bc14900c500650431e027ac2db8882b13f509264655a40c929881d3f0369032ed0da20a6b0df282a690bb484a605d5043400934973c0374214b11b3c1c062f7a1d404eb6819691b1c86c84675019d81b0c0d6b0eb9a1f6916f63eba176c9d6e0329219450c5445323a562eda1fbc8b7b0fcd0bb64655a32bc199c0cbb4e97074fd2f7a1d40431c82e7c3aa28d8646750341c1a540d56035701ad00d9805960334a1695372e8acb031505e18e96a1ad11ad48d6b435b233a819d606760677034f81b3406850364034b80cd2919e029c9d348e9087e48dc8a2e580dd08f5746cf01b78bd1418e811de06504244a13e850d4742d150c9d16430286e5d08245d7a172c1f6a176c978a43028301c2f0c1cf81d1e874a43a02747c16f6100935771a8d1d8d17bd05bd87ee839a239ad0e6c8d9e0369036a80dbc06d106eb96e7824922a193a1e065a452f014c413d65db60c5016dc4328228384f5c6d6838a48656032f014900c50065246c32361d0d8886c64675033ac0cec0cef0683834781a7606b4069301a601ab60d3f06bd8341835ca1cee461302c6c31041249124c9cc7077fa1d041ecc84d408cf06f99150c8430052d01ec9399407a54225023190dbc86e046cf0369c0dd0073407078402415348a56024d24341129c0b760497214c90f6888d6047b048986138261826e413504ddc2ed9176e8c3f461da1638183e0c270330818400bc28bee0e32872d40f040efb078323bf938be3c1e233c1be645432296839041ca00e4ca40250e688e6b439b236780da40daa036f01b441bae08c64de625b9d08943c5e08008bb742a8815481f5e8fb645bd94c785dba30d839169b5d4e4021b48178e079043c921c380e4c060a055b82dec2be41e441f8c8f5643f522dec298817a2454d22958bd04236c082413fa176e9b5d436901b441c8c175442f421b791b7c86e046cf01b401b4e0e1f038101c401c1e0afb054d2719c0b0a85ca05538157022863f1e089404490a590bb7439f03a381d1e874943a026d75089406d20463239180dbc8dbe42f4236780da0055c070f81c40870432ad319218f60de526f7c379c9c47058d832ed38248cce26891bce458d8704919d40d07035a036380d981ae7432d2361d0d888ceb033b01a200d640d77069f835ec187684020e18217303a4c1249176c9b8c48cf070801854862a05ed86e5c150c8a470497217480cd2978f431d09eb824923ffc148c0a86452f06e5d0a6209eb062b024b9171e08d60250a13684fbc34f81aec06bc06c3030ed0ca486514315030a9148c0e7e020101249176c9b8c4df6019691b1e86c84364a1b2931da0ceb033b033b819de06aa06b5835381a1c05e1457d046780bf40a864ba22256c095816322f14866806b5a2a190cec0685233d046c262f071e4390236781b4e06e8037016e7849321cd11cd6873646cf01b481b5406de03688375c08c488c644550126908921bcc458d85d302ec46b9e0f2207d92dcf0eff43a083b3c37421bb8462b018a81ece9bbf467501af0dddc2ed90d6805e14938830fd163605ca1ecd0cab4329236190d888cea033b0341c1b1c0d3f06bd846780cb48cce0dcb832ed187e8a86439a22c6c148c0d9e07b32478c3d2c6e7918ac0b961ecf06524362219d81af60c3f458d817307b34124914de0a5e02989b30831c818e87c34249919568b9b033305ce024d41e081df60eff4655a6ddd19d40d8e0d73a6dbd0cb486c44667019d81af60c3b4309018441dfc8f07422506d8046341af01b0c0c3f4329231580f088b1b02e50f0785db232ad0d680d8e02f0a196924e20cce061fa2c6c1e0e9b5d436901b442ea886de46cf01cd0971c36fc2df48449118d11a80da486d540efc8ecb365b049245db210e810ec1b394675036180ca4862a09690178523f44c6a0a4806280329236191b0e86c44675033ac0cec0d07069501a601a7e1ae5073f06cd43bf4349c1b1c065a429804e8824924678150c8a5b052f827ac125c88d613f50bb64d8ba17700c5411b20329246781b0c86c44675019d81b1c0d3f06bd8196918768530099202a1923e48a47022913218d7d019490ca29ae7462b033a81a1e0d3e0358835d80d780c3f461da3ffc16360c2a45c78291835fc065a4365233bc1a1c119e0bcf936f8298018e0150c91b2233d0d8646c3a1b1119d40ceb033b0341c1b1c0d77069f835ec233c065a461fa30ed0a600b1b05432291861541ad01b1c630209248464023309fa832925bb04fd41b8023143fe90a306b520d888676068b034fcd64c36780e34173a0e448d9e0e4b05180ca30bb6430603fe91fbc87e643380303818ac4b6a176c86b4026285e1824923ffc147e04940495012e0b0cc12490a4027ae0c5013fa0924894f24e90596169d18ef479b9ab88bd297a2839005da8a23975485db268ac0ca48d8646c3a1b110d8c8cea0675819d819de067a0683834781a5406a60354835581acc06b406c701b300d10069806ad81ac81adc0d77069f835ec1a0c1a92474d83bb81776145748cf013c0cba46a0835141a8d04f585e2cc00c124908c8046509130a7a0d42a66700ed4851a0ed109eb08cf213f0d1542ed91d961a4342ee02fdc0998099a0d35830ed187e9a76473f119e8249239f834ae84110244a142411de0a864497219880a4a626a09e40540029e039f809248fff0d2ba1044091288ef047b024b9114c179f4d2c01969174c06610a2a8c3a832b1a53824924c5d122c846a25b1049247ff81044104c04894477823d8125c88a6059705e7d166e0b8f458d830e915fe162a176c85e14d1f213c00a8065d21cfc119e0cba2296c27ee882605432104417be84894308046a4142c065a48fd241150b0c19a60c2426ea13d4286a32f4688e1d0c851a0e8505da42ea159f85db21ad01b1c5e5633ba0e7e0c00a3b2c0f420bb64d0aa46791a0e8cea06c30194517ec063a2f390bb64d0122fd8142c063a0d06246a02812841109130bb64cab231380bd8065a49212363d08420ceb068d899e8328a36191b0e86c44363233a819d6067606778341c1a54069a06ab036381ab606c0069f835ec1a0c09ea0cf5a29783026196a09248a86450d2198011de08f6049722cb8127604a0048ba20980b3411f70c61049245db218a00c5407a10c7b0666c336c19be45fb0466c234e065146c321b1131fe8cea033b036380d980d3f032d214c0150c86694523827d80912846504ab8100449742ed90bc28d6a46758346c099c899f4210939f85db214e814f4199c0cd2233a81b0c065145fb017851ad48d6b4675819d81a36068504cfa10108cf412491a0e0d1a08cf210e810ec0404098c899b8cc10492824922ed931da065a452f018e80ca28d8646c3a1b1119d40ceb033b0341c0d680d2606bb834fc1af605e14939a30fd32f60a864cc02119008cc27de0924919e421c821d8136e626a148c626a09e00540029c814f01d9607a132db0d864363233a819de0d1a0683063e04cf41249329886280627032fc1cfc18014cab019451b0c8d874363233a819d60cef0683834a80d3406880683027a8143488ef30790bb645fb028580bc286b446b5233a819d60cff068d993c8c8d039f830028bb64c9d019691b1c8d8f4675033ac19fe0d86068d8194517ec0a1604cf2108448b41249176c863a0328a36191b0e86c64675033ac19de0d07068d034a80d340d5606ad81b001a0c09ea050d223bc08f208f6049722679165c046a02ee018c1122e882605c3859a8c7b064340cb4990e431d019450d8c8cef068305e41141e04fa09131905176d0bb646c7a63b419d618ff068d8194517ec133a31fe06514bc522fd81ad495e9099d0d864363233a819de0d1a06830266d08420424122d0d2f434c233a819d606b406c70361cc6043b2c1cfc6392176c8d8e4364233a80cec0d8606b5819492ef419460f4218874c4c03cdc31a6919e4683a1a151a1c97b20675019d819de16f106c3035ac0d946302319a065246c3233a81a5409eb2f1706280315062fd13d68d2a434b234b919d406760677036180d9006b60bc5065a8249262b00ca28d864363233a819de0d0706c701b301a0c065a4bca229bc148e09f60334a24b912ae1226176c98a7431c01785314a1ad20cb48d8e4675034bc1aec06bc06bf84be413ee853c091ea2918187e8b1b185510810dd10504079b85ff42de217850b87019691b1c86ca4675033bc1b0c0d0e032921945233c0c77307718120c00a3cdc30c6065246c32361d0d8886c64675033ac0cec0cef068381ad01b1c17784344035ec1a0c119e0c37a29bc149c5c4e176c9869463b818e80bc297820cb51624429c829780cb4979f43308c3b8c28819452c488d8646c3a1b1914de053a052f033a819d60cef06c705de10d100d06032d232fcbcfc1249176c863c063b818e82f38119e0c1d819690cc00cbf0627017850d688d6a4675033ac19fe0d0f069b057d82f3e24ba09248bb646c72363d0d908cea0675819d819fe06bc069b035ac2bec05e14497217b00c5209360c0ba13c009e204f20797a3cb91e7c879c078b01e790ea885ba02350245d085c0430079d21650bedc18810f3c8b1b02e50f3b865f0c3b84f5234a90d2c8d2e4675019d819dc0d86036401ad80ca486514c01819690c746006189c17ff03cca14683cc42ed918ee5072092497b208cf05fb109f204f8052381949125c8d864363233a819de0d2a0683027ad11de1226092497d04bec218e82f708a5e0328a33a81b0e869a0675814390d1008ef049725d2511ac5f6a2f405e8a08200b8709430f7f04f5a34a91a5c8cea0677036180d6c5e2a2f8e09eb469521a5919d4067606c301b2025c8194a2f708cea06c7019690c50065246c3a33ac0d30046c09fd05ba05bb0fc78655a1cd01cdc5cae19fe0d8603292194509f4050809130d074342a343919d406760677836180d2c06ca03292194513d686282e210b972f41162c42ea134a8815a4b5cb9e42e58868411a809428410122f0bb64342a34390cec0cef06b581b2822fe17860ca28d87467581a6008d827de176c863802f0a18a808d85bba176c86524328a18a80c70178614bc063a081d17138249231380c2006524996a4dfd093c0826262f062a063b85e182492341c0d3415f6125d0cab4707039ac2e3c2a6a0df80700027b051284fba2358497432ed0a6c2a6a21be1c162e98341e0d7830fe0cc40660260f06680328a453461fc13b909d886000c33049249b30245912ac24ba0d402a1a124c90f3024d229a821d059d22ea010021a4e0d8e2db30d8e0cb50462446321150a1f43639263030fe0c4093e809b9049246c324c5d19d408d62b6f065a46c72363d19d40ceb069f01a780a642a1a080084624b260115040f429a811540a9a4b3804628683a343919d40cef06c301b280ca486514627972a866d8cbb831c865a8655a37290dcc8d9e036901bb00e680e0e04b3a2a6917540a57197706bc06c301881197c194a1cd6402a124c86ce46cf01c14094c2a6a0d340d8e0286218e832d41298493418f02d168d86467501a681b1c16010a190a6b153504004655a16f02c58081e446f012451b94904f45cd83678174e53de124c8dbf037514d58455049a820021b440dcc081e4238848e831405b712dd8194a0ca489fb46c3a33ac34c410010858042a13bd0400449321189118c84540455146d820021189118c842a041b081e828c018a00a4813f220f0196a0894231a080084904248a23e880c424991956895f029b012411b948d9e039a02e5865dc515d2d663f7a2d8430fe14fc0538022ca33d919d44c661af696bd433b018e4a3bc2f982f441af11af68cea033b036380d88114b0cb50da71bed16a70801169b1b1d0d7b433b01a90b4cc124921000c3f4497251701afc843e0677833ec22cc39a92d4639ae158c1689239106d00369037680da2081e447d022ac4b3c1ad119d40d46042f955386c321b110d8a8cea033b033b80d680d8e06bd81a9410be55ae1b0c917a0d890a2e031e06518a340d7b8200211890dbc8d9e036701bb0103c88fa12cf107b0637109a875b216c875d4599856b4249921bc86d20373012410960095f02ed22a690e428daa0e110e0f46d386e084af8a9a83d2214603cc42edd0af8966602f805e8825805da85dba15e50bfc15f22c8610021f8e85b00fc90926439a21cd91b3c0daa06e50375c093488de05d70491849322edd19568c36065b01294173404e144e3a2fa861742238463410010b8004914248217691076090742d50579841b020e8270c32ad0dd086e946cf01b400e0a071e038202a690bb48cda14dd04f41e5d0926436721b451b3c06d2036f01ba8118c8448093509264655a1b45269486d205d381ba81cd6402e0ca28d864675034a80d3409ea0a19117608ac0f3a827a07548757a13d07a7c1249147c0fab43380a86847b018f0122c94520ca30cef0d8d0b5f1e7d09ee0a010dca43732373d1b3c06d206d501c880e680e3f0733958a8a9691588221018504ddc297832d438690e1c8e1e46cf01b481b4e0722039a038fc1ccc562a11de052e142f0bb642f50c3e85db217e44cf433d919f48cea0677036380d4014df150d0ceb1a3706b44675033d810fe22da0e0a8e0e4384236780da40daa039101cd00e6407212b150bb7436a256b11b54060903040391c2f441001124c8bb74655a25f809820efb42e0853d8093486e84374a375d1b3c06d006d5037281bf4071e06e381cd80920850142ed2241d18cc52a2150c8525125d0d07125d04ca0a010926436721b451b3c06d206e501ba809228947093506ce4368a4d291b3c06d20398039aca40417043bf456841d5489e61d5709e7027a07a5824d22e9c805455e03aa4437c6e542ed90f328ecb03c503d180f420f3703cf23cf90a2c05e14abfa12d80d68957f46750235ca25c2edd16fe05da4a40218200c1217a20c6817a20b8204710923058e1e7508da122f0492435a235ad19d40676067f81a14aaec279c797c1ad11ad68cea033b01af00d90104509f9908f85db2183061f42368155c5362176c952d0a6f82bad15d4862045ed152e854d21c151c1e8d9e06d3851c40dc0231a125c919e023c0916867fa453ca96c3ffc10fe082a04138172459d42ab8575c25bc2a968cea067b03518116c882a15d70492468383638125c94df0aa1233ed19de0d7e187f049248a3a22d90954082a041382bad22ea122219ec8cfb4a89a33a819de0c2706c7035f8846c2ed915d68aea42ab02b282f0c2ed90c0c06040bc3087e116d0492435a235ad19d40676067f81a14125c919e0218011e0244412492100061e4497246780d788a5f02e80114808f053260d1212ba19ec8cfb4675033bc1b1c0d7e29f314df49390d4686750d07844f845a82f42441032a42cad0da41c4a2630341e176e8cab464381914197685e84735a1b487234227c49742c6c163c3ade29be18820da439ae0e6832ee1df688df0248a53ad20e4372e0b820b7f1e0d0d9e0e130d2706c70405c32d41001176e897e026085008493232ad093484b205d501181197685cc11350cde20db0cea0d990926424d21ba50da00dba115d0aeb48ba8917830c89da824d222a8231412491b1c86ca4675033bc1a1e0d0e04972467811ae1286095c8cea0d13103242bca1b4838741c151c1e870846cf0369c1b5406e8037001c8481442499125e08aa023121b8121a08da728f50e0f15350cab43742375d1b3c0daa038281c780e6c0a9a42ed214a8174e32ee124c85c10a4c05235186c0dca46e72373d209e8d9e06d3836a80e680e4e0733948e861b01ba11bae8d9e06d501c780e4a0730039b01769182c520209228490446f94698a4282a692832851006330ca78655a14a813fe0cbb46438ca78655a32a90ca88cc7066b0cbb8250892e8707814a854d419d80d8819460922910c20650d8e426f233a834941001124c86ce037402079088c126a157e20fa0c52178611f6126a0cec06a40ae50d7a0c4113180c410bdf46b7233ac1af430ee27b42eda086c3cea0b800b7e1f8f049244b7025ac4974413c24844bdc27442ed90c1830ee0b188b1b15f512f9122f06c646778d0685cb849a83150261c996c33a86a344398310433fc48bc2dec0abc15e6207a361a173444ee080087344735a36780da406de036882319111e207a0924940a429d050402860880f021d021d81d36131946750361898dc420865dc46791a0e86854687233a80cec0cef035e036181ad606ca0328a194923ee0bb6461da1830197c065a431c03cdc2f0c17690ba8126a124c8cab4533814d009348cbb46eba36a839b4367839a42ed912f604be073d8467921161a12100c0bb6440384fe8080213f7460d830ed0d788d7b4675019d80d020916448ba11a89d242ed90c180e7e08d402459122e846a27e50c270cb513b849eb84f9c104e082b092183478134e84de461da40f069341249176c8a6f097684b6c24e6092e49a6012a811de0478020b04d0c0bc28c3b498c06b4899204f310cc404d908d4a347919d4069c06c30293d13ec194a09248bb649b784ed119d40d07068f0349c0d6806cc04972269d0bc28a5f02550255c184e04e9432d22fd8334c4e95275e136f09d3034f81b0c0a864329214c08c842ed90cc413a44675035fc1b0c065244fb017b08fec33a89d24490c09248d070693824b914be494e176c8405020304e3d0c180caf061da1af11af68cea033b01b040d0206c4048b24bf8328c2ed90bc291a8035a235a9122c8cea06758109008f404790423036180d2806c2080b92fd8329236191b0e8cea0675836381b2e0cc60cb50dfa46fda36780da006e8039a01c1820ae4b5a09248d8e4365233a819de0d3e0687024b914be2a1a19fe0d7f048ba235c11ac18c209248d7b46bf219d819de0681067d8245d127422da150c8cee0d410bb6454f02a7c1f5c859403aca1140187e903f0b1504f6144d040404771321836721b451b3c06d2038f039ac824c49c832d44cd5189c13300328a4ce5187686bc4675034681a4e47e60cb4864146c7a33ac36141949265a86c64415833bc98ec1b110cec0d7b23ef065245efa361d19d635ba0924892a052f8114823f2196a176c85ec030912eb8249246c849742bad21ca18821a0c245e19d61aa225a447ca2112196a1a4e13a219d41af21b0c86c64675033bc1a0e0d06261f119b08d38467848bc10581054091748a108b685db217b817b4065248a686208575a1a910cec0d7b187f0d9f43680dc78368881e823c92fc83208651823d0641835a233a867fc236808d818c2108e273a0a600c3b435e21af919d40cee068381a80233c2a1a0cc0052603292269d1b0c8cea1a3d049a454d242ac374418a032d4173065dc249909e8044a046321b791b3c06e820b112431a0f0c3b48a686528477892e836906d188048a9a8403049a41cfc4b1a176c8651432922fd80c7009cf4693a1a5119d40ceb091ea363c8c8410c0962419a432d42ed9255c12bd0929218840ef412b70ca5049245db217782562846408d4048a86c321b1919d40cef068383418957c466c234e119e122d049245db2119425141252494424a7519d40cff06a3036180ca285fa08cd815d1233c0416122f0d0706c701b30233c11a7048ba464d092486c4433b034fc08d4092e44ab0255c150c8662032d218e0334c2ed90c424772092492524939a48f519d40d0708cf030ed234e0d7b435f2245d0cec0cee036201a8008d4065244972198012ac2a1a24e230ee19d4363a0d788d7b4675019d81b1c06c4032d218e0328c1249176c860c060d83a6c1ddc0f6b461da1af11af68cea033b0341c1a4e0681021804678122c89174235024b912ac04aa09d111fc03a083b3c2428924b23b904780235092e85db231380bd805ee05ef018a80860123c24850cea247b123d46750341c233c1182122d06bc1877122d0918048dd19d40d46230d0492468384678125c89560543246d469fc12d808d41182122f0492453d048911276093e048ba20bd0d008ceb0cf3122202c70620835e235e91af68cea0675819d81a3c0d26069d01a0409a80a4f448ba209c4dd41249176c85e1435a235ad19d40676067f834f81afe0d86034281949233c0430048b2245d08d4092e44ab02a190cc009f6046d063088d9046a08fb414c08f9413a50c74267e23062eda092491ce421d021d88f042ed909d08d27434a233a819d606bc06c3035a88c2c19490bd81786176c85ec06270475032d411280dbc231a0892126a176c91cf02f0a47682396194a0c7219a6176c85ec0627047500cb491cd1b1d0530061da13a10d788cea1a4f11cd0d690402238f0cea035e11c88362219d81af6058e187f0bb648cf010c0122e91b3467501ad00bc291bb4362a33b80d4a46aa176c865242f6017b818768d7b433b01a908c3435188d542ed91a0e86854675019d80d780d8606b59185820b1186826c89a788c7a33fd0d028d064675019d819de0d8e06bd81b188ca41249096c096a125d0d074687233a819de06bc06c301b28187686514329218e0197c196a176c8cff48a822ed91a0c91824677817b00d8c194a0b1c2bae0ca485e142f60c3b8340a19d81af630ee189c196a0cec35ae150c8681433b0d3f8675019d81b1c0d7b20ef11681e750682467706a583a881ff81f560ffa077d01fa50ec491621edf0c4f198d04c90264052c860707a482980a8682e304a1827907548278013c8755c16448ac41001176e8cab461b010780b0a8bea0665826fc617c419020d08cf6467da33a819de0d8e06bf107782f0a33a835a414c032d44384362431d82f0c313c32942edd0af885f021c1096f02188164422d4315811b62cea0d0286760cf90b3a489e0d8786750d868675069a86758d5b82e610d085cd01001124c90c144f3844b508640434040f21b45221606d20375049a849324480209e05da424821c790e408d9e06d381ba00dc0049a44af04608200224992224049a437421ba51b3c06d0036f037281b7404604248210a845742499096404b00230212411b7e86d20dcd0cab436721b451b3c06d2038f039ac854c2edd17f60bfa19b710300248a27b80a0223ae080085da438f21c811b3c0da7037601b8012ce884f08c50cab43742375d1b3c0daa038281c780e6c0a9a42ed21730859c1730859419d03d242ba91af686760d4905e143088620833b0d7b857d8585881d849a8493232ad0dd40e0e071f839ac093485da44b302ea81534866619770e0e153510c3153509264655a1b790dc08d9e06d381ba00e680720024d232ed1754176a134e13a214d632ee17341f66124c8cab4855017690b9810b2024d21ba11bae8d9e06d501c140e6c0a9a466d0cbb8493232ad17540966065da2a690e688d9e0e0b10a6124d05da42e602ea865dc1c790e40872146cf0369c1b5406e8037001c200934846142588a9a85dba39180e6405e84653a2fec65541590133e273a14b6051614350aaa0b051045083686208822865a8220892e867581a504e7435ad0cec1b22124c8cab437401bb00e6841da0e688d9e0e3d0bb64683a419119d4060c20430bb742f802f9c655414c04e744114838c12691976847e029b096783680dfb85db21879187e860c066f865a8675019d80d7806c820bd0492442f8414420a624ba1a0e8d0e4675033bc0d7806ca08228196919be30fe1356271e0924879a125d0b9a09350926425d025dc24d41ba024d425ac113c116a12dc043e116d0dca4373236780da40734071f840242ed4319c2f44337c0c20188219bc30fe19d61aaa09208491447f811c840f41af119d41aa619d41aba19d635ea1b3c1ba219d40d860ca30d9e036901b380dcc081e447f8490873584024815c10010da206e6040f223f8248436fc0dd40e3f046321189124c85da42590129424d4367836741af030f4149014562a1a080086d1037301241092288fe0238881e829804e9824d2229c40f42499195686ea0707039ac20120a9a4535029ac09348b9b1977100119570400436881bf00dfc081e44f7011c4280419c819ce32ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21246 25341 == neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21246 25341 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b1 : f 1 = true) (b2 : f 2 = true) (b20 : f 20 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 5, 40, 65, 79, 90, 110, 113, 123, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 1 ||| neg 2 ||| pos 20 ||| neg 32 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 5/2=2 by decide, show 5%2=1 by decide] at ek; simp [b2] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (1, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 1 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b2 b20 b32 b39 b45 b55 b56 b61 b84 b96 b103 b110

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))))) (.fork (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299813)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 65425170161703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 135802505322675) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55530236715013))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 134704738771141)) (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907527) (leaf 65426780905495))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 122610110882003) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804116066455)) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 105785658228184424664186910)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 70926084186193))))) (.fork (.fork (.fork (leaf 62129722499121) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4473289)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4407799) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 117657408552976) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x8008fff2cb78100109188fff2ef4a1030118c0926038e03a6c1d560758075f01d851d8e07662e7421408140c07506e9f418787ff977910f7807c545abd87287ff81688bbc08780aef10fff2eeea1caac00c3ffcbbae875903b122d5cb9d23ada1ffe5db8472f83e980fa807f047f303f9c1fd607f62e7721408140c0a07028282ad80ab007a24797a1d19096c5dbd03d722998ba565ce51f7f5b056ba395d0cae2858761fdf0fff2ed9a3eadaffa8af6594f5cfa170303ffcbaa607f807fb01cc80f8c0faa07ff976240fc0dda12ecea1408b2748c67065b5b0d87ff814d00a6459f91fef0fff05ad83fdd196c5d9045030281c0a0a5d8f07a321e611d1cd99659370fffb6c90fff0503014141e8c8e8e6be8cd2d87ff82bd8aec285342eab95d601e8c8a062e19373d017d42d75474721ab91abe86b1465f8331819940cea033d01990bad8896a2696a1dd10db4d7ac06cb56b68637a3ffcae8e0b5e03ba24958af58121403dc359b498ced41a07af236580c4a53ce071390fa40c6cdc8a062f2f1687ff814080a145cf41d1d5d4647bd81f68b9d0850205030281c0a0a0741425b09d5915ec4a5b1f3d5d3b4393039b8b9d08502050301c896aced747057b15d0eb9c431bdba328538029c81f201f2e5ce8428101414156c055803a0212d8ba3c076e6e94d7d4accb15fc17a955d1c15ec574328c635c501f348bea03d4a19780a685c65159d05b102d803e691efe85fab10d0b5a2e8aa2bd80b5973f6ba1e5ce847e3a1dd916be5bd01ffd050205030281c0a0a0b5703f083f1c1e7c8f2b474336219096c0bea28bdb5d310a640f6b462d501baba183ff8af2973a21ffe0fae03fcb1b41ae8605ac1ff75747057b15d0c165651a84507573887ff81cc40ec007f043fb5ce8aba1d93bae71a3e98b60ad74302d60fef82003737910340e9a078ddc1785cb3736117540b5707e335d0e41841001b9a28409040b17348b7a8395aae872e3a172cdccc45d396c05ae87216218ded7472e4ea14e00a720eab07bd81ef8b8648bea2e50a1200b94ed74316baa3e690d5c8d5f4358a14d00cbc0cbf06630332819d4067a03320495824285ca8425b014280b440ace6bd4950687b3d61d43a043dfdb3128b5f065b02fd80a616b0e0edcdc9e02d80f7faba1c92daba39722115ec5c892e4aa2b3cb89685faafe55c326ba18b5d51abe8cc606c30b48075f805ac2bcc8168abd7d7174637d5d4a0c0c10010918dc6f42060231c08c80807040701d69b864dc7c02d80e97ae3d214c20c141370b8ea8cbf03570eaea0c0c333c19d405a221052121912be10daafa60b5707cd81688a3028480026e17199196d6026b89b60261bd486f646f72363c1b2c06cc070781b929e4415380c8c8c4705cbb4f380c6c8524062f829180a4a04e046e32363c0de00e0f1645cb9f8633814c2d62c3e6d0b5807dc465b16f11b7400a5a0297029581dbc87b443d5225acb8748acb080335490713d70e0b6301d06ae8e04590595952ad141c59881e770fff2ba396008b7865c1c4463038dc0e9c0762473b22d5c1d6cd9772ba182cacae78076842d881d3112be08672bf3d39087ff970451d340789478b95d100f028b5f02d803c7db7a01da6172e8fff2e02a17700e680ec703fca1d21b80c07e26ba1d87a857b535d87ff96fb01fec073203b081f181f5607f0074735d1c0b445bf12c9bb5d85aed48b2b169035a751b0c90f021db0af605ad83ffc1fee8cb6b6c90400424636f6d118e0464039d36f7c1d9e8cb62ba935d1c0b4405b0a2d70c6702d102d7cb0221d6a0b445bcf4737146190e34d886459582d7c0b600738471d232dad8556ee515ec57432cab36219b118855c07ff22cac0b6257e70eed0cb6b67304592ddc232d8b77cd655a6cf0fff2ddd964e03f056ee5b65e1e0616af64de08008fff2dd52205c118c0ebe03b0b6eac0eb485b02dab23a5d0a6106060b454b661ffe5b9f471b81d380ec4db8a075b216c00e98d7f342985b398637a3ffcb71e8645078b81fe5b72607e26dab364fd0a6005ae1dd70af62ba1954e1afeeebfa1ffe5b84478701fc1b7108af602d1553887dfb6c2d16be5b0ab27b0fff2dab22958b6f487896ba201e050b60076942985653adb6a12d8b6e2db73072b216c0971e38ea15ec4b980e590b572c9bb5d0c0b45655a1ffe0ff6039901f181f56576a457b16d8d18ce5b0ab3090fff07fba16c80ee88a5e052d814b01ebc87b84285165c8b3d857eeb28b0fff2da516cfd1d340789478b95d100f02db3842d80319cb6141da608008fff020481cc90e685b38463395d0cb614575542d80e3a87ff81688b2d6db2b6d9ca2d5c3b0c319ed94c3ffcb65cdb3343c701f6ad9655fc8b6605655b0e95b2c45af8f1f83c483ea80b4565ae18ce575207ff96c59159e075907bd83e981f548fae03ed14d5108b204b613aa22bd8a69e5b17076f2142a96ec120296d55d0ca6ba0fff2d8803ad8b6181f821ffe0b5703b116c2acc356c2a8c0d660c7dfc3ffc090005302d8221fc116ae3efe1ffe5b0043fc22d5c3f0c3ffca5d20fff2ba396b1c1fec073203e303eac0fc084dc2cbc22fbc757486ae46afa1ac10d628cbf06630331c19940cd6067501a280d2406980362819e80d100d8603488199024ac5ad348e703a390b44050a2d6a229980a640f5e6d0e87b8acf65a5caba396b410b4559b61ffe0f5e453316b2cb3283a3a0a1457ee2cf60168ad05c13706ace5ac36cf68fc7aba381688b4188d5f4663019e824ac5ab52d5622b1c159404b62c1ea1d0acf655d1c0b445a0c435721ac50b4c0cbf066516691d5c55f50afa6574702d1165b1b4188bea05f595f2c0d5c8d5e46afa1ac10d628cbf033083318198e0cca067501a280d240698036281a081a36067a0344036180d220664092b16a20b512850ab4e35a73b50f053258835a5c07b5a3d5db4bada742d3c03cf9135404e046e32363c1bb406f00286018a2382c31b9ae8e51c62baf5759a95d84008533169c016af60f6b4b80f6b6d3103cf9b4ce8d96036501b900e1345c6ae8e0e270803151b8a8243cae9b1889aa2b871406015355fe2ae9f406e1ffe5a5013aa95d1cb4188d5f4663019e824ac0b5707ff966b0747431b91ffe5747022c968344eac596c6d0622fac17de06ae46af2357d0d6086b1465f81984198c0cc706650335819d4068a034901a600d8a0682068d819e80d100d8603488199024ac0b5707af359b5b43a07b8694fa36581b4c2c9b07a334718aebc04e20320a8af45dd88a969f5904004246231b9ae8e57c842a902a3c0a9205481d54a27180c82892b44150188474e95d22afdd682e757565b21ffe5a0845ab8faaacb622fa8757486ae46af2357d197e0661066301a281a360d862cfb82d5c1ffe07b8462d5180a94fa36581b4c0b57164d83ffc1e8cd9ee2bfd8798acd057f687ffd97587ff812b0b2ea0fff2cf322d5c3f843ffc0b4457f10200212311ffe57472ce821030118e0464049301d8584160e976cba012d816be0752439d23b3d14b74f461ffe59cd45ab87c587ff82d5c0e640faa03ba36684b36a07b84296166e41ebc8b5b07fbb65b1b35857c8474722a3c9a5ad7d11e8d0fff2bf7134b4b35a3a3a1ffe529f46cb01b689a5a0e8e6cd6a14c2c9c564e9ae8e596c5d5d346010d5c86b1465f8332819b60cea03325363865b593a85cba36391b348d8f06cd837180e1404e142702263a37fc1b45af98eb9eae8e3aba435721ac5197e0cca066d833a80cc8536305abd18085af8f9aacc0a2bd81ffe518102d7077487ff95ff03f841001b2fc881aae8b59702cbba3b791f36c2202ba3d1ab82d1596caba384656c9bc2d5c7fb42b28afdc428a1596533887d3072ab005081a03c4b5d1141cc14c2c98c3ffcae8e5946457b16530b2b488c603b121da1aa700e764595846540b62074c44af8219eb65c3ffcb2ac87616a9c581187ff95de4b29c07f907fb01f181f5607f0aed5588642d60ffe820023ffc08120e370399239bac41d64eac9bd4a7d1b2c0da61bf8a36395a3d1c621ffe44350ff30fff28e487f082d6076887ff82d5c16b63fde1ffe07e043f103efc1d6c0fc7b0e90c67065b15d0cb2568b5707e3d88687ff95d1c1fec07c607d595da9b1e60e8e4285163c1b1c606ae46af2357d197e06610663033fc0d140698035b035ec1a36067a06c3018d124ac5180463723ffcae8e0c5a20e8018a80f70b5d307af21905a53ed7ee2c4401924191e062006cb02ae90c348da606e701ba8593637f1427203d19b13689eaad15574704af94d6e8c055d1c08b2050a2c71963910d6c8d6f465f833181afc063462835180ac6bd18087ff95d1c158e4d2d436d35fb81b2c0f5e438491124a04c4d8c1e8d0b9647ff95d1cb17e86c1465f81a980d740d7b062d018d1757c07b85aa7106156ba6529f462323658177c0da6030d2b26c4d463d1a1ffe589046bda1af9197e0661068d03458b16a8532b1630fff2c5823658a53e0c5a0f710fff2ba3836980db40dce03750b26c1e8c84e4281203d796fe28d8e46cd3626d1b1e0d9b02a081c280f30d0265a390fff2ba3836391b348d8f06cd837180e14502618968b4703cc431b9ae8e06345aa71413873b01d281d2c8b5fb10d0e276bf60714ac4181f881f7f61d2ae8655382c3f146340e8d61d20a0a0b2b28c3161e5b0eaebfab0e88fef6c3a816c4773c1202c01c1688b0de8f7e6ba1816b03e6560ed0a040a060503814100a0a0ab6055b82a9c0ab0585c2c2e961801efe07e1b0b750132c0d01d02c2dd4ba03e754b643ad416b00800d7472c1ea12d8a0260782072b03cf90fc8d57168b6012000b4c3ab86c20b408d14cc05321bdea3d5d1ed6d02860e8211e0084340c694b604562386031687b5c3a19ae863a5ab042075a03e703dfc0f0407e1072b160950900582d0743212d80b5852dbaf7b574704af81698757085ac2bdea32d80a614d6eae8e2d402bdea32daab8d5d1cae86581947339606908b20b2ba1df50131d1f04004246354e0b022580b421c12341aee61c6a0800848c6ba38231c08c85757919d57792c03816b01f355ef6ae96874242d883b7d12bf5dc21ffe0e666bff02d5c72bd5d0e56d416b2ba5c16c0773d5d1c6fe290515a390d96a8f90b478ccb040146d301b69d7cc2d7c3b4416b03ee42d5c3e343669a6cd473e0db48db646cb01b300e122f6e681341e8aba382aa8155e055a16902b85c0d8286c246c321b11197e066106630332819ac0cea066d0198819ef5e4216ae3dfe1ffe2ca71f5706da46cb01b280e1250269b174183a04d57be462d01699d5c431b9ae8e3aba43572357d197e0cc6034c036182096bc8216ae1f92ae8e07e46bcc95ebd5a408d864663019881abe2d752a9c03a59165610eda23d57a7074b2142ab8855d1c24ac12142ba3814b2ba155d1c08b20b2b16bc03d39aeccd76405ab03f79ae102c4229fb83cdd0a0d5d5a0958096b025b03bb9aee03a5aae8e0502050315ce07a755e0c239c0400424635d1ca78e51e4045da22e9a4bcd76f048d024deb84c10010918d74729af04738117688ba692f224dc21390f821ffe078a42d601e41ae860b570f050b2b2956b4aca8c342caebadc10010918d747084f0225e20243ffcae8e07e069e2d761aba183bb9ae8e0e964595d3ee87ff81f81ae863fdeae8e0a7b0310b96e843395d1e94341389776d5d1eb7ed5b1439d55d1eb9c41001102c57431cad0400420615d0c3ad55d1c0b48450709113ae759370acf03e735d0c7dd4235a89041d780f0d4aa20f02d655457b5652820021231a558890f4475823ba1aec1414a310ad75695806b187ff95c7514ac0a67029a02998a0548ecf039c01ff81ff40ff743d935c941d2c850505958219c12bf49fa08b2572202d15714892b219e9198c0d5f16bad36787ff95bf41d9e073807fd03fddae180e96425b5710a809ab5d50d62c22a880507ea62aa4a59880333634713c1414165653ee75f554c008a50678433d233dd197e0cc60665034fc0d6c066206af81b1173943ffcad8e84ac055f815880b5807f803fd01cc80ec256cd07472141416560fce6b7581dd1a35b4e6210ce05a207ff95a71ad3ad6a0052d8b5d50f708f5e6b5c21ab91abe86b144d503658197e0cc6066501ba80dd80e27066d819e80cc852ad445db10400f3084c5a4ad51ac578ecd2da86a14119a3ca2dada3ad569902d656c28240105fd5b5d528e1ffe07f803fd01cc80ec20e8e428282caca35e51adad6b0fff2b501319c3dc43ffc0dec56a742d115aa110ce095f2b5015a710f708a5b07af2150695b43ffe9b9c3ffc159c8a9a03dc216881ffe537344338257c0a595a72a23d4f16a1a8504656d6d3c587ff81164a3588d96036d01bd81c4e43e902d601fe00ff4073203b082d78ad001dd218dc8c6f47ff829dc0a820a8603cc21919140e50149fab0fff2b3621688a026ad7543572357d0d628cbf06630332819d4067a03320495824282f1842a103d7914b70de61ffe0ace454d02a780f70849a4296024d80b44501356baa1ab91abe86b1465f8331819940cea033d0199021509256090a422187ff81e250b583c7e08008b9647ff8319c196c05fa2b02a25b812de04b8025d01c781c7e0e9a03a703be81df60eff03c303c380f128f16078b83c6c0f1c040405cf01748ac2684ac055f81588158e0aca025b025ac2144a857039e21da50db086d9436d21414165608670298016941b1e06c906cb10f7c8756c3dc46e301bc40e12453861e0a32fca9fa06c1297f877c85ad01da50a6005a52b05214080a0a43cc68b6073cab03211645e68516c879953550e7952a9170302e5918dc8fff2af8a399c1d8c0b9a05cf818e418ee07f845ad03ba90a6005a52ad09215d0a0a3a3eab6655b62adc957891ffe419a07ff955c40e6455e629b38e8e828282cac5c6405a2abbf0fff03ba23b9eab8c3ffcaae6d2e3052b029680a5c55ba03fc83fd81ccc076203c501f181f5607f003ba21ee11ebc8f4643cc23f391354054105070131408e2103a69b20137920748dca46cb01b300db40dbb06d7906a162d527ceab8c3ffc1f0e55710f8b0fff075f155c43b0c12000a6005a52ad09569d0a0a0b2b04af8219ca8fc42081d59d28887ff81ce80e340e8e473f9568296c4116694bc3ffc0a040a06050381414156c5297297403a390e8c1198473da1d000e940e76071b039fc0e900e7a2aba03a1d1cfc8a6602a08131418de85b92abb94044200c37c75f8822a68153e044804730191909448c4e06dda365a10c442890db0d00f0db5501a98770b2b2a3f50dca8c0b55610acc0ac70565012d812d60e3a074b81dd81c760edb077581da80e980edf03b7039dd0a0a0b2b2aad8168a86e414b8762cd5370ed949da2aa9a14140b4455387a990b5a071d03a5c0eec0e3b076d83bac0ed4074c076f81688aa700e77459584654a5c652ee5d90a3b5914ac052e1d8b214200ed885412a6ab404480341166645431bdaa3e8b6a05b58397c1d7c0f0e07d303f981fd60fef45ab83efd0bf455230773a25ac0b94870646cb52d1829801694a1b84c8a0e8d0b5729f3151f8a9acd4d5425602afc0ac410a2425b025ac50ae06d8436ca1b691b1e06c906cb037180de206ca0384953f40eb40fc603f083a190f020f9b03b8214c0a9fc8beaa2e305a2a3b1040045cb217e8a9ca881a04b7812e0097204ba074d03c581e36040405cf017480e78876942980169410ce43ab44d510f71a6030f1e5c0c54e26a408edeaa6fb43bd0b4a3baa0b4454d7074b839dd5af4536c1d90b0ee876b414c2a5343c7ea25c1001a92a549c2a63220681d340f1b03c0a1cf10bf443aa4240014c00b4a095fa64f54af03ad03f181d0c8f9b02d154bf84230484aa58aeae90d5c8d5f4358a32fc198c0cca033d019905884492142980473a82354d0d0a612486172c8c6e42fd030eca904549e4240014c00b4a54a329770f72a8adc1001091888c702321428839d505e40b44fe62172c8ba702ea01f850bf450ef42d2bf6285cb21164a91a8ba605d3817500fc2d2977ec55485478d81e050bf443aa4240014c00b4b219ea900ae062a3eb4bcd0b4b0f6a1f8c0f9ba8fb52b41cad544fa8ef06da06e701bb00dec2c58896b545d079f351b41e56d40a03b8214c0a8dc8beaa8bd541aa855546145f50eae90d5c8d5e46afa32fc0cc20cc603450346c1b0d504a16b4077042980168a423c2e5d13540a9a1d64215085e308d96037201bc89b18d2ba426f22f7c145d1c1a0bf44c8a45ad01699d6b43b3c0fb8073803ff03fe80fc8d3ec2a0483a5975f4d43f29ea4c8a85f50b5d50d5c8d5e46afa32fc0cc20cc603450346c1b0c541a2a1503cdda8240f4e454d13631159c8d9602a12f1882a081314a8260ace454d8138562740dc646e3a12691b1e06c9022301b980dd204e492550dea437b2363c1b2c0d8e070781b928b8c2a697f642e5d70b62d1c4270a13811b1e04c804d7c6d197a0106096bc03d39153453ee1be383cdda7eeac42433c219e919ee8cbf0663033280d6c0d5f03620b5d6216d4e8987ea86ae4358a32fc19940cdb0332043b68c7c120012bf4f9e095804b604b583a591ddc8867a50d0cb6076781f700e7007fe07fd03c7c0fc8ad2046c3233180cc40d5f16ba94f4c1d2ccc8a5d7d2169a8bd443b40b45447aa2d4baba4f388486870fa1c451b1e06cc07078372883d0ec1aa29ed150239d0fff29b403a39232a0b2b28c403d191f9c853429be21564a7440798428314e650ac40ac60543815041ebc8a5b052b81dd10f7089aa28d63084486500d96024d21b800dd806f607138116285f543e421da525b43572357d197e0cc6066d819ea20c54e3e9ca41b680dec0e2728e44d3987ff94dc80ee8886702d151d68637a3ffc153c0a9a054f81ee114ae0f5e4262946b1a7048d96060bad3aa194146b109348d96022401ba84f343ffc0b4453784433d37387ff9434884d04208295082d783ba50ca0a358d1c806cb01bd81c4f34e6a1f210ed2970344421abc11640b45404e1b36070aa04d2f1da39105a408e7107bd8d9ed04b5bad0619a3c90fff236807f9820021690a0a648a020f7a473a975d4d3a9a1c3ffc1f54c3d807cdb4bc90b4b4bcea696d1864595b567a978a120012be534445ab81e05141c8a8e16af4cbea5f2848004af94ce91c6e074e03ac94bb816ae3adaa66cc3d8a5e50e2746cb529f820022d5ca662840a29738e56a997a25ba993c1001a0a648a020f7a4738a5dc05a6297587de820022e5918dc896f025c012e40974040405cf01748671c878142b002b180ac8100645958219c50ae0e264713b0f7c444ac53861d5a1b241b2c0cbf037890f050d8252ff03be226a8a6068638878f0c6e4320ac55062c4863a18dcd0ae030e231580c82a18d5e6b52f468c3238e9165605b01cad52f145ad0edea11041e4a1d514bb492428b2ba1b90af602d83abf84779420840dca0e43c4d404c3a1546190e588b2b2614071a8595946e4a1f22c42087694a3692dc3e7996ef24520a60516c905f50130e750b5a02d301d111cee853024500485227dc2e5d0d940dae037201bc80e122c546961b45c511ee09ae05ef8468d407a245e172e86ca037201c2458a8d17145dda26b8827410844d3c2e5d0dc84d8c4827421f854d026aa942d46190bf41ce25aea918419b70cca0332043b68cb414148bc41ac5199442298d9f075e07ff839780fa40fdf43f881fd0a53c98ce0a0a095fa15106caa2e10af6294d82d6877341200a52c07456947217ea8c141414165608672947a2d1ca2fa85aa1fad528802d60fee835721ac5197e0cca03325112865b017ea8b4cb81a93f431bd1b9c06ec037b0389c138e5175159d040042462b5e0a4b88aaa0557815685a40d1e421a72b85c0d8286c246c321b1111768cbf03308331819940cd60675033681abe0cf716ba9453ca4bc891a049b81149108d084a0800d1ea091951e5a49d503a2216b10ac1174c41e11770c6f445d222ed0894087b0280227991854bda6a49605ac28f307eaa923949150b5851e60f2105ac28f30fba85cba31bd0b4451d645f5017e85aea86ae46afa1ac5197e0cc606650336c19d40d3f2823219e80cc808ba445db435c14ac052c0225021ec88205226460381e91141c4536a3e4522302d60f4e8507136311b2c06da06dd81bd81bf40dff03830389c1c5c521207f783ddd21441006054d51fb832f031bda4108b6a05b5816d80b22858842b902b682bf431bd214451fb455d82a7c15340a9e032323d3d0f24849a42de0311c8b7c1231159cc6e2024d2b1fd128c04740495a24de0bfc31bd14ec0f3a47cd23d9d141c51ac6779cc628495a2219094a0416842505faa3a751d2a2e90aaa0557815685a40ae1706c321b11198c0cca0331033dc239d1062914011cea2b5420828691435e84fc16968ad4b5d50d629075a32d0d8e46cd2363c1b360dc6038551bc85af8fef82580259824d431b90a780aba454b02a3c0c82b7d30304018842ecc28aa172ec1be1cb304e1833c219e919ee8cbf0663033280d6c0d5f03620eaea216d0fa51c4e8d960507453e87ff9468d16b43eaa1ffe07f803fd01d845af03d1a1ffe51a045ad076187ff946615ab0519b45ad07f887ff8b8a916b41fea1ffe0b5a1e8d06ae46afa32fc198c0cdb033d0b10a8c5c22ed882c22ea99141d2299141d021174c1c30226440ca8a8043b68a7c123112540e67039b431d82d2d00c85ad3abf87ff81f81169c1fb21dcc85a51fdd05ac0fc9517742d282d1c7ef41f910b481f7aa064bc56a22e515008e7514ca11684e1837201c245edcd026845b0acb84610e9744afd0a1a869014c012be43dc68ae9444944940c37430e232fc874a06ae77d1053008e750b582984f0f829811d1891405046685a832fca15e0c374357035aa1215432c5cb544cca22e50c8020022e59a06a08ba42260226c88185137465f81ad8186ebb0c430701b090d8885d643308332886860cda067bd1218200232f80cd80678a2430400432d015705a40c1b0281a81b050d8486c4465f8198419940cdb066d033dc1174844c044d9422040dc33fc0d24ba120ab82d204360a3619197e0cc603315112866da19c1197e0cca035cd0af866d834fe87dc1001172c8678433ca19e919ee8cbf03308331819940d3f035b01a781abe06c402c0343605b840c3742f6010902bc41605a1b61602197c866243322fbf9197e0cc6066501ad81b0c06b188590b96463722ffc0c000ec60747a30d90d6c8d6f435caba45197e0cc60665010c00cf006a103380fd842c0c32d9dd0c10011176d08d1175492c172d0a5b21f310f5e1bccb4812c6d411a197c8664465f833281a7e06b60358c1ab83322fbe1868724e658848678433d233dd197e0cc6066501ad81abe06c4761b0c6f454d0eb08a118b1db428022a1c1956095709350d6f435ca331819940676033850a8a21a0c378246235bd4e8a0cc60495a19da110c243d09108400445da22e9082ca5ee16570e6e0a605053090d0400424622cac86ae91952134108205b5888bb448d04270126e492920bfa21181036845260de06608417c358854d014a9159c914f0de1048c4495a10f8213888b645950452820021231196c47462829913a40910890f420c0105808d4505b465f819e01a1c06ae0495a2718094a08b643372337919be8670433083318198e0cca068b01a581aec0d7e069b01ae40c68b7cb5aa7015016dfe77ca09188cdb2823222d9165404a50229306f4495c33a919deb7c9065f833280d8006345be2b65e820021231126e046a14bd88b682002123119b60cea045da22e90910890f449b81058108c04a521e506b6435ca32fc1994067087f30b2a02270463045d430a827f435ed0d808cbf06650349c19de502582fb0a67029a0eee8200220a9706d06805cbc287c2434281a224c14d014ce0a6603f221dc11eaec4c020e8016983ef41989221730ea600a854102628111a285c18220bd42bd85c0d40320e248e2746c7836581b8d1422172c8c6e47ff93e4117fc0bff03000180818fc0c7f0733839a81d8c076403c601f201f5e0fe603fe02e68173e0639063b81fe1096c4fee428102818140e4a5b1f9f4fcc16fc03d1d9fa48a5602ad02aac585e8d6e433081a001a2c4fd30775214c014bc052c052d83fe90f728f5f432f02a689faa37c70f3309d762888987a107cf94a7e783fe990aefd8a0cbc05b124328eea84f393f25196d2162585e86b646b7232fc0cc20cbe0340834681a2c4fbc490a03ba90a153e569f320799428493ec90b620eea4b1822a9814bc052c9f5b0ffa67d5a299c9f28cfa9200d04f8561c89a78775214c1c1b41c491c4e871446c7836580d980dc6037401c241b9e04e421c983d7d0a5c0b5a171b0eea828513e4c2c600eea6118124507e7c2a98155645115be90fff264501fe41fec0732073301d840ec4078a03e281f181f560fdf03f8134dc0a14040147ff938341fee8cb6271113d75157e096a2696a1dd10db086d9436d236d90a600d8f0364836580d9848a003688375c0d940dcf090a11d181f9c8f46422b022fd088a088f02092271d80e431bd1ffe4ef6455d93cf40ee885302450048508e8c0fce47a3327648a1c86d146c781b989e8a0f5e4543015040c8c89c706154436a260130ed0c68925663a2818842abcb9a524a70fff278603f398a1c86d14369236991b1e06c906cb036380db00dbf06ed01bc00e000e1e06f381bf00e040e1a06d701b900a1804016769b3c5009348a87025081514127e0917447b811f008248b2f02b81351d166ec1c622e308ab047b0255d0b8a05c45cef3e161ff82fa1a0c343ffc150c054207e7231bd93b2450e432321b450da48d8f036481b600d9c049a4455817145cc2898f02228237c0ae020fa9d4e856027794ece86cb06ec87ff83f398a1c86d14369236991b1e06c906cb036381bb406f0070781b380dc84ed345cbb3a100a184bc845cbb3b6d0bcd08b608028b974270a1379179609ae02092e0724b2c3ffc0f708fff02d4031683f642e5d1ffe07744298122802428474607e723d1908ac39a86287236580da286ca03720376c1bbe070906c79362d9d6cc78744d5104e87ff81ee114344eab07af2d59489804c3b431a24959831ad916172ec3b225e28b9e2381c31b91ffe4e864240014c09140121423a303f391e8caf4e1d7a2eb218a1c8b7a064702a680da286d243dc2363c0d9206d806dd01269111c4824025123d7908d23565226011b3e50c43ffc9cf81dd21b3e070905cba40e958a884c8047b8115243943ffc1f9cc9d9228721b450da48da646d3a363c0d920d960366036381b3c06d8037301bf81c0e0e0f070d836e80dc206e9037e01c581b5c06e406f702b399cba85a89c170b974637a185809c84e302723a22388a18381c5d78a126908f4064204ab0b95123a80c2b05dda2c990c140b0e059b065085cbb38c99c74049a4455812a412ac2e54671e934e05ddc1005234691d4845d0b9766a2016f8177684a248d1a11b811b6265e75e288de834f040145cba31bd111e3ae761bf92aac09e4b82242092305c0be0045420d9864687ff8295891404e1d0533877487ff8485099388a660299049591ebc87b8433c219e989803565065f833180d6c0d5f8c994d92029a4dfb8200a2e5d08ac2f4e1d7a22a7c0934888e26a2016f80b8c0bbb42512122411b611d408250fff26e4212b012d44d2d43ba21b610db48db646c7836580d980dc603849319c8a7c3b06484d1064d0f708f4660f413658151e052c07af21e610a784dd8490a232f92196ae04465f830bd89ec3ffc9b9e0aba569021b05197e0b4f06751090c3f641a610d348cbf0663032f80cf0067686f30401430b106fd93b2419c21f4914390da286d246d3334fd1b1e06c906cb036380dc406f4037f0383c1c3606fc070d01b900e204c67229f042688326bb0666d1a115009b0085620d9830ac0aa28956164f040145cba31bd082489b75c0e01078099205f4031b3350d22e20c9a162d0b9761972263809b02eee1ffe056102b102b189b123f3a1b2c06ca037201c26648535798a1c86d14369236991b1e06c906cb036380db006e2037f0383c1c360e1e06f381bf00dc80c6b0200a2e5d18de861620ce1319c760cc7046648017d0177689b760e3013200bd40454042b1351d0c840545061583199093485c4164f419c228722e5d18de86d14369236991b1e06c906cb0383c1bce06fc070d01b900e20109a1d83218d90a3205e9064d8e9be6a1c151974de04a1162d05be8df906160306016640b302c5a0da28da746c781b300e240dee21f48ace85bd46fc87ff81408140c0a07055b02adc0ab00f4643cc33272695c259c0962126a172ecd10455f8158812ce04b1024d21b610db286da61940363c0d920d9606e301ba01bae06ca038490ea5992085e41c11217c417bc11a344ef04fea0dfa223c99ea85600563132380c2c0456022f308540da286d246d32eb9d1b1e06c906cb037581c1e06e903720385c9564c3a960e3017f913bc468e995e4cca022b01005172e8fff022f308540da286d246d32369d75ce8ff746c781b241b2c06cc0373037581c1e06ce037481b901bdc4ab245672150409dc11a847af2468c135409ab05dda1ee108248bcb1ab2820f998744c3b023807748637a2aec153c0a9f2649a36580dc84cb3022f21b450da48d8f036481b600e240dba038b012690c8c8c1702df01941166c128a080288a704fd0bc70209431bd1b1c86ca46c7836580da206e806f501b681c4e045e445501269150e0ace454f813f00c8c8c1709e50fff029a0299c14cc053207fba1dd11ebccc6e0f710da6036d0389e167c1381871e13860d94ae3e46cb0125978c412d89850075c07e581cb01f3e07e9075b83c1c0f8207e803f301f001cb44c6a452b015900a6807ea465b131b1156c0a670533014c80ee287ac43db330ed6acb30ea98960a670ee304dc0285016b2630c1b280dc8070920c9b07b5d8342a6968ec1fa9196c4c5203db3315d1436052e1bfd04018987313060f58cc4a2118131310a60eb5214b437fa08031311114364c4a1d6a212023fdc2818140e0f3f43cb330f975a7142a0f58b5652260a2ad898744c3b75a90da6178c2457423144852274d28d4637431bd140c0a07079fa1e59153409aa1d6421510150e2fc003232bc6109348d9605c381b91c15c1005172ecb8b452b12f3d0820041104670233c08d0092e049783b281d9c050a260081da10a60052e052d01d311d4c87546583a36ad0dac8daf46c781b240d9806f00707837781b944c0417210bbb85cba1320588613860cbc05b103a6214b014b60754475332f511b2c06f6071392f8497e08bfa026411bf987381386172e8bbb4707a1c211b1e06c9037701bc497c80528456722a196a5c31bd1576054e83770c6f44d78317c17ee052943782363c1b8c0e1f04df218d9188e051958c50b9746ef81bc80e1246fe8e034bbf472783bf80f7c4bc407cd214c24ed42eed135e438d09c14968172f065e028510df11bd4c98c1bdd4bbb42d603fed0a612322976e85ac07ff214c245c52eb90cbc040165d812ddd10ec08778da90fef429849f3a5d521cc40f1007d4913b0b5a25d281da81dbe0e3b8f1f053002850ebf095b4479e42d607908294a293918d40c6b055d826f9873828da10dc0e37071f01c980e520e5f039a039b8971a853002d60738871d32dde4974123196ea886e024a038dc1c7c072603948397c0e680e6e25be21408140c0a0794b74b79028512dde4904120090e28acb24af90068200b2c1495528410020882318119c08cf0234024b8125e0756075f83b281d9c4b4f432c015901596065e032e032ec200c876843892363c0da20dab25a89228096a89214048b874ca5a912c1c3a641202341c281c5dc43a7e0b580768465b12c710a14492f45030281c0ea28e9f4447811890da286d246d32363c0d920d96037301bc01c1e07120374837780e2c0dae258381d3124288cbe433121991197e0cc60665035ec1b0c06b1031a218a0187e4b2142af01584760a8b7622df0b9660cb91c181d4cc18d7573050a258322818140e0ab603a8a3a7d08ac088f023021b491b4c86c906cb037781b5c4b0703a6313a41d4c8a66832f0a67122f487d91550401440f0207c10ec0877021e021e809300499038e039380e600e6b073791b500a1404604368a1b491b4c8da746c781b241b2c06cc037f0383c0e2406e9037e01b901c1c4abc0390a281c95ae0e46656d816b00e728cb6171b4ad1a56c816b039cc32d891412b4a95a00739465b12280958e921405ad0e3b85cba42688e0885340270a1358177685ea20e305898637a319c196c39fa032322dd80b9485c105ad01cb989f638ee172e8c6f655a0191995560bbb42e10309859342dd8182e162a172ecaab05dda135813f6c42942af4399860b02638278c1005172eca01428102818140e0ab6055b92a5915ac0ad702b601ef80fa807d807db81e7922c604568bb3040145cbb2a2d12ec0977077f01e200bb00bb703bd324ddcd442e5d18deca17253fa30180c08115f023121b490d9206fc02dc858aa53102e5d18deca6322911296d0ecc0f9607f502eb80bb40c86064381e991e6cb9a846cb01b280dc80e1702d6010050c2c452f02ff1267514ce3ad8843f443b18df05ac252f229a81f2d296e18deca58221d91488200c49148f3d040145cba31b918de8616032201d981fd40bae02ed03218190e0ffe43d323cd98a44385b1cd4236580d940e1702ff128b5135409ab07bb21049098c04e1453382998933a87b1490a2d594197c8664465f833281af606b1031a2eadcda3431b9137ec21f44bd0131414ce053203d8b26751eecb565090a232f90cc88cbf066501a481af634d903588bbdc756e190618de8b6a05b5816d81fce07f603d123cbd111e0b97422b011810da286d246c781b240dfc0e0f037e02c990b14861475d149f145b303af80f100f8703ea122750cb0065e07f7b228093e8921493e749f205ad0ee782404673a4f4a29a81f1e0f9602851257c200c487d90fd492f432c015800ac80acb032f019701976499864e923aac0f880f9a64500485016b41dba0e248e2a5580a363c1b3606d106dbc594a4af926202030499a24cf322802428499d64ac02e5d18deb85b228721b450da48da646c781b241b2c0d8e037f0386c0df80e1a070b926d1180c0c070302017664a6c2e5d0c2c100645d7017680bfc421f4270a10050c2c05c902e41268c0824845404d58215a217410050c2c044502630107a45bc3fee2aa431bd0eec0eeb0c8d0ec703b310068637b24f492d68e9b075581d601d8e0766032321c491b1e06d18a1d0d8f0366036381b4f259a08028b974637a2b5815ae056c03df01f601f6e0baf032321c491c4c8e2a46c781b241b360df70386037f81b6e496e45bb82e3c093488ab0b23061602c431768587d25911f348b5a924504c817ee04e1a44884018238083e8637b25650fb00fb7032321c491c548d8f06cd81b441b6e83a292ae8f1a88650b974637b2505180c0c070302018140bb20ffb64a2314390da28d8f06c7037bc0dfc05c805ab119ca385c3bad8e8c44360f4937fa080322d688ce21dda1e1e07c407d38dfe880c433280c1cb73a1b2c06e4070b818580a142d5d44dfa14d02ff521f64654142a48a416c47cd4160186690cbe150e277e08008b9642ca10d008df4434421980580a342076e85ad07709d6a21005172ec91644bb81760176e076a42d88299e45d522e016b5234e08028b974637b143970d637fa0368a1b491b4e8d8f036481b301b1c0d9e036c01b980de80def037f0383c0e3006ce06dd01ba41bce06fc038b037b8907848e502e5322a40b840b8605dda19190934854504471234909120916046d8e0c8159c8412578d855185cba31bd171c0b7605bb920f80c8c849a427201540312091ee1730a122809120bbb42229233056743b7e3cf42ddc8dc4128a1c7485b10e710ecf42d88e9788d28b1702a3416b0918e8b5a1dd7040145cbb22e512ee0e9e077f01e200bb00bb703b52142814ce0f075074c21fa45b22d683bb4183058b4ff900802c8ab475701db90a140a6703e0b0df11bd4c8951bdd48a145ad074c8637a17290b840b86032321269111c46e28df9489e913f488a911d07e6911f488f4200a31bd16d40b6b02e5214280e088e0e46c781b301b1c0da70230abd642314142a445c2e590cc896d75b9f0b5a90ff0b96465f21991197e0cca035b035ec0d6206345aa702ef8ae751e783b8c2d6876dc120090e28a6a03ab01df81ef40f8707c783e580a14479e0f812c811777486543a703bec0f0c0f0e078b83c6c0f1c2f3402d603c7d196d0f32172c8c6e6423a2e98174e0e67076302e68173e0639063b81f8590ae05ac1ff50cb620fb0b0bd0d6c8d6e46b7a32fc0cc20cc6065f035dc1aec067606bf04850582818d290628e37071f01c980e520e5f039a039b88f1e1cb218de8b8e8a6d04014455811508a18049a420922ddc8dc404a2441d8501c2e54b81a417c16b03ff416b090420f7f07df81f881f8e0782075b01f380a14479e1f77088e02a102398db65205d16cc0ebf078781f101f4e07f207f5014288f3c3f2e9004480f6408920350f000f7b8ff70e9b0755c7fb83c803e6a3fdc32d88ffa471d627d918c00b4c0ebb03f701f440f0a0f868ea70ec707d703fed196c4666490a2b9123a6d1ed9085c043223ec91fc1159e075907d301f680a14479e1f3d0400440da32f90cc48664465f8331819940d7b06c301ac45a4047dd07dd01da01ffc0fef028511e783f542e595c8816d7232286348200231bd081808c603ac03af80ecc0ecf6105814281d6ec7b7075d2e1ac6ff4450e42e081b450b948d8f05bb02ddc0db006fe038c019190934c51d0455815402ea8989042c2016821c8416723cec10018e3ac7a74206023180eb00ebe03b303b3d841622af03a8216980b720a0f8ef9479c456781d641f4c07da03ee232d88e8c2df602d3016e63be51e2c8f1a4793627d918c00b4c0ebb03f701f463a9c3ee80ed00ffe07f7816980b731e22196c46e07c13040042010209a364c142a3be42e5d8a1cb9a84368a36581b1e070906eb02eed09b206140a01040145cba31bd8c16386b1c2d8dfe88a1c85ca4368a1b49170c05c206c781b240c8c8d9e036a01b601c1e0dba037081bf00e2c049a42a28223858c0bdea637e011c811cc0c1705dda1049132e057908d1a136008a80532733b0cb6227d91d188e9c8a0f749f45058e8f0cbe4b6b832fc2abc8d7b23a2863482dcc74384f3aad685cb21730af1c1005172c8b974637ae1ac6ff4450e42e521b450da48b8602e10363c0d92064646cf01b601c1e0dba037e01c58191c049a42a282238740e84a2637e0173008d2047202cd02eed593284124baa211d0135706e61f3c07ea475b832d889f717f21b1c8d9a561f2363c1b3606d106f50387c0e140462637c0128056742a6a378c10050824857a1732a2e382c8426a81534293e0a69064e0dcc0dd6896b0bbb44d7c22f84d78bbb82640189028e447400c142c5a0b2843408a3f0b97484d1064d760c852404d79063831b431bd70d637fa0230aeb210da28d8f036c037d80dfc0b071cfd019190a8a0c9f4a650b77049fac6082ae0b4810d828d864362232fc198c0cca06750198823008cf78a0f0acb080330df42304383c5ddc2d5c3f141ab91abe8cbf0663033a80cf48a920800848c45cb22bd88d168658065b02aa8155e055c169021b050d848d8646c3a1b11197e066106630331c19940cea0345034fc1a36069e03310357c0d120cf702442243d11ae0418023501058083243600495a160515fe84a5047581650185e05785ae98276c86b205ee02850408c86b605ac039c83fec1f740fef03c803ff81e6ec3771e9d050a2334a19780cb80cbb2341a3e6989f717ae08028c6f633c119d910ec0877024c839ac1cde046061be864687dd313ee2edd199c8ce28fef627dc630822a0b26a33721da189f70d668aa8c4fb22e510d708a9c31be8cc885ac07fdb13ec0b4c3f6e8cbe85ac039ca169889f61cba8bf68aae092b219e10cf48cf7465f83318199406b606bd8357c0d8845ff6326016b01f340fba03b4464485cb231b90c68aa851aa7019050c5215e30bad040145cba16b08c66897703c401760176e0790626c913c4550a0ef75d27a299873508d96843f462f47f7b13c40b4c3f5e080285b92300918a508a8460b082504014637231bd8c1604124230ae1ac6ff406d14369217291b1e06c905c3017080db006e60707836e80e2c049a432322238191c05451ef5219050c0c32850de0c56686c721b291b1e0d96036881b701bee0704036d0389e264c3ff989e30d720b5807ea6278816987e5517dd0b58076862c7c3598200a31bd8bde8b6a05b581e200fa845ea0b9545e442d603e698b1e05a61f0d070447072363c0d980d8e06d3a030a2ef816b00b4c07ea62c78fcaa2e7216b01f74c58f02d307d18447860c823021b450da48d8f036481b600dfc0712037e0164583fe16228b9285ac03c83163c0b4c1e1608028b9762da22eb80bb405ac07ff313a48a1c85a60368a36990fdc8d8f06cb031681b1c0f765ae981049135d087e8b6489e78b230c6f62872e1ac6ff406d143692363c0d9206d806dd016e40b4c05ac22c821729549c0fde45c30170809348646449b0223858c0c22c1ef5211a4182e048857040f378230a1189114c4eaa0b5837fa8b0d44f146bda1b01456a8cbf0665032f80cf00cef8a0f04015c35914390da286d246c781b241b1c06d803730383c1b7407160209211508acc8b964637a16e40b948b8602e1012690c8c888e06470f7a9740e860602e60578c15b698aa172e8c6f47a7216e40b948b8602e1012690c8c888e16302f7a90b340c1703050271c177684da8a9b0c6f432f019701976079007ff0dfe83234223816ee04604368a1b491b4e8d8f036481b301bac06fc0707027f9594c8b1e0b9506ca037201c24760c909a21c784e08675034fe19c42ddc16ec049a432322a7823dc11ae31210b974637a1878187c0ffe43d323cd989d239a843d8a365814cc0ddf833d07125d590363dd2ac16500ae8160218de845602e08172916ee0b76024d21919153c21810615047b9bf74100113b4882e13af04624230a1151c0e506991b2c06e40384c3baa1b0090f83153aca86c721b291b1e0d96036881b701bee0704036d0389e265d13c51af686c0515aa32fc19940cbe033c033bc86c05ab60c68862a062b8d2482abc92560af1a279d501c31b989804402031a2d0940c4206415c83236190d888cbf06630332819d40662067bc379871f03a6c0f00076a6260018d10c4206221cd2855792dae22a64b5ba494e1b8c40180b7205ca45c301269111c0460563022c7c0b34b29a0a1512e21af686c057e7232fc1994095a065f033bdd2d43ffc896884b61f9d09c713f70f9e07ff83f390fd00b5a072d01d700e5807c103f301fa4753a8b57075b9128c0ee0c4946f7b077142d3014c81f9487b6423c107411af686c0465f83328197c0678067784850b56c100118dcc44922308da4c6b4239f7223e018d1720c8a260288832fc199e0cea034c0e9840c82b81151532494c10540436492b3923820022e5918dc8d7b435f235f90d808cbf03308331819940cbe033c01b0419f40680035601a681ade0cef092b019050c34ba5a42f0020a874da261a08008621031a235ed1afe86c0465f8331c19940cbe033c019a819de12561d2d220a8086c842002108121911ac0a1f190d814c83db4279c5c8812651cb2a188414f6063446bda1af91afc8cbf0330833180cf0e6520a700539053b03ce987183c9e08acb9a216be3fee0d5c06c176190c6f477f01e201e3d066618562c9e0c38c42a18dd4422884f442253c909fe455f050186372336d5ac68cbf0304312c85cb230dd0c388c1b5bb30d8643622331819940662067bc410845db104045d4357d0d628cc60665019e80cc804004246221fc10fcb8ae0800848c46afa1ac5198c0cca033d019901256909c103706ae46afa1ac5197e0cc60665033a80cf4066486f308bb445d221fc10fcb8be1ffe43f261f60faa87ff8eae85aea0ff74777216c03f241f711dbc85fa879b0c6f465d032dc323410010910890f61b8a21185ee019e252f612120cf0b16a465fb155829801695112c14c00bf5079215ec9d5209188678433ca32fc0cc20cdb0675033681174c3c8121f05b01f37040045cb225bc671c3c7e094a114a18dcb1794314019480a548474236b0ef6578a0c5e518ac077c44d5018a18ebc2e5d098a11a30270a1379177689aa05e5421885cba1314234604de45dda26a8189f086258521de616b41da608028b9761c910e6020942e591a7e86a1465f833180d5c0d6f02eb22f5c61bcb9006ef4141410cf083a17bc1382135608a7210e2138117bc14020a82c4b6098c044413cd25380b23040161118b9785ef8a4f8200a115808c286d143692363c0d920d8e06eb01ba413f6c37f04d584128263011104efca964368c31bd0a700539159d090f61b884888487a122108d2436d21b88c0143d941001091888d6046b963f8246224d8150e05ba0223024ad094488eb06dd23ddd0d920a9a06f58ace82002123111de579e2bca206e0b4c1fba1f0c85aa1f3505a61d770424103743455621219e10cf48cbf0663034fc0d6c0d5f8357055c169021b051b0c8cbf06630336c0cc410ed117542681175434160d823039f7f4485219a434fd0d42be11465f833180d5c06c106b7bb0c8200212210b0284193f67040042c0a160115b6b43e15ce41e215ce175a080286ca037201c24082484c6760d0b97436c21b691b1e0d9606e301c2421343b0642702263973c4100109188fff020481028102c086e0437810e008720494071b838f80e4c0729072f81cc90e680e6e0403010188592850205030281c0a0a0ab702ac01c890e40871a425b10b500e70c2db42af0158414ce0e3a5ab3a2e5d18de85a51bdea25e87564072c5cd42223c1b2c0462438481b450da48d8f0364837580dd209e6460b830580c8c8bbb426b0309c08ac140284600c6f5d42a19080a882f4e1d7a872c829a106485ea4846144552e3e8637a191963b68544054f108a024d4137084bc42ad465b02abc0ab82d20439c21b050a680cbf066d81a2808b8071a42850e16c856604624230a115070381cb20da2c19206c781c811c1e418013ad429002d10d59d8548402e614281c69846005ac83290b96452b0159014ce05341abca38e90e70c2851bdeb06a80e34863446bf233181ade37fa030e2e1ac0bc109be141c0508039121c818466397a610a032fc838486b60607861c85cb245e110ce0cdb4337233790ce0ad636134232fc0cc20cc6066502d1c1a7606ae036081a700d4206b9061baec321374e15a0cfd09ad0b980bbf21dd0b9642eb217b0872c336d19bc867056b1a32fc198c0cca035701a840d72fc0e0958096b025b02b1c159410a2471d21c690db086da422e2363c1b2c0cdb43382b58d1b8c0709065f833280d5c06c1035c8b48021ee0c37611e8722823c090f85cb2ba65172c8c6e42e6156f85cb22e5d0b44164002eb21778177e0bbb48ce106f872b429f883ee86085e3f37fa200d0c5f0a53083a082541ed09c106b156eb233280cc848520802844620d321179098cbd3e135604d683d308eb121f2e270e83061603720385d65ac2e5d0dc807091cb304de86ed8377c143428da8324117a211ea2b672f5095f09090a9a20e4c1cb9d591006874bb08298410855a83fd048542ac890e8675219d919dc8cbf06630331c0d5c0d6f035141aba0fd0c6f82ae0b4810d829e7075670b7705bb0453824d418204ed431b918fc0c7f073383b18585ead4c24ad095f08e7090f8200a2e5d135e09ae20ca8bbb85cba263c099041b81777040045cb231b90ad0056903de01f480fac0f9b457daf8451a7e86a14351232fc198c0cc70360835bc1afebcc618dc86345d5f218840c548aea11ec0a9a36d108f604d50bf0024d42e5d0bc80bcf09c310ed5ab30c6e4320a8af587bc3ffc7e741358831419e50cc2336a0c8c8c47146f05795e33040146cb83728082484d809c10c6f465701958593c31b90cc4bef846630307dfdecfc0c30e418840c45067e08900b7b09450da6037501bd808bc89df427e0ace85fdaa8f9edcc18682628150451b4223c8324118a16b41fc20c8cba9f0e2505410262851a82648412857b4178884d04e08368aeb9d1b1e0e0f213505e917770c6e4316018a40c688f6f0da30f4f85ab875aa0be0c6e862b818a9fe2c363c707c2d7c767c16b0767c25e9d834219c12be12160a58148a7f8a8638829106510c830b5a1d2f0b964637b04590a700539029d029d80e4c0efe03df01f200f920f9707cd22b39196c0dea46f5a1bd91b1e06c906cb01bc01c1e06e903721051c82b685cc82770c6e5fe2a18e08290c1541f7f10479ff842e590c0c3e8645df0303c0f8286344793aec5009e4c019044787409ed88b9685cba14c014b4052e208e81db91ece87a945ddab151135e08f7149d0b97463722f581776c11d0b6b8f6e562aa8cbf033c104850c0c0c8f030401f050c688f2746bfa13c9198e088f035101d01588410ed1de83b1f85cb22f6857da90ed7b950530052d014b80edc8f6743d4aad4162a4100109188b966016a21bc08700439021d038f80e520e67039a039b8100c0406039c232d8816485cc207c818711adc8d6f4330833180d3806a105cb22f68c6dd036581ea16401dd288b7821a103a50ab20aa60555829680a5c045c43922391d19b6c0bc0cdd0b9646372f6e5191e0634435f235f91afe866106630331c0d380d6f0351030dd0bd8636e18dc871a5f0b3031c7b72863806470323c62aa8634465f835f90d5c06c10663035bc21c63a850e450aa60555814c014b40a5f0297021ad0e488e474667a19a1197e0661115c81a001a2c072244c382a6813ac37c70e410b966049902580bac86ae46af232fc0cc20cff034501ad80d040d1b061bb0091154c0aab052d0297c0a5c072444d38391d130e09ef04eb01c8977e61c827d0c24156017a24a85cb301e05ac6061c435b235bd197e0cc6069d81a900d5c06690350817598100855902980297c08b821ae18dca24a1fe2a2bed0ca4062a0653016382bc42e590c0c404d6036017590d5c8cbf066d81ad808b88c3742acc02485cb231b9177e0c0e05df1016880c4045c42ac8f6a5fe2c336d19bc8cbf0663034ec0d8206a11e4d8afb86372ec505e1e063442ac8296808b8bd14466da307c194c0cbf0352058e838d3010d181e072c43902223c08c486d146c781c4a01cc2e590bac86ae465f8333c0d6c0c376012214c014be21ae18de8c0f039621c81111e402f1fe2a19440c8c8b767bd5053005ad0e3a9fcc23ebc1f748cb61ff18ffc48016bfe66011bfe598aab9a5820022e590cc0866243322ba0d0cc20cc606650108a007c2e5921da885a0330219890cc8ae834330833181994069e06c301ac47936175a172c8c6e5ff8218187d0c05d64357235791abe8cbf03308331819b60d37069f81ad81ad6067a02c0a30dd734abe81031c01d090c2490c015bd3fe97c2d2d63030e290550d6cbecb465f819e1fb0cff95172c8bd77df13efe090a02d6876fcff750c1c0ae71f08830dd7fae16027f78bfd41741843b40e84bfc97b953f2f435b232fdf88c2b980fa2bfce1f7c0485016ac3b7e183e3fc4087681d097f8a8a5a029703da95a723d5a7abcf5a218dc8cbe43312fbf9197e0cc61f8103618320cfe95183e3fb645730fec97f50fbfa172cabed42c02fa19e8e410010ae80ae602c60206d7f502d63120aa20bc116efb2e7a34bf0a052d3d68820022e597c223ef8061ba16050b0086b642ba032fc103686ae056d85d685cb231b97dec8bfe05ff818000c02060203c601ff017340b9f031c831dc1ff48c36465b01ad91adc8d6f435ca32fc0cc20cc60665032f80cd806780340834681a3c0d27069d835dc1aec0676034201a841afc06701fb0214b80c68bf695fb40160115ccd3167ece92147ec5058042d303f6915d621c005ad0eea9fac0400820023d7d142c3f3802c0a16017e783f5556210ba45105e22ee08008e8f5fa32fd247e9c8424042704f982002206d2eb0841a082689a7852d03168151efcf61e8eba8545430eb21151c0a9a03dca296818b411200af10ae60623018d114b418ba24282e34087683ba91d1ebf2c5f97a2b9816ac3f6a08008afb4415bc7f9c358fc701e8eba85422b02a1808c2bac84368a2a681b1e07b9436c0316873fc32a31fb504005f8a82bed1056081b441f8108427cc1001084405784ec8175886a38b06873d01d280e900e7e439f2c01473dc1b051b0c8cbf0663034fc0d6c0d5f1df40c378637218e062aa8a5a7a350cbe4331232fc198c06b6170c061c865f2f90c33142e59782a3e081f4a8fb2c7dc23eea16900187157da86b65f05118585cb21b051b0c8cbf0663034fc1abe05805f0505d682002fb555a4086c146c3232fc198c0d3f0331016050b008adb7d9b0400430e2afb5482a86b6456d832fc197c081b4575be09820021231172c8c6e47ff832d80c38abed520aa1ad91adc8d6f465f81984198c0cbe033c019f81a1c0d4f0355035680d5c0d77033901ab00d8c06a105970ad440bac8bc602f082b6c4494881b42ac82a9815560530029702968084c084e0212015d015d6046c1e1f818b916de3819065302719e20c2e590c0c3e161f26a32d87d0c05d65f4081ab9197e06b6061bae69562aa85307a990b96460702efc0b02bce27c230400424622e5918dc85d64357235791abe8cbf0330833180cf80d3f035b033f80cf4058142c0230dd15b439a5431c018200c940c9618aaaeef10ab20aa6029802968105e0419049f0f46912568b3a059d825180950844a0230a1b450da48d8f036481b600df8049a42dd04574162ceb52172c8ffb07ff03a597c343e3f02eb2f8f40d5c8d5f465f833180d6c0d867c1738331f0b87ea820022e5918dc85d6515e81ab91abc8d5f4358232fc0cc20cc6066381a281a7e0d6706b581a201b0c06a902c0a1905165c0c1f032a016981fbc8b5a0846a3bb9105e0419020d0b5c521d6f2ce0c1007ea48b0816e5ef542e5917ae0b965f0882f682c0434fd0d428cbf066301b041ade2d20186f0aea02d30fde9eaa8f7281ff60ffe074b2f7f95a408d86466301989ee6cf7647ba686061ef9af745172c8c6e42f60306c0c82bad175f507ea45cb216e47bd4b83302eb21ac5199406647b9b04624368a1b491b4e8d8f036481b300db0071206dd01bf01c1c0b1642e522e180b342c6009350b9646470f7487ba68c0e16e6bafb9ee8061c9ee6030dd0d6c8cbf065f04851d7d43078750a3d3a172c8cb61edc2173017ae040045cb230dd1adc8d6f4330833180d3806a105ed02bed10562b7a2c6aeb26172c8c6e5eaf0f5a10c70314c1ed701759734a30f60d5d0b964637289287b4a8bbe031a235f9198c0d6f6287040045cb231b90c3895ce035b235b91ade86b8571a032fc0cc20cc60663819b00d020d0e068d034ec1a8e06a40357034580d2c06a106bf034d8756e0afb431a210880ca40ca60315031580bc4081b42bc2269c104e3d704583016397aeab13c52f7891f10a7c138a091889c602282dbfc123415021574a9c50271044747ad40b060b1d048c4252045085cb231b90c82b155465f81ab86cbc05d6431a24608848c2e590d828d86465f833180d6c0d7b06af8509c30e415640ab40aa605558f23475f48a5a052f8f52c16b439de08008b965e97018710d6c8d6e46b7a32fc0cc20cc60340834380d5c0d1606b301a84790084020413820ac105409db057da138856a205d644d382f1d0c40f23e08008b9643030f49910560bbf1e3ba7f0035042e59795cbd1343070307c7a34af0f45730303815f685d648c20d3f85cb2f4500bac8d5e433081af03174303932a41001172c8c6e5e6f21730181c0c0f1e710f20108043ce30320a1b091b0e86610663833680d040d1b06b581a24134e061242710279c13dea30742250251808c286d14369236991b1e06c906cb01b600dcc06e90372012695aba115d05ad03bac1dac84e4054384f283083c8e8637234fd197e06c12b8d0b965e6c02bed1a7e8cbf03572e99820022e590ae4042202f6017590d5c8d5e46afa32fc0cc20cc60345034fc1ace3c1e43410346c1ad6068806c30209c105409a71e59ab72c09c409ef4225011850da28d8f037f01c4816b40776077591078637227180c2489d6031c0609820022e59186e86b646b7a32fc198c06810687034ec0d5c06c103508f20115f684021e4b0f26c17b4175a172c8c6e42e603038282615e2172c8ae702eb2269c181c0c0f02710c4f016b4efca0a60052c090a23a591eee8cbe487f832fc1e9c86b6054d030dd1834df3e78eeebea08008c37435b232fc197c06a4040da20fc58dc100109188b96463723ffc0a5c0a5a052f8f079197e0cbe033c019f81a1c0d1a06a381a901a9e06aa06ad01ab81aee06c1040da2cb808440420041f8108415f6bc34061ba27d81adc89c60330819c80d00069c035601b1808d83c36026102b790b980bbf02f082c1816363c3f0320a2dbc194c17c10254092b8246231b91ffe0638064ba18b90b709080448d05c0856f2f0805cb42e5918340b5a073baec596fde90d7481f0b8c521c6b81945df82f181adc8661066b834580d5806c60895103c85df82f19826c1001172c8ccf069b81ad810d6861c42110ef9457dc2e5918dc845908ca82d6877c83ba342ac8eff9779684300876aba440cc48664430e230dd198c0cca0607818201b0c06b1777d3bf24298014b014b6079007fd83ff823888f3747bba1ec91534df1e1ddc8ed743bb03bac0ed40ed65d8b214b8153437c70ed90b9642c0ab61c2c042efc56f41231196c055a02ae0b4811ddc86c146c321b1175a28867065f8331819943b29066d833a80cc40cf7139f1130820021605775c882f16a706ae85cb231b9776c2e91030e230dd181e06081dde234fd197e06ae03608175918361906172c858142c022b790bd811851a6f087e045da336d19bc8cbf066301ab80d42040045cb216050b009084041781759117685ec0338297c061bcede81ddcbb1f42180ee6d197e067816213b97869f81ad862aa108475930b96463721ab8771005814350a1a89198c0cc706b7835fc186e8634432902f5db2f41001172ca24a04178175911768cde433823318199406a1035c816010bd830de0800848c45cb231b912be08671d948ba440c388c375da68ed69197e0cbe069701ab80d822d9a440da246876ba8bbf0f3b817590b008c1b0350a19050a98bc020800919c442311cb82002123119b60cea069f8eced117488bb424421601129c0424049b90f285cb2ed180b02858045df817b03f68ecc61a7e86a14351232fc198c0cc7065f0b66919bc0cee170f08bb82462335819b60cea034c022ed09108aba4275024dc44341001172c8cbe03570206d0bac88ee05df91cb9145016051a7e86a1465f833185b348cde21390ed7429822a385cb231b95d302e91031a21871186e8c8f05df39a582980296876d435ed1afc8cbf066301ab80d820d6f061ba2e5918dc8c1f0307019052122175a21341386172e8c6f43232170869b88c260615111087fda16c4775c16b07dd416b016b43bba08c28462572181118812c305dcdfc31bd7564115775910c6f4368a369d1b1e06cc036c01c481bdc317b09350c161777040145cba1b451b4c8d8f06cb036381c1e06e4027021385131c04c605dda1360209413851356bcca0b4a0b460ee50b5a0ee3079642a087ac8360a3619197e0cc6069f819882428160218aed97a734a30de5e9c0ace56dd237b9114e06cc70cf0c6f454d031798ec42d5c3b842e5975740634431111819d5a8b96831105d685ab87de85cb2d09517de0beb0bad372d1d2f07124713a38a91b1e0d9606cd81b440d940db75dfb048c463722ae97542064142a482a5c142ec5fe5dee8a3b142f0d8f06e32d5d9cce0e951191c0a7b0310818d11af686be4360232fc0cc20cca065f019e01a4c0cef1c798ea141dae8722092b0e96924280b571e7d040145cba31bd08ac04614368a369d1b1e06cc06eb037d80dfc0712038c037b81c1c10067459060804ed2275d098011230881088f04470546824623ffc0a780aba42a482a5c142e092b45b782358127c84e9144f0c6e5a12a329c1abe8aba4663019e892b41001456a890f57e72235d688c4f043c8c31b974843a4e0320a18a80b4c1e82172c86c146c3232fc198c0d7b06af818d10c4405d642d30315c3d041005172e8c6f422b011850da286d246d3a363c0d9206cc036c037581bec06fe038901c600e2c0dee070704018743206465d14a15b1cfd431bd0c8c85c2054f830a873f485ca5a6e22b390a0091ee1cea0dfb9160e8526025099ac9cff01729170c05c1024d21514159c8a9a06372e81d0c44063446bda32fc0d8206414315031587b74e69471408cbf035b035ec0c3486344303030fdcfc431bd0b780c9f17a7049a82e1030a8593415159ba4100509188b97463723068734a8622031a235ed1afc8cbf0663019e00d82069a06a7035bc24ac064143288307c19540aba453b814f014f4092b44a30e75915ae056c03cf2115929cc3ffc0b2ce73208028b9744bb812f00ef484560230ab9984ff41005172e861c43030e6fd12ec04bc03bd21de109e084560374ab988230c31bd6ff4386b0803019197368046142312115808a8381c1e7f06d143692363c0d9206d806dd01c58093485bc08ae81941166cb1821b4c2f184447046285cb231b9733c064146c3233181abeba660ca431ba11fe215e13ce12651722013707322872903ac0b2a076fc34781a4c069a72dd040042462e43d10de0438021c838f872e8397a465f81a281ace06b606bd818d10c4422bd02d3018691cb6aabe5c04815498b5c31b91a3406c10320a1840152c13ea18de8c8e03962dfe870d610065dd3048c492b02ae9151e054a050b824ad11ac28aa131c2eee172c8c6e5614ae52d0b9806221c67a4a940c688611092b035ed1afc8cbf066301b040d340d6f0320a1869152c2512055d250c514f4089f48f90fff115e8e478720c8cbf0667819f00d3006a606ab8359c0d6c0c37430d2165908008b96463723ffc0c128b6f029e0e4880c8286c246c321b110cc20cc6066501a941abe0cf702eb2495817b427cd5aa90d70911ac0420090d0a96031482ae9254a495a18dc8d7b435f235f9197e06610663019e00d8206b4034d035bc24ac06415b12061a87ff82c5c71de8af61c808e33c457a39031c2f031b90d5c06c16aa70fff15a60d7e863723ffc0c700621031a235ed1afc8cbf066301ab80d820d4e06b781658871c1001091888c702328a2a82002123171bc88c70232011941d2ea93a424322ab871c28621031a2bc085154d6846d2ab80928d938db43b52e0d83c142e5918dcb7fa08030e16c70d638841c4d8e308719e05a61c1a87de863723ffc0c44063446bda35f9197e0cc60360835381ade064142cb108f85cb231b918deb8361c52217300c44063446bda35f9197e0cc60340834680d820d6f0320a19440c200a960323218690ee28b761289017295dd8ac3902e0845d44d3c2e5918dc85a61c1a877285cb231b90d5c06c10b1885d68637231bd0c700c8e053d818845e288646431a217081af686be42e5232fc0cc20b6e068f01b18192e8a1746070a7a0151e73360800897a026f21385234604cc1c112177870dc86211c2b218d1080404c006bda32fc0cd80d0e068d01ab809c410d72eb122bd1c3321699c23c3839707c86cc022a0369c230c10011ffe07705614a20a81036883f1c0ca32fc0d4c06b6569306e45c0c2365811560da608c30c6f4647029ec0c420646431a217080d7c85ca433082db80d0006c6064ba18204c342e59706c07725c04a18840c688d7b465f81ab88c0c1c111c1c8d8f03660369c08c284624455ac89890a2c29862b818a97434303c8b0c118958f886d1447b811501b1e0d9e59030b97426f213810bcc38224318045b963ae8d960e330b97430b02eed0bfc8e0f46c78e168200a1114111cb22a5a7a31ba1b8c86e446c7836581b1c06d806d337fb85cb21b051b0c8cbf066301ad81abe2dbb0c350b9646372315c0c5406414360a3619197e0cc606bd8357c0bac8bef02f10634975b849a83892389d1c548d8f06cb0366c0da206ca06db811855d6e409a6fa03b5e08ac0c6f5befa11850b8206d146c781bf80e2407180593a40180c8c8b3f054f8caf8637a115808c286d146c7838780e2407180319040180c8c8a9f5e21048c4637229b850bc2a6808ac09aa028026c406eb41231128e5906172c8bd724c105410262afec85cb231b919d48676465f833180d5c0d6f6aa3040045cb231b90ac235995bada1ca01d5e07d60204017380ba23796455702ad812be1256433c219e50cf48cf7465f81984198c0cca06bd81a080d2006c4031a2de6918ac06414310829983d54d52509a88a1718a12a859bca014c83da431b96ece377a031a235ed0d7c8d7e465f81984198c0681036081ad00d340d6f026e0269914cc0a8f03d522ae92096053c0320a18400c12186a09b80a6603d5218846ed88a8f0637231580a4206414360a32fc19d406986be70c6e44d321a090cc20c56256f0c6e450301410134cb5ec0341229980c68866103d5231580d846d1a172cb6fa031a235ed0d7c8d7e4360232fc0cc20cc60665032f80cf00681068f01b041a4c069a06b7833bc6e7e8e67076302e7c585e9256050301411af64dc846e52372d050b8dce46abadcde140c05046b5704005b970d74d6b56af0444f38235c54068421103736b86d9b040042462231c08c8121a155c37245b0583a9d0a621d4a142e1256428a36b785cb2dbf817b6371a450301410156cd7b2080084dc1b87849586bd889e704cf89d81540684140290848682002123118dc8438021c810186af289a644f385358151e2ad64320a412d14f609070a2d0c0f09d9040042462231c08cad6120800848c5af88d93d6dbe88c70232011941d8c36ec03a9214c41d4e8c5a28d90c6e43108d684144e8aae0243233a919de8cbf066501ab80d8206c06aa704005b490db61585eb65a46b7a1085615c10016d6a36b71b5c0db3524ac867a571323318084204315a7d04005b6421084084a2db0137704005b5fa32fc1a0c104d42188b8d41036ae1009a90400465f01a04103684d442188279d523c2f6c5cb41c910a62391e0800862103110d634209a84210218821a86d5496d71ab3881b820021231172c8c6e42eb235791abe86b14330833181994068206c30199009a88641440da8af4152c0438021c943185570241c513cd57063741338133c365a1b3fa12b812b43686465f83418209a84311b4290f2862b365e86830413518b4086a072da16a472b4100109188b9646372d9b5100c048e029083158147e365e465f833a80d300486455d28b440c92ba1a08008c6e429083158147e365e465f833a80d30090f455d210c40c92081b56a7864185cb231b90d5c06c16915040047338b0bd0d6c8d6f465f83318197c0684040da10c4826cd8b06af235d35ac18d92514cc3d7e172cb644492b22f6c18acd24a08008b9645ed8148418ac363844f384994133e2a4753b02105024341001172c8c6e5af021880177c06414ae1a1b0908420661034109a685cb218840c4436041ad08d8246c320bdb6c450a961b028aba820022e590bac8d5e433081a0809a489a74210a938820022e59155c360b05ed817591abc8d5f4330833180d04067a04d3a101892b410016c0e123218dcb5655e4108c702328a27829e0609873383b18585e8532035b235bd0d7087b9465f83318198e0678033b034d824ac0a3f029082ae90a24121a140c0504055b0d7910a64d31e08008d7b4360232fc1994068106778d68c4d34d7550c4206201ae9a1001172c8bdb0290817590d5c8d5e465f8198419d406826b8935bb1ae8814c814cc3d3e08008b964637231580c8286c14361232fc0cc20cea034102f6c0a4209a64210890f82002123110368436421c010e80b282c6e18dcb5b81ad9064185cb21b096aca0661034102f6c26942e5918ac35ab1a12a2f6c1abcae0f09a5040046bda1b01197e0cca0340833bc09a284210212890f863721a491a4c8cbf033081ab80d8206be6aa7040042462d6090818046507630d6146b0685320753a31586aca425618dc8d064342a32fc198e06ae0360835fdaa9cbc51ac1cbc1014cc1d4a0800848c5aa3a20581cce080602470d5756af00a661c8f35651ab32188414f6063446bda1af9197e06610357019c81a4c06ac03630145969ba33b2172d0b571cad2f2018dd0b964360a3619197e0cc606bd8357c676618d20a641c921a3c86904348a32fc198c0cc706bd836180d6034250c8334950801065203148509830d42e5918dc8c8f03100ba6430d41ed10a621eaa172c8c6e426e014c814cc34c45a638d4c01e9e87aa050b234790d208691465f83318198e0d7b06c301ac00c68862c062b348a82462d35024ac351f450f0143814f406344495a35ed0d808cbf06650347819de0a17447584869a8aa31580f680a17468f21a45197e0cc706bd81ac1a12c31b96a160a17468f21a41197e0cc606bd83618368c18d20800848c45cb231b969b28cbf035701b040c828621031a21af91afc8d7f436021984198c0cc70665019c81a4c06ac036301a680cd406a206778145911ac08d70495a152011d6104b4487a14140c5834df42b4015a408100436457da1861161c2e590bac8c0e45870c6f438901c617a4c33a81af606344288028f8243431b90cf0867a467ba32fc198c0cca06bd81a400d880634450ba188579041ee518b405a61fb50b9646372d129140e0505055b02a9c0aac349745d382e680c7207b947afa1e651d1e848c462d03f6969428cbf034901ae80a288a274234823583be434a30495a43c90cf288ee635709460d220fcf865f0c86d11ac0a2746932198419d60488490a016a43f0cd1b86912cf7e08d4093e4413848885cb231b90cf48cf74663033281abe06c408f785d6824622e5918dcaf140320a1b050d848d864362232fc0cc20cc6066501a480d280d5f067b81451144e8622046b024ad5c5207b402eb2315c0b4c3dba0800848c4637231580f680f4f4653018a468a634254357235791abe86b1465f81984198c0cca067501a4819fc067a03320289d11ac08d71a14892b85cb235ed0d7c8cbf033081ab81a4c05d6431105149a068d00918ac07b407a7ad085197e0cbe033c019f80d5c12561a12a35f90d808cc6066501a6819de0400424622e5918dc8ca70653018a4157485d6453d018881256af04446b8206d11d4090f441f84a885cb218d10c4406290bad0b964637233a80d300d7b031a218880c540ca7031483db90bac8d5f4358a33181994067a03320495867242aea585e87b947afa1ad91adc8cbf03308c86d1a4c0a7a046b0a2785cb231b967cc8cbf065f01ab80d820641578a03d3d0f54321b453f8cec90800848c4310030380c68a620546aa1af912740661115aa1a702428082b0add0cea034901a601af6063459eeabc501e9e8c5a674f048c4637219050d848d8646c3a1b110cc20cc606638332819b40d1b034a019880d200d5f0344833dc24ac339d0495acf041e9eb39f453d0235820382aea0918b3b4055d214896332049c029f023b80f540488427104738460ecec6151ecec60c44062c0bad048c59ce824ad673e8c5a19d302ae90a400486446b016987ad412316332049c03d50122124280b571eaf2fc9453d0f4f85cb2b8a40f680f4f43110175918ae0f6e59c902ae96720c5260a240488490a016a47b5c100109188b964637225b8097004b9025d01c781d340eff078b01010101e0b9e02e90c815092c093619baa14c814cc077c477b2bc519614c9dd9b9c16f03284123118dcb2cf077b216e86600333c59810cca514ee0545054383bbd66a6064158bca1b050d88b142065f8332819ac0cdb034501a6019ee09d6455d224ad129c044048bc28398637a19440c8c8e264713a1c510d920d960366036a81bae06f106ed8373c0a1809c7195ca100513540a4e44fda10a00b4c23fa09188779577a0c4f1657092560495a32fc6332053c06750359c1af6063442890121908ec265443049a5e85cba31b918deb3020567237a91bd686f646c781b241b2c0dda03780383c0e24071603720143066160641432881919650a8cbf190d81df1135431d7426f2c3ac270412310d8486c44330833280d280cf70495a18a18a5c1231658831ba18dc8a060503814140aac07794777a1cf1150e04461972019050ca232ba0200a2b3963b68deb46f7236580d9206cc0365036e81b4e04a2422f211c97a7c12310d8286c24362232fc0cc20cca034901a5019ee0a274495a11a40c502e29025121df11b768a9a04d5036598ebc123118dc8a1b02a10cad9140c0a0703bca3bbd098a2fec454d01df118ac0641436121b110cc20cca034a033dd90c42a6818ac1df25de812564fab327d43288ca8165448cbf031501e111e0c8b770637aca98650a064643892363c0e08ca8e0e2c86c90382817042e54c51462781de618de8ace46f5237ad1b1e06c906c701bc00e2407160323216f0650a8cbf17910c4f00ef8877944d5010050c50062a029521e1108fc041244c7afec863721ad81af60634461f819480ca086060c350c6e4320a1b05197e06ba06bd9ba28637232385e280ef642a10c9410aac0aae02a90192414fc3154431a23bbd1af68cbf068d0c86c0ef884c5192e22a680ef2a9194824a11685da01cf2159c8dea46f5a1bd91b1e06c906cb01b981c1e06e903720bfb189841231172e8c6f590b8c8740ef8b2221915232fc0cf012560495ac8c015748a8e02a502b390ef28dea44d50363c0dcc0dd6070781c480c8cafec426281320138e0bbb461384fe834ca1a690cc20cc6068b035f991441a281af62e1f031a23bbd187e04c504730a3a8637a1bb950ae8d8f02a72d41862d016983c2412310cf00d271714892b8637a2818140e050503bca3bbd0e78844602628bfb1153e064643892363c1b8c06e804efa27dc26f4c6a9140c0a070553815580ef28eef58dd0c7e95e2830051ded0b9746372c799197e06c117910c5140c82877c4328826a863b68d96037201c24600a04de42702c75d131cc3aa0d24062818ea2194418ac077c44d502a6863b68d961802b1d78637a1bd81c4e2f3d159d0ddb037901430527c123118dc864158bca1b090d88866106650c0140d280cf7077b2289d11ac04820495a1488128c077c424d226a8153406d857e00363c1bd42b3a18dc8532053301df11decaf141791232fc0d240a27462b0190562f286c24241019856fcc31b96276b17d18ce22ab8632006414362214c814cc0cca03be23bd919eec666631c0c6e58c806418246229e85e44892b465f823ac19d40d7b14d00486862b014c83be412310d8286c24362232fc0cc20cca034901a5019ee0532053301df11decae290513a2358495cbc5014cc3bda0c8c8550159d0c6e4320a1b050d8486c4465f8198419940cea06bd81a5019ee0634492b315184eb06098637219e119ee8cbf066501ad80d8815c6186f0c6e461f8323c0c38b04d06b7a3bbd198c05410262819d81474846909112f3818dd0c6e464b01925123c12314e92090f4495ab8a53a54329c6374b8a4627c1df20918a7490487a1298495c2a685e441df20ca430de24ac8907033c2bbe0513c26a8527c1a6055d4c4bc6374bdb5895c1b610db48db646c7836580d980dc6037401c241b9e04e4625b0d1a0360aeed97af0b97836086418200ac1000e78b0e9578c236580d9406e406ed81bc80e123115454f012690db08d8f03688118508c488a704fd0b8fc2094100561eab07e42a082a1814ee0eef5826a18201e0cb10546c781b4408c284624453aaf98637231bd0db006e606eb01c48093489c70323222a80ca209ff4320a30680d82a2b6186f0b974286016980f088c5a03be226a809bc84e04527a179817be2eee18dc8779579e0495861760ef6578a016980f088c5a03be2c33861a80ace453b89f550c5408d60320a289d5df01b061bd48dee46c781b300db00da7204f0401454702a6c093486d8436d2363c1b2c06d103650118508c4844a043d827bd08a82f4802092b90c777c31b960c8307e45470c27c1ddeb0a244a3012690db08d8f03688118508c4844a043d827bd1a348d1b465f819840d1406b60361040f0889c12311256b0855073040142628c24d1b1e06d106e3011855c8604de4255010a45c7c104a172e86d806ed0383c09348a9b1729228681b2c06e406ef8468c09c2b065146d0c6e429f0c13515749ac40304099c834c41005172e8ace542b837a90dec8dee46c7836580d980d8e036c0383c0dc80da7024d2118508c488a6020921070106e11a30270a28e917942eee09188c6e4637a29dc15760541054303bbd609a860813eaa246850729ac41825a19050da298be43140363c18340712038c2f11830e2a70c4ebc31b908c4887b04eb21a291a2c8cbf033081b041adc2ee60c83045904af82d5c0f02886717d68c0e055ac1de618dc89e717edac0141dde8f065112a2b686056aeb2061ba18710ca4babe0802b01b05672bfb11bd4898f06c7836380db006e606eb01049093489c70457026ac4fdc100518de8a9e054f82a68093486d8436d236dd1b1e0d9606cd81b400ddc0df706ed81c241c540a1a0323247ad59081126172e8c6f42a0813145fd88a9e054f82a68093486d8436d236dd1b1e0d9606cd837180ddc0ddb0384838a823460a1a032322eed0c4c28da172e8ace542b837a90dec8d8f06cb037681c1e06e4026f2468c09c289aa05dda2868179428da18dc8ef6578a016980f088c5a17e7018d10c54064157e4a1b050a24af6a09188d7b515aa32fc11acb81e18dc86414360a1b09197e0661034c034bc0a982aea172e86d8436ca1b691b1e06c906cb037181bae06f106ed81c2409bc850c04c7013b8149e8bbb42f904fe8246231b918de8946048d012695e6606d8436d236dd0ef28d8f06cb0366c0da00de606f5037dc0e08070907150bddc159caf870777a15040a880ef643232bc500ca2064142d301b050f088cbf023b033a8487c100518de89ca07832889515b42f7902a32327c23d68c9b0224a20dc0b4c604a18de8a865dd30c6f454f82a680c8c877c4647023ad797432fc19b622ea5ed02e5e5ecc049a57afa22ad7ac4305c32341b900e12aeaa0db086da46c7836580da206ca17ae8bd2839e4131572cc118508c4840147832115157cc11851b4e86cc070703c19170cbb9e0802846157218229c20942a7811540ace572b04618595a839865786468637234691a368cbf033081a280d84103c28272eeb42a08365880a41510323431b90cf0aef4465f81ad81af6061c464786348285073c82a52ee182630412830e218d10ca4492218dc8a8e054d01df15e448522465f81a510d6c0661061ba1b08ae3431b90d820c560c830d16483d061c86cb06da826304de82bc81368115e215e1b4c06da59930ace4543064683108bbdd5e0418d20c8c85c2195f0c6e457302bed1a7e86a1465f833180d820d6f0320a307c61bc18d1145686be43308d268663032580d342aea0802846142312229c1154b21a197e1a4a0a5c0621053d85148637219e519ee866106650346c0d880641430810f882a08131481d419190b8405b90b95061c430403bbd1e0c888f08c50c6e444d0256c13de8d1a468da32fc0cc20cd6066d81ad80d84045c430e2423c0c828608110d0c6e4637a34680d821049427c21128183406100320a323808c286d146d3a363c0d980df6037f01c481c1c064642e102c990b948b77160f04014230a118908a8088708250a7702a08ba88777c123118dc86080320a1b050d888cbf066501a2819ee092b443f814f84eb412310d6c8d6e465f819840cf00d160495a21fc80cc2f5c2eb410011af68d7e46bfa32fc198c0cc75ce30400435b235bd0d728cbf066303328197c06780350819c1736c19052218175a130c145a172c8cbe4332232fc19940d3f035b01ac415f6861c45df85d6826b0bbb85cba23d80a508a4e42fa06318876adc2865f019e019bc06a2040da43b458840580421208ba8230a27fd227c1b46088a058a4d628462836486d28200a11850da28d8f06c7036fc0824847a12af11a30270ab914278437b90d98369e122e84a9159d0c6f46e701ba80dec070607138139009e08ace44ab015400b94864e0c8d05e4177716d72423044408c509af164104e083648dc7820e04de86c721b291b1e0d96036881b6808c484460935048055ad2c9f0801040044332e0e82fd118f8687034693564100109188cbe033c0b5c840dcb5d48c7c23ac0a90148a16563e6e0cf0867a465f833181a0c0d5f16ec09bb830409d782002123121380937040da23b8242436196904336d19be8cbf066381b041a6c2d201575066043308682842f081b82002206d086c8cbe465f8ccf8f382dee833c092b85cb230ec637431b9197c8662465f833180d3006b6033d0361824ac2d205be706940a450e8f45078f4783a0a283c79dcb7c020042ae90c348a7e24010cbe161c081b824622e5918dc86780360824ad24ac2d20023b01528121e8676466301a681ade0aba453f019050c20061a462d8303c2eb42e5917dcb50e091886ae46afa32fc198c0cea033d2db3866501ac42eb4175920ec485218dc86ae46afa32fc198c06b606c30423c53c8445a172cad751690016050b00861c45dfad7682f005d68567237a91bdc8d8f03660b2241b4e118a12569256023b090f8342ab440487c33a92308b5d60800848c44af8b669197e0cdb0338833a81a7e1178445da16050b0084240417843c9094a08da090b048c45cb232f80cf006ae0360824ad5a402d85466f219c15ac68cc6066501a840d72058142c0230dd177e05ec0bad04004246245e11176889602528206d105e041602c0a4718242c38e81d2e118f56ac2d75857505d685cb217e00bec175a112c24ae091886ae46afa1ac5197e0cc60665033a80cf406640495a495824280476090b0cdb4338232fc199406c1035cad428200a2e5d12ec097709bd089b117506ae46afa1ac5197e0cc606650336c0cf4066421a910f01b0d0cbf066d88bb915b067885cba31bd18bc0c5f032322eed1c4e8d960e1305f90bad2d200c3907120c8d05b105af87708331081b868d01b04207c19061c4e191a08028b9747ff82b3c15ac0ad702b602ee80e520758077f83de80f7c0fa707d5a3ebc0fb00fb607db81038175e0bb605ad03b7d0b58b43a18dc865921b10d8f1b8d09aa13f70c6e43688371808c284624270213850894087b0266025e9646c23a840dc331c677415d040dc3ee9196c053002850b3ed0cb810064389238991b1e06c90368837f80e1c0461422b01858185605c80b210b9646372b3640f3c8a061654a2fa80bf40bef05f581f390bac85824357235791abe86f9437d232fc0cc20cc606cb0366c0d140d1b06c3036981b96046142312138109c2844a043dac91854d026a859a285420567237b90d980da759372cc70567237a91bdc8d8f036601b601b4e049a44550461965ea22a808c286d146d32363c1b2c06e606eb01b908d4418580934acb4436c2363c0b520dc6070b017f8270412690db086d946c781b241b8c0daa03788137911fc0a2e149d079e565282d5c3e7422382c441694593484320217048512dae9d820862085b13b025b5c40dc1158230cab583cf42e59456a090e431a233a9248e0cbf0af1919184bd0131409980f2a481f040f0320c13205ddcb0f8209410051b1c06d802092221c24d41070106e146a17be14a6136c057910af06da0370045a024d4100508c486d143692369d1b1e06c90366036380db00dbf0389036e81bdc0e0e02092401858ce049a454d823d8c46c31bd11b62c604250816f0159c854e0c8d0c6f4251217290a8a4592132c0571107d0917447b049a845502a6809348542159d040145cba18580d940dae03720377c1c2e041244c78237c09c291a3026f2245d0bfc8a4705e5051c9620048c85ab8f6b84af0256c495c36390d948d8f06cb01b448144b0c020041001172c8c6e468d01ab80bac90d703010738027d42e5918dc8bff0300061a84dda33183424123118dc8fff156b22d9c0b680e5e03c301f481fbe87f1048f812480c74063c15a98ae9d183c061115f60b041319c1001121e84884fd92b48857b0afb516560fcb55f9a177858108ada4405040045cb22bfd4bc48d3f435021a8908041f7f065f81984198e26aa468d0335c1afe0aae0e9ea11000c6885e24a630b9642eb286000d5c8aff465f8d3f88b5861c95ec01d1512be22a305cb2af740bac86ae46af232fc0cc20cea034f0243d16762bba0800a72c42012637865f833a8244411644c66abd042ef0af4915ee892a4bd28aeb40a9040045cb217590d5c8d5e46afa1ac5197e066106630332819ac0cea067f834180d1406b6035d035ec0d3c06880332018710c688af710e027ab9080404260427079dd09c484400487226e8155c09db451309878270a468c17f62eee08008b96430d21ad91adc8d6f435ca32fc0cc20cc60665032f819cc06810687034681a7606aa0357035dc0ce40d16033b01a100d420d7e0338018d156d88bda02eb217780bc405e10311026ec56de845915ba0206d4bd226a24577a1550155c0c5a059d8269c121c84f8420b252b820021008084c2b07046d218683a2aad61165616060800ab5c462b83f5956c4074544af8243d569c884656ab045902d483ef915fe8ada11010fcb85cb217590bc20aff4c670745531ba257d494416a422f03efa55d8218f568f0bda172d09ae026404de862b818b023cc33181a9c0d6f02cb0c378ef9081b820022e590bac86ae46af2357d0d6086b1465f81984198c0cc706650332c19d40d06034c034fc0d4c06b6035d035ec19b40682068d81a501aac06bc034401a440cc80634558b0206d3be4048844872257c0aa82b1a1183a1484134e89bb425f0c4682712273c09cc2180106d040047ff8abe055ec926d055d285a012be1fb215838ac1113d6089e02120a96861bc1001109c099f323909f6461701605319c10050e248e2746c7836580da206ca02312111420941550151e7dba39de2aef0487216780c5c899f10e08522820021094108c412608008b9642e601778177c251205df818d11f968d7b465f8346855b684021396215503a7a98ce4bd20fbe531ba2b7c096c7d8e0800848c45cb231b9549c895f02aa02ab8095c2a581542a205810de0438021c8399c100c040609328aae1557c85cc05df0303933a431b945728cbf06bd818d1191e8afe172c936e154f08ae5197e0671067f834180d1406b606bd858f413b4061a431a21759457a862106af22368098806610487226ec0d040d1b34190b9642e601778286286111547232fc0d821406031a2a3550d7c8661035603ffc2dc417f05ddc2e591ffe06a6035b035ec0c38863442f0897a42cb42e5924ac8678433d233dd197e0cc60665034fc0d4c06b606bd8357c0d880634553a22e68a46c1001172c8c6e47ff8a98d17fe0c8f0320a18a40c5405d643e8215a00ad20faa457f816a47cdc1001172c8fff030d218710c2210d742b4015a415fe165a1b1e1c4a08008b96425c012e40e3c080f0c23a49590c2211120cf3040045cb2a91d0808080f05cf0174948cc2e5918dcaa0a15140a8cc54068600030102e68173e061a54bd21ad91ade8cbf0663019d8121e84884235294c82002123108700439073382018080c272c148ca307823065cf20800848c45cb231b91ffe0bff1501a21bc08700439039922018080c272c148ca30782e788d7b46bf232fc198c0d1a066f013e5116c099b038d212d80a1417300e59040045cb215a0080a040802e7017453e141001091892650487a122153ae846a046b024dc0938272c14bd230782dae081b4212821180c5229e354f6232fc1a3429e809f30c6e46bd818d1191e9d2618dc8d0e0360813890c1019062c7a861a465f835b91ade8d1a03308331809f2868008d00261d4e4c100118dca99254d58a7084f9a1bc10320aa5150c4027c6420b0106052a20d0e03570138921ae09db430d241e868b4100109188b9642a906df43448163b0ae706edc1256a6d402712129411d60476040da272c08322671115e817590c34a2b60d5d0c6e52890a67d192c09ce0936a3439197e0d2b06bd815010a2418d209188b9653e68a62d197e0678068d01ab8125685d6486b81528094a5bd652dea98513e68a62d197e294c46072979863721a601af60aba431a22a5892442e5918dc8c9614bca32fc0d740d7b031a21448177c311a108c206e52709d8209188b964637219e00d82294c4495a19050b9804a529ad0400424622e5952b09a240495a23a8094a08eb023b04db852ba8cbf065f0a531103685cc020ca6868637235ec2c7a06344324a654863729f343782064154a2a188052988cbf034c058f41574854a48f9048c433c034680d5c092b486b81528b09418d11af686be46bf232fc0cc20cc6033c01b180d34176615750400420622af820022e5918dc880f02040a49d17fe0600063b818690d6c8d6f465f833181aee06760fd9090f820022e590bac926506af2243d0cc204250477823b8108c0d1b035e040f831741001172c8fff1464215a015b4290513b0212e009720e3f03a703bec1e1c0789478b03c5c0f1c2831541c2900820021231172c8c6e420527bc820021231172c8c6e47ff89d8112de04b8025c81d381e1c0789478b01e385062891a142022a38152c28e750c6818d1191e06414b1b274986372a3300c3886b646b7a32fc198c06c1033b035f80c828488431a2188408d20c3f077b22999430431b90c688d7b435f232fc0cc206c103630325c320c3c1916ae07814595a202820021231172c8fff13e1225b812de04b8025c81c781c7e074e077d83bfc1e1c0789478b03c5c0f1c2831448d024d850702840454702a58151e077c544f232fc19d4068a06bd812210c688469046b024dc187e0ef6480c8299942e4123118dc866c0673034680d8206415444018d10d7ca2b54330824e80d8c0c97544689cf141cc30b816ae078151c502cacbac431b9187e0c8f0324018841dec8531143b8122119d686764330833181ade061c541ca2cacbe0c123108d2093714300186913dc28620487a33ad0cec866106630345819bc09d7045b03bbd1e0c873c4284012d8be6c11d0509e11e61adc8661068b0275c1dde8541028401314147486ee46ef2363c0d9206d80389037ac214464da13dc28434663033781a2e08b604eb81cf11dde8f06425b01424cd641a8416760aff50730aba434c232fc0cd80d1a1183a8a8c16ae1e0609188c6e42a90127014fe048854050cea82462a08c0c688d7b4360232fc19940678068d033bc1256890f42a5012944f7c123118dc8c3f14090122119d48676465f833180cf00d1a036081a681256854a027c2686855d431b908d227c613eaa29dc0aa405121403232fc1a3406c1090004f88246231b919b60cea069581ad8121e854053fa019050d8486c44330833281a360cf704f7a1294495c123118de865103080186909f0860602750346d1e0c86610d76019e42144092b44a301294093488b605bb81cf1111c04a2436e236f91b1e0d9b0389038bc200c06500c8d0c6e53e681905152c0610055d213e126d21a62091886c14362232fc19940698067ba74c8637219240c42275311b50400424622e5918dca7aa440b010e008720e6702470175924ca14d603572357d09108cbf0663019c41af60d86031a219050c42236a0800848c45cb231b94ec0856902b501ca80f000f7b03eb03eb84eac8aff539e22cac1a7e86a04350a1a891a8c874147cf232fc0cc20cc60663833280cf00681068d035dc0d00069606bb01a681ade0cee06bf81a18121e8488431a29dc01256854a0475811d8094a0aba4317219240a2406100a47a15010c3484e81377048c46372246811ac049c062322ae90c700c8f054781869332a07b444f50261c0a1464d608008b9646372206d197c9211465f82ffc0c0006b60c350fff07d522d5c7cdc12310ce28672465f819840cf006990495a152855d411d932a433a80d740488446b0c468246235bd0d728cc60665019d80ce00488449b88bb85cb231b90b02a415469fa1a850d448bff065f83318198e06c106b7835fc211e12480c690b9642e602e68173605ce05cf01778455e26d1092384844121e8488537489c1d0800848c4203023bc11dc26d4424e09c2c0c688d7b435f235f9197e0661066301b040d8c069a247d0b96431002ef8378299520800848c440da97a44c6e8438021c8123808b214d6137ba1888280c88da4360a32fc338c31b91ffe063446bda35f9197e0cc6035701b041a9c0d6f0871a1905181c9a92172c8c6e42f082efc0c688d7b435f235f9197e0661066301b040ce406ac036301a681ade123e030d2184045861906080084060475247c820021231172c8c6e47ff839781fbe891f031e09aad0bc20bc6031a235ed0d7c86c0465f8198419940cbe0687034681a3c06720693033bc1036890f42442109411dc0846050b823690a288552029e01388824c98c94d4e090f4477a05485ab83ef93efe85120c3486110b2d040047ff820184d36268647efa12d9337c100109188c6e4535814d814de0491055d21a610d348cbf0663019b00d020d1a033b01a10460e890f424421484f174100109188b9646372491c121e848842350106048f8854a0252823ac08ec267145df030384a2406344a6b16388b1b064193152188132fc1231172ca64f1315218800bc4263309238570d0910846a123e21528094a08eb023b099510c20061a435b235bd197e0cc60340834680d0809bb291f0c6e4320a18b90d8486610d790b9645df0303c181c0634435f235f90d8086610663033280d2c069a06778122108d408d702a002ae90a94247c47df23f2d15be7d8e1ffe2601131223f7d16ae3efa0800881b465f232fc0ce20cea06bd88b3c244410010c68a62043602106019948f321ffe261c074322d5c747418d1178e86be43308d6687ff8257c4c2e87c545ab8f7e820021231248e12110487a1221103684160235091f1094a08b6466da33790ce08cbf0663033280d820d7e035c8523431a410010918886f021c010e40928092a038d2257c116c8cdb466f232fc198c06c106bf0501831a4332835cc123118dc849102a50227c291e190609188af611c508a8c4bc48494049522f2820022e591ffe24744234891e84b348826020b0106011ae046a12c4a932d19d48ceb433b233b919de8b66039803afc1e1e07c407d383f7d0fe40fea03a2a3f2d1eb68cbf033083318198e0cca025b016e41a760d1606b781a880d800aff431a215c80af08bbe0285031680c348f6f460d096a44b508a7702a0a09392a0a2028200a8dbc4a488412422a023e808c086d143692363c0d9206d806dd0128824d4100110368cbe4330232fc0cc20671069f835ec0d3c0aff431a215e10c440c5a046d212b8f284100118dc8fff041301058083008d702350932d16cc0640039803afc1e1e07c407d383f7d0fe40fea031e01d151f968f5b425b016e44a1ea5121291018d1187e252a0487a2ab84a620aff42b909579197e068a04ed83cb90a140a662f5f04014687034ec1aee04e242bc2276d18b40d1647b7a19841adc061a460d0142841f6a54111b78949108248454047d011810da286d246c781b240db00dba471904014447016184a6c8d9603650104908a805924230a6c3c37f41b681bfe049a44558592885185ca869fa1a81197e066106870345813b6138a08e8050a102a231681edea03c0200a8de85cbc35ed0d7c8d7f465f81984198e0d0e069d834580d4404e2457fa276d0af08aae059d890f85cb22ef8181e6dea172c9f0b465f819b00d020d1a069d835dc08a2250345df08bf831a48bf80c688c3f1279a1204460810494547879411ede866102988199819ae0d1602851ef18487a1550155c04fa460d018d1187e24e5057fa1a810cc20666066b83458fa7c10050ae405784f87a16700cc20d1604ed03cb90a12088f02a088dbc08248454023021b450da48da646c781b241b2c06e6037f01ba448fe604a09188c6e47ff891f114d40a6b029b029bc1c9c075603bf03de81f0e07c547c7839fd0f8087a8425b08da10b7224af465f835ec395e0634461f8299919542e590cd80d1a0228813e9183424a445df030b80c68956e0b03249f46bfa331c0d44249415ff0634461f8925015fe86a043308345813b4050a053305ebc793410050ae41f0f43308345813b40f2642848223c0a82236f02092115008c086d143692363c0d9206e6037f01ba409c8059242c284f2824624a94495c123109220492095284844248e4bfe0800848c51fb0206d104c246a42488124812b412470911048c4637291191af68d7f4360232fc198e0cca0336019e00d020d1a069d81a8819de0581424422439165604ac0557012b845fc90a84855829bc2b448b66039803afc1e1e07c407d383fa847961d1609188b96463723ffc0c688620031102ef80bc4241545958907119d48676465f833180d820d6f030d218404844064145b301cc01d7e0f0f03e203e9c1fbe87f207f50247c0e8a8fcb425b016e51f7c123118dc8a6b029b029bc123c8c7a0910890e425601550155c04ae1202241382c0a45a830e4123118dca40e453784a9497fc31b948128cbf0ad1231e918f4332c19ac068a041b27ba422143ffc16cc0730075f83c3c0f880fa707efa1fc81fd40f5b43a2a3f2d0b728e2e197c8660465f8198419d40d3f034f23bf85cb2209847961f0b465f819b00d020d1a069d88bf80c68862205df017881eb6a38b0487233ad19dc866106638199819ae0d16034281a88106c89bb057fa11090af089d7462d01548134e8c1e19de12221f9685b911dea35ed1afe86c0465f8331c19940d3b0351033bc15fe91d5121d040145cb218d10c440bbe02f103d6d4716090e4675233ad0cec8cee465f81984198c0cc7068f0349c0ccc0d6f035102858106c861a457fa21ec13d404f402b9014880a140f6f51b78104908a809ae0230288090da286d246c781b241b3c06d806dd0215d11f4059a1195849a823a238782ca04c0522d4160640a8840145cba316816760f6f457fa1a810cc20666041b221ec0a14236f020921150135c04604368a363c1b3c0e0f042ba15e45ddc36390d948d8f06cb01b70227a88e6465704004246231b91ffe22f24535029ac0a6c0a6e053781c941c9c075607bd03e1c0f8a8f8f07cb0247809220c7a025b0752c464c8469119e235ed1afc8d7f4360232fc198c0cc70665032f80cd80681068d034ec1ade06850351033bc45e8206e0c688c3f031101ea10b7205a60c09236580db40dbb03830389c200c05ca45c301269111c05420945068a04eb83c990a145ebe463c8cbf0675034fc121c8aff459d816983e141001172c8cbe033601a041a340d3b06bb8206d45fc063445df01788460ea3040487233ad0cc20666066b83458106c89d7088509ef427c21844228c14840c5c89a7459d826ed22b42bfe1afc8d7f436023318198e0cca06b781a140d440cef098087c9457fc100109188c6e47ff84844254a1247097fa10e00872080602030123829ac22d30244224390aa80aae0a18a184445b414060a5706418360a1b09197e0661069f81a7823aa2bfe459c8cbf0338835ec286418d218dc86c10a03019050c688c0e035f219840ce406ac036303ffc11b485b8053d8c97915e85cf0a18c31b90c2010d748860641868d01ab821ae13ea197e1ada1af686c0465f833280cf00cef4549040042462205c118e046404930249c1d8c0ecb2d71125309300495824441001172c895f05958219c444a8568112508a140e44077903d083d1c0f4a079c03a8055792dae16bf51450206d3cee084602c0245cc8bc410010832082f0244245d045dc10010918a2761138a10e00872049404950399c0e6c111a5122a3379183c11962e79040042010225c22f09fc00cdd0b9646372895c0c688c3b112d8122119d48676465f833180d5c06c106b7830dd0c38908f03000435d191e0efa03c30641820021231118e0419446904004246235f90d808cc606650337819de08bb4487a1221105e046444690b9642f082efc0c6891820c39040042462102808700439024a024a81cce111a4a6b0336d0ce08cbf066501ab80d8206b921d11fb4020021231197c0678040da3be80f0c0ade434e219840cdc109e045da24dc495c100109188c6e48e5a46710b0284a5021c034fd0d4086a14351232fc0cc20cc60663834b819ae0cde034d035bc19dc08bb461ba187109108937032901058110c84ea055d214d80a4009ee0a990400424622e5918dc8fff095b278b0391e8b6605b3816d01cbc073003af03afc0f0c0f0f03e201f481f4e0fdf43f881fc80fe80fea048f812480c74063c03d0a12d8402aa08310b308640437e05d64357235790d6086b1465f81984198e0cca0675034fc0d6c06ba06bd81a500d3c06bc03488199015fe9301031a28701429204260fbf818b9121c912042880a168efb0400860f086b8172c862c05ed02f6c15fe8d3f4350a7a3d197e0cc602aa019b01a340d6f0d5c89f682bb0134042920aff47eb234fd0d4286a24316032fc198c0cc707b7a33381a1c0d1a035701a6819dc04e24f32286190c0c09ce02850860443181ae24427a2238d9f4860118ae81520c689fc00d7d04740240880f015749ae245472017820021221121c8554042309f6854da017820022e590bac86ae435821ac5197e0cc70665033a80d2406ba06bd81a440cc8063450b40206d08320488448722ab83a208a3e142f040042011fb785cb217300bbc214c42f082f18177e0adb031a235ed0d7c86c0465f8198419940d0e066b819c81a2c0cef02712110013b68aae029e0236824447d8c4266a0544575823bc15fe859e48408d3f8675233b919de8cbf0663833281a3c0d2706bb81a880d800aff431a22bac0c44062e450b112082002100541808cbf065f034381a760d77040da1389104c04c10314083ed19d68676467721984198c0cc706b3035bc0d440bc7498082bfd187e062202bc23d6d0a14059c062d016e414cc0f6f5029a841808c288ab022a0104911fc86c843648daa8200a1b451b4c8d8f06cb036380db0181242092239811f4126a0c5020e5433081a801adc06be057fa4c040c688578461f814280b380b3b0487216e408d2181246cb107c8230a118911564eaa1a2c0d6605e3a30fc0c440f5b42dc81428418e8aae04eda41850da286d246d3a363c0d9206cc036c01c000e2407020707040180b9485a605c302cbc093488e6166f090f423a016981fac8c5a07b7a14c5029c2e5919ac0671067501a281a7e06b606bd82bfd2602061a431a227a813d604f4061f817880c440f5b4533014284124a09e43308343c09c4a0a204eda2ab8413e243e08008416048722ced02a410010d3c0578462d02cec1ede9e50448726530155c041604ed8f2e82002206d088008da0330219890cc8848843308331819940aae068d81a200d62408e172c842e021904851197c86604331219910a140cbf03308331819940cd60338833a80d1406b606bd833681a3606bc034401ac408801301031a2138908a20628061f880b90b9805de05df017880c4409db47ada23680b720aae05330121908e82053462d016987eb42e5d1ede862e42ce080f008c486d14369236991b1e06c906cb01bc00e000e0f038101b90165e0bbb459ba26bc234685180a53040144470111433588a9b024d21b610db48d8f06cb01b440d940461422a04128200a2e590bac90d70b1ea18b018ae0bdb04fb218181ede8fd645470805c35c4888e022281269335886da423f036580d94104a092c08fb33591f9350038802524288afa065f21991197e0cca035b01ac421ae30de3f8e1fe7400d0adb3f63040045cb217590d5c8d5e435821ac5197e066106638332819d40692035b01ae81af60cda068d81a440cc81301031a2206d08a20419020d01221188c8aae0513a712082441001172c85cc0fe521064105e041a0fe88122119d48ceb4677a32fc0cc20cca068f073351a4c0d7603600154820386e8a0aa80aae0e66a32fc0d140d670877963d82002206d3f6832fa080084020fd887edd183c04d00fdf219840d382b7a08008ceb068d813e509f0884602aa090f85cb217590d5c8cbf069b8ade84771f6d85cb231bd0bc20bc605df818d10d7c85b903308335c1a2c0440027603cb90a12088f023121b450da48da746c781b240d980712037e03838200c0b1642e52305c8b241001172c9eae42e6017783db61f630fb6210083efe1d3d4ea5a34691a368cbf0330835ec1a3e063443110a16820021550151e1f74057fa109815d6090f4675232fc1aee18ba1a7e86a2465f8331c1aee0cee0487a23bc317410013e168cbf065f019b00d020d1a069d87d8040dc1818181e1aca1e5d0b964fa682bfd0d4086a243308331c0ccc0cd7068b033b81afe0634461f818880bc40f5b428502998f78c2e593e5a8ceb433b233b919de866106630331c19940d1606b781a140d801301031a211440af08c5a061f818880bc40f6f47ada26ec0a6209a70285027bd3298055204eb8f2e8f8da35f91afe8cc60663835bc0d0a13010228815e108008c5a059d8243d121c8554020c0459c824c2e590c688c3f02f1016e43e1e866103330335c1a2c1ee90ec50f2e8683835b8137613013dc9040045cb2332c19ac0cea068301a281a7e06b606bd82bfd26020634461f82ef80c4405e207ada26ec0a140a660f788206d0cc08661068d9ee48f7483cb90884088f026281504106c84692275040042762275d082c0aae09110cda034101a7808a20578462d07941134e055413df0b964217010c824288cbe4330219890cc8850a065f81984198c0cca066b01a281a5606b2035b035ec19b40d1b034401ac408801301031a21144187e0bbe03110178809d80f5b42a003cb914cc088f0ca6011891ede8da6454783658204684cc20dd0b964f4da10b824288cbe433021991197e0661066501ad819b40d1b035884c0408a205d6486b82f6c27cc2e593cde9ccc42aa02a3c3d0e1e504330835780bac9e8f05ed0aff869fa1a89197e0cc70673033b8121e8c5708f3040045cb279dc15fe8d3f4351232fc198e0d1a0357033b80bac90d70487a1340108c13e608008b9642bb010980bac890f4357232fc675410013c9485540547879793cc886ae465f833a81a7e1268121f0b9642eb2435c0aec061a48b50aff85cb279410cc20d5e02eb2435c2c7a861a465f835bd19cc0cc6033b01a84f26c339c19d606a00487a2bfd167611e608008b964e66a32fc19d40d06069f81ad82c7a0aff4980817591abc86b143308332819b40682068d8199039de10f642288206d18b40b3b04f7a2439134e841813770400424622e5918dc8fff0535029ac0a6c0a6e053781c941c9c0eaa03ab03be80efc07bc07bd03e1c0f8a8f8e07c781f281f2c091e0248831d818f4079c425b074303a621df10e66a32fc19d40d3f035b01ae81af6163d0980818d10bac8d5e4358a198419940d1b034f0199024280aff4e77815e11676081b44872235c62342e590b9805de0ea58773d08641214465f219810a140cbf0330833580d1406b606bd833681a3604400980818d113b40451031103c9913de87a844478131409980a660231213792262369a08009d630ed5235ed0d7c8d7e46bfa1b01197e066106630331c19940cbe033601a041a760d6606b781a8819de081b498082bfd08a2057844f7a76b8178e841804bf8243908f0269e172c8c3f02f1016e4ec7c1001172c8634461f818880bc407a842dc875d9197e0cbe033601a041a76081b4ec7a19841a0e06a006b7026ec15fe93010228815e113de8c5a134f0666066b8345813ae0f26422101424111e08364231211a40da286d246d3a363c0d9206cc038001c480e040e0e080302cdd0b948b3e165f0b9743450275c1e4c850a05330223c098a05410231244e90da28da646c7836581b1c0e0f0372046405ddc2e591a34868e465f833180d140d3f035b035ec1a7c0aff4980818d10af08c3f03110178818b407a844eb83d991e4c85310284994c820021008085c1d3d468d21a39197e0cc6069f834a81af40aff4575844803174100139de0aff435021a890cc20cc70339033b81afe063443111d1c820022e593a3685e105e302b6c0c688d7b435f21b01197e06610665032f81a3406720693033bc2428081b428a02368e89c7335197e0692069b81ae81af606344e880ade848722118084a27be08008419020d0289c623410010c0c1cc40e6627335197e0cea069b834fc0d6c13010e762307821ae8c2e06af21ac50cc20cca068d81a780cc8121402c0273bc10368578420c82cec487410010848084e13df040045cb230dd15f41cdf02eb250c51abc8661066d0346c08a2884709f1040045cb2315c0c580bdb027c2346d0d1c86610663019800ce81cd142010ade82002206d08f20419121d1cc9172d0b964e57a32fc1a3406ae02eb2435c17b613e2172c8bbe0607817800c688f26435f21424111e06610231234980da286d2428a0363c0d9207a8437301ba40a82429208008b96469f81ad81af61301031a22ef839328bda02eb235790d6286610665033680cc8121402c0a30b82862842408a30aff457da10b824288c2e03302198419b40d1b022884fa820022e591ffe19104567815a00ad2056a05d581ca00e540eaf03ac81e001ef60fa607d521f581f5c07d903ed01014081005ce02e883ced096c1b3d4dce06ec0384c86060d66070e9197e068a034901a601a7e0d67035b01ae81af60aff4304a4c040c6884e604e781428388e0aba492b2241c0cf2867a467b233dd0cc20cc6066383328188c8cda068d81a400d1206c40513a1144208a851e142f048c463722a38152c0a8f0320a1b090d8886610665066dd19ee093612570c6e4336019e00d020d1a0360849580c828a96055d21a691a6c8cc6066381a840d700aff4980821a808a2523e09188c6e47ff86f0437960641464706f85197e0678068701aa81ab40d77092b024ad09c489360e0282ae9151c0a8f04f5018691ade850a066301a8415f68594031721700336c167a09188699434d21984198c0680068b019d80d420d7e057fa18d110d4062103d52261c0a140a6604eda16e410f609370231212190da28da7423a0363c0d9819ac436c0383815760560024d245542e54335819fe068a034c034fc0d6c0d7b057fa18690c68886a04f5018841574898702570495908800cf644ed8331c0d12138a0d8286c4465f833280d3006b6067b8186924ac09ea15750a960308018690d6c86b8465f8331c0cf00d36092b0aba8637234390d128cbf066381ad81b0e480609189b7d0dd0868901256853e053d0138934148d0e4330832fc0d7c06ba0623063484e7013890c128d0e465f8d678246225181234095a02a506d9536fa1b8f4303027380f28850904479ae28dbb218400c3486b646b7a32fc198c0681068d01a8415fe886a03150523d0fa0844a028501704c64c31b90c920a7e031a213891af68cbf1a1d0c6e4320a1b050d848cbf033081ae81af61a694aa106348231212890da486c91b75049a45672453c36c431b915748698434ca1a691a6c8cbf033083318198e06810687034680d820cd70340034580d420d7e035c0138908800aff431a221a80a141b4504eda1869130e8610031086418637218180c101ae24320a2238291e9b1209350c6e4d552181835b2894604ad01528364a0aba434c21a69197e0cc60340834680d8206a10d6602bfd15f686414435030b818ac446e18dc8a77064b06c380c8286c14361232fc0cc20d3f068d869a515f68469061706bc809f4849a4285011280db0846146c786d183288184035fc84690d82219840d680609429e06c003d54123119d60d1b0b0904868637a2398d7c431bd34880794429e01ea935e4049a46dba6bb11b360e2a06270646844702ddc09448b16436f21b306fdc31bd0db08db746c78366c1c560e2a08030191916ec194208c486d143692363c0d9206d8037e0126916ee2c5a09188c6e4d5c219840cf206b403610495812569acc0320a18250a7c6b120c10079442848223c0b720462458b2455836942a580c200aba434c234d9197e0cc70336034680d7004fa49808451866d01a081a3606a006b702bfd15f693010435030b808a21758427d22a3c4d3c6a11155c04ae04ad049590cf08679465f8198419ac0cff034501a481a7e06b6022002bfd2602061a44ed021a8120c09070c23a18400f2889860c91a13300a3c050904478289c08c487aa46d322998098a44ca09188c6e4cfea29dc0aa41a240d13a251812341a580d2f069a50cc20cd7068b01b0834c804400320a13b014f6079443d521424111e1a4449eb8462867581af0090c88eb023b062e863721a000d840641453f029ec262412310c20136e430d2129422f435be09188c6e4234868e90cc20cd70340034580d8404400d2201e5114fc04ec429e01905130e936e443501294ae1c1424111e04624368a1b491b1e06c9036c036e830ee126a18dc86a006b701af815fe861a431a221a80c2006490289019050d828cbf066b033fc0d140d2b04c3984e824626861093824ae18dc8678467ba32fc199406b606bd81b100c348634430801924320c68290cc20cda067581a081a360d6e0244212192602086a0228827bd0a42269e09188c6e433c835d80d84092b453d029fc0c828610062301869230418d209188c6e4ce682ae90d308699434d234d9197e066106630331c0cf006c1066b833e80d000d16033b01a841afc06b8057fa18d10c34886a061f818400c82850a0310819200f54898705330275c0f288441044781504098a194c089d21ed108d20486449f023ac495c31b9151c054a054b02a3c0f68998b428506654333e19b5449b066dd0cc20680068f834980d840987450b819050c4228aa324684743359048c4495a19e1197e0cd6067f81a28088009da130d04014c482363c0da204624230a111411560454024d210490db48d960d95199a433081a803246848215ff048c433c81a00125688d6130f086a057fa1a851a8c8cc60665035bc0d0c061a427b09ba8285031b9326a194743308339c0d7c1923431a211d008f28628061f816700a64196f0320a1b051b0c8cbf066301a280d24069004eb840700f28994c0f55048c4637218840c9007aa42dc865300f2889d7434521a31197e0cc7033c033ec1256893e449b021ec227a846246cb01b451b4e86f20380838181b1e06cc029422cbc166e871206f7028bcc9b4223c0a8204c50be6a239889d434581a3e0d2604eb840700f2887aa4447815040a6204624368a369d1b1e06cc0389037b8200c2b3a18dc84690c9502bfd1a7e86a0465f819840d8206414299191b8637212080a641923433081b08323619061ffe0d5606ad835b80d78130102e001678317412310cf20d160363024ad13ae1766446b01e51187e17af0f55040045cb23ffc2ea8896e04b7812e0097204ba038f038fc1d34074e03bca3bec1dfe0f0e03c4a3c581e2e0f1b03c701010101e0b9e02e9012d82f5806344314030fc316c18be0c6d018690d6c8d6e46b7a32fc0cc20cc60336034681aee069c0350813e12eb08a960547816500c5c8ae6056f0afb86372323c0c828a96027c234691a368cbf033081a601ace06ba033c8182524ac0aba429e0c468230a1b451b4e8d8f036601b600e240e0e024d2401816ee172a0d8286c2465f819840d6c0cda068d84c04bac4123118dc8c1a030881840307e8cbf066b033a80d140d2b034c0359c0a1418470c3b2323c0c828609436121b110cc20cca068d833dc31160aba480ca2a3810f604404231224d8126e06d142432363c08e806d806df81269170c08ab12af048c453b815480a7c10494495a1128128c04a50230a12190da286d242348363c0d9206d806dd01269111c0b770945048c4637261a90aa406490c2701905090c86c24330833681a36608e18de89d7055d23bbd151c0a8f044781df108c485320368a1b491b4e8d8f036481b300db00712038c01bf01bdc1006056722a1c2328049a432322e1c657c123118dc849c032481448088004ec0a81055404ad049590cf28661066d0346c08a2412609188c6e4336033980cf00d1a06938353c0d540d5a06bb81b0424ac064146470323c0c420649032402cb81dec85b90bfb86020121e8488423486084209284a508a3048c42a502a3c12568479449b016701676180f04eb83bbd0a12088f089ea36580e020e0605978b37868b2345d0cc20cc60350034e815bc2bfe09188ceb433b21984198c0d16034d0275c15748eef42a502a3c0a12092b43be22998126c5f360918850a053305fb42092845144a7812942f7805220c5d048c4637a3ffc0a940a8f0495a17000ef8862e449b05ef1090417cd0777a275d0d188cc7067d824f910f604624368a369d1b1e06cc036c01c481c1c049a480301919170e172a0802888f02a081314227a913a46cb0239c0d9406e40209226b826f4335c19f40d16049f2275c220c16790af8061c46b7235bd0cc20cc6068b019d813ae04864777a11a4111e05410262913a8246231b918de8d7b435f235f9197e06610663019b00cf00d1a0360834581a4c069a06b7849582602050a0bac218400c828c8e0bb085dcd151c054a02a902a3c125689d703be224d81dde888f0231244f50da28d9606c781be00db00dbf037f01c480e30049a480301919170e08ab04aba23e823dc1107447d857a8824a2ae908940a77053f029ec08c28eef477b21b450da4888f026294e08246215280aa4092b449d0c97863721818191e0c960304014501dde8ef6444797148246213e509f0894e08a30400424622e591ffe16300b882102408700439039121cc90e6c08060aa0a3078096c05cc0b9e235ed197e0d1a027ca266c0a145cc2172c8c6e431a22f6c0c5204f9468d2346d197e06610b1ea1b08924431b91af686be46bf232fc0cc20cc6068d034780d8206800693035bc09f4861a454b01548151e06060320a285c191e060804c301c810a28088f0723a11890a8204c5087506d2820021231172c96c7421705b3c2c2296d7090a2231c08c8049003a824994183c048642aa05bd11af68d7e465f833180cd80d1a06b784c0408a20bdb13ed0b9647ff818d118ae0bdb031482f682dc48cbf0336034681a8e06a406ad027d9160c0b7f09308451863721ad82c7a93010647819050d848661066d0346c08a227da18dc8cbe4331232fc198c0d7b0b1ea361892542e5918dc8c3a0765818d124288d7b465f8cbe85cb231b92d5816bf0b08a30e81d9616b50c690400424622e590ba016b7446381d4124ca243a172c8bd72d5f0d7b4360232fc19940678067796ad89298498024ac243e0800848c45cb211902cfe16114b2f217302d308cbf0675034dc1a7e0bd705ed0494c15fe925602442106456f431b9197c06780360849582c80126002442492909188c6e435f235f91afe866106630331c0d38069a0351049b0125684a6055d23258b18c1001172c8c6e461d02e6c0ba007a5431a235ed0d7c8d7e46bfa1b01197e066106630331c19940cbe033c034ec0d380d6f0351033bc24ac13010244249b0214084760475015e0931c1231172c8c6e4b08a17302c76963d465f832f80cf012560b200186924c00d6e46b7a1ae10910866106630331c0d3806a106bf034d824d806344495a1924094c2aea17ae2e5a103688ea12570b96435b163985cb258d417ae186a0c828d7b465f86c1863721ad9197e06c103148641824622e5918dc8bff0300018081cce0ec605cd03d1d0c3486b646b7235bd197e06610663032f80cf00d1a034e019d80d421214092b0243d0910926c0495a1298094a13ea18dc9541039101d402abc95e3031a235ed1afc8d7f4360232fc198c0cc70665032f80cf00d3b06b501b041ade06a206778485024ac090f4244257c52bc80641430921650848c100109188b96430d230dd177e0594057fa10980af0881b423b011a8495c307cab8c1001172c8c6e431002ef80bc205e2031105738242815c34ae28206d084c0aff469fa1a85197e0cc60360835bcae3c31b9197c8662465f833180d6c0d86030d21948320c1001080456b618dc95b7465f819e00d8212560320a243d0cec8cc606b78194830d431b919d406b60487a186924ac8652067ba190519941b1218dc95890acb85689197e0d3f035b0160515fe861a42ca15778246219e01a7612560495a129808ec0aba434d233180d4249f618dc84ae02350122119d48676465f833180d82069a06b78190515748caa0c35048c4557056010938093b0244220d919d686610ccd0c6e4ab6818690c3885940ab8a32fc1a7e0aff459d819480af08641434f21984361431b91ad406520c2511c51aff0400435b235b91ade8cbf0330833181a1c0d16034b019d8138c054042442105827641231172c8c6e42eb21ab91abe86b1465f8331819940cea034c034dc1a7e06ba06bd819e80cc80634492b04850121e84884936024ad094c0aba43248144862343ffc254a12650908854e80e64076125ff0400424622e5918dc84b60a2b0522c29a884090437021bc08700439071f01c980e6808060247053580c82951902eb21ab9197e0cff0345035ec0c68862106478192428d689da098914060607018d11af686be46bf235fd197e066106630331c1a3c06ae0340034581a4c06ac06b301b180d340d6f03428438d29c894f5443502be8120c048205e3a536013b40aba426122a3c142e28aa1ffe14f002dc051ad29b0325e1376897e04bd825e81c8e872042a081424111e04624368a538036943ffc29b8090f455714a886c781b240dcc06e92267086a057d02f1d29608a7e053d84c2854b01840a18c100109188b96463724bfd118e046402330201c101c091b024802439090c886a02aa02ab8294e8cbf0336034381a3406ae02eb252c00c8286100a5a235bd198c0d7e0992063489808186908a20c0f22b10fff0310030380c6886be433081ab00d8c05b8192f0b96463723ffc0d6c0d7b0980818d1291a05d646af2198419b40682068d835581ab604510a47819050b800c8f030e215f00b3c51b2207a8c56134f0b9649018c6e820021231172c8fff0360a1b091b0c8cbf0330833180d1406b606bd8356c1abe1301031a21759177c05e2030d2184028d612ff44638119008cc0490048721700265a05a61d7504004246221bc08720726072f81cd01cdc04ec02dc81c810a12088f023121b451b4e8d8f036601c481c1c10060b950400424622e5918de8b6b05bf04d450812086e0437810e008720e37071f01c980e680e6e040301018091c13f30a0e82439121e85540a18a50950d828d86465f833180ce20d7b06af818d10bac862211b50b96427d234691a368cbf033081ad81af60d5e030d218d1177c175a18dc8c6f430801905191c0b8602e105048323431b918de940102e082e180b840e5b4a0901919191c062a0c83071247152363c1b3606d106fb836dc0934888e05bb822f9163e1622172c8c6e45df0188026dc1906172c86c146c3232fc198c0d3f06bd8357c0c6885d642f08170415fe8b3b1cb70b96443501428275293d54360a3619197e0cc60345035ec1abe063442eb230fc177c05e2031102e1809d80e47439022998111e0541026281189227486d1447311658637231bd277e8cbf0345035ec0c6885c102e10396d0c540641464701924191e064644ed01c490e408d8f044781b4423141a041a340c6e4637a1704170c05c2072da11e0134e103e0320a32380c8c871247152363c1b3606d106db81189111c126a172c936802eb217782704063446bda1af91afc8cbf0330833180d820d6606b7817040b840e5b4315031b918de86160320a438d191c0c0e057d01919178e871244bd031681b1e072446e3038580a6411a302ff04e185cb231b9177c062009b7019050d8286c246c3232fc0cc20cc6035b035580d50061c4597015f00b82059e1cb70a9603080186909f486b6465f8d1a863721ab91abc8d5f465f81984198c067106bd81a081a360d86031a217041cb68c5a03150269c0c82904943108155011b4121a0800848c45cb231b925fe88c7023201198100e080e048d82439090c886a02aa02ab8261c06344992232fc0d6c05c1075d218a8265a05d646af2357d0cc20cc606ab036180b3c864142be0323c30e42e59177c0620030e242550af806c242cf219846ab42e590d020d0e068d01ab80d8205d645df017880c4010954308031580c3489a706b7213e10cc204e2466b834580880276e1af68d7e465f833180d5406ae0360835bc0b820eba42cf215f00c54438e0c220594186f0400424622e5924ac12140487a122125ac8cbf069d81ab80d8205d6497421af91afc8d7f433083318198e06c6034d01a88941c1001172c8c6e431a22ef80bc206200320a18400c54061a46b7a33180d420581457fa1650084c15e20800848c4637234ac0d300d3f035b01ae81af61236431a224680a940476047502ae9103685120324810640a808c4642c0a2bfd181e059402bc218690d3c8610033081b08320c3ffc1d1c8745038d01cf01cfe0741074781d240e74073e49328499c2422121409528495894cc2e5918dc8678433d233dd197e0cc6066501ad81af60d5f03621205820021231172c890f4244249e91af686be46bf235fd197e066106630331c0cf00d3b035701b040d8c069a035101759247c092b423b023a81036841902c0a2bfd0b2815e2172c8c6e431a249bd197e06ae0360817590c40064143151266891b211d8933427382714100108d4081b456f0109857fc315c0b4c1d12248e8c1e24c1081b420c8aff82ca0b1a8637233a90cec8cef465f83318199406c106b781b00925c1231095c095a12570c6e433c233dd197e0cca035b035ec0d88061a431a218a4191e1906172c8cea48c2a2e5919de91ff466502ef80d8018d209188c6e424e024e815748a960320a18808adc1001172c8cea034c034dc1a7e0d7b031a24895198c0d3e06af817590bc20581457fa16508eb4100109188c6e433d03618125684ae02442127008d40aba440da2a58084c0641457fa188056f41001085c043210370b964637232f90cc48664465f83318199406b606bd836180d62063442eb22ef80c40061a4308064185cb231b919d486764677a32fc198c0cca035701b041ade06c002eb218690c6886100310064185cba4425184c45ee08008b9645cba2dd8162c8606030502c5c2372861c45dda1ad91ade8bd6065f833181a7606a102c0a16010ad00426059d857885cba15e410ae8be6164f0b9745e711af8200210b010be206e12be0b2b04338243d0b028cee466386a283ee03fb80e7007fe078f81f301ff40ecf03f223a59232a3d3a12be0b2b0433846c430e4257c16560867061ba243d22f235be0bd0194208028c2a0593a32bd085405a10af504de44fda13b84e3c3058099413c6172e84e142f884de8200219880d0810e410370b2b0433845e122e61606140c05050e7d0cc61afd0b2b231f0c6f45bb0327858b41ab82eb441d026f442f0219610d4466da19c1197e0cca035701b040d7243de0bac8cbf0d5d061a48b30d7e862b85d68200219880cec081b4477890e85f38caf82432331833b4257c10ce0b2b11750c5a0ee511720ced06a146630cde8637a18588854305c32842e5d17be0bde195f058046b7a3318350c2e184abc26ec4d3c33186b7c41e424d4170832343e7d111e3caa0fd4888f1e6f079a444787e88223022383cb4303864bc351919941a1a09c413ea153e191a0d921bf218de8b8704ab01919159c871246c78dea85c3864685cba31bd180c060503cd21e910f6087ba44d5013140a820a9a04f3213f90dd08d8f1bad0da6036d04098230428e90ddc8ddf46c7836580dcc06ea027209df826f23658372410010918881b4495a109012b622ea172c8fff02f08448c0b700886453f0c978246224ec093c325e0800884e021305228308815d0134e13e20800848c4437810e045bc31b9211e10d80c39108f0c830661068d84f885dda139009e48bcf13bf0d5f46630d868326060c82e103098593c31b918de8c1a030802c9d0c8285c20647064685cb231b9197c90cb465f82ffc0c00413e152c13e2211e438e172c85d642bc242146af41001200a1232198c198a203218260af02bfa0800885a2105053e0c1309e6436486e98200210280e6c438e15bc2bfa133426ea172c8c6e486ea180021ae90910c830b964637230d9186e8bff032d064185cb231b90c0042b20800848c48600206d112e085a045d2427812bc24ae172c8c6e465f219890cc88cbf0663033280d6c0d86035890b18246210c02138109e12570b964637219e10cf48cf7465f83318199406b606af81b10211e0641432d04244186e8c1e0bad048c47c781fc8495c12311ffe07c507ef892b827204f285c3049a8259012d024d41231212e31ba12b6089a1175095e021f08bb85cba2fe817ee2eee18f6063e1257048c463722498124e19060cb40c0e0c39065903080c378200235790d6286610665035580cc81080103706610d3d0430056d85818218081b865f86aa820022bac0b3c84200b010da60828046283308d6e86c786d882eb2206d0d628cca0cc9040145cba13600be20412441d04e185cba1b900e1204e0426f22eed17d40bf7026282f1d1fdc86221eb705fc09c1087b08c505410262840e91b2c06da06e701ba80dec0e2702720401813be8ace422302a6c24d4363c6c742238814c1ad861b4179826f4297c17ec26ee14f60a5715750a0613df0a0604f7a154880e431b9140e103c029e0190513ac89c6454b018404fb4182014fc276e08028b97436501b901bb60ddf03848137909c285f105dda2f2814748a36446f82869135c104a1b4c06da0230a22ac24d41269114c104a172c89f644f7a307809c485d6460789db854782a98142e289e140e275a16cc07c403f903fa8803431bd0db40dbb037b0389c200c0ace454f02a7c093486464223011b80b78128a200231be1036892b43312331833d419701976191a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19969 24064 == neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19969 24064 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108)) (b32 : f 32 = true) (b38 : f 38 = false) (b42 : f 42 = false) (b56 : f 56 = true) (b59 : f 59 = true) (b68 : f 68 = false) (b77 : f 77 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b108 : f 108 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 76, 84, 113, 119, 136, 155, 169, 193, 207, 208, 213, 217] := by
    by_contra hno
    have : (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 119/2=59 by decide, show 119%2=1 by decide] at ek; simp [b59] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 217/2=108 by decide, show 217%2=1 by decide] at ek; simp [b108] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b59 : CertH5.Sinz.extAssign p w 59 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (59 : Nat) = CertH5.slot 58 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (58, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 58 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b56 b59 b68 b77 b84 b96 b103 b104 b106 b108

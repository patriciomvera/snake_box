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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 24740957921293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))) (.fork (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215))) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727)))))) (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 1187857)) (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701)))) (.fork (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))) (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118209782210711))) (.fork (leaf 118209782145159) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 18143619768329) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219)))))) (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 85837127663781805736230924) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 18144022454287) (leaf 17044242358287)) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 1351717) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528357404677)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 30239724199943)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59926403964941))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))) (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 29140480991253)))))) (.fork (.fork (.fork (.fork (leaf 64324987412501) (leaf 64325524299813)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 134702859460773)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 65425170161715))) (.fork (leaf 65424633258023) (.fork (leaf 65424633258007) (leaf 65425170161703))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 135802505322675) (leaf 100617327796375)))) (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))))) (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55530236715013))) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821732469624815622))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 99740291233316286277107722) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 121509793849485) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361))) (.fork (leaf 101553310987325458780586000) (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506))))) (.fork (.fork (.fork (leaf 134705007239381) (leaf 134704738771141)) (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65427317907527) (leaf 65426780905495))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 122610110882003) (leaf 135804250415303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 135804116066455)) (.fork (leaf 1777753) (.fork (leaf 66526426882121) (leaf 48934106505241)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093))))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983244))))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890928845)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 105785658228184424664186910)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))) (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 141302345474265)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))))) (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662957))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))))) (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463)))) (.fork (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 70926084186193))))) (.fork (.fork (.fork (leaf 62129722499121) (leaf 70926084153425)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 138005152948451) (.fork (leaf 138005018599603) (leaf 2007157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867061)) (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672183) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775456473))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358969537)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4309293) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4260159))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))) (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4473223)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4473289)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4489677) (leaf 4506061))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4407799) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4489727)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))))) (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664159760)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 117657408552976) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976))))) (.fork (.fork (.fork (leaf 15771762704) (leaf 9664618512)) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1990819) (leaf 16643981347)))))) (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 112161729380396) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 11677687854)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))))) (.fork (.fork (.fork (.fork (leaf 14362001475) (leaf 14362894422)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059)))))) (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896)))) (.fork (.fork (leaf 1990763) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80104c485a743e12088915e4877ac17d617eb0ff587f4c186616330f19823cc3b960bab060d82c6c15960a2b05ae8e0a65f121d4905b8855c43b020cc11be4c30343fea094d047a4af262d3a176304b18fb243fa60bab060d82d7410460c1305518b3227d932d8905b88b3226d931739051c49b2610020ab10ec085ed445930b210ffa4f3263d462cc985968245a69933c490bc18832271931d81066087fd26193094d0ac6483262ec6157305b987dcc3fa616330a998306c3ed6081b1d244b52613120ba90ad48752272931763047987bcc3fa6153305b5877ac12363a4985618a92612c60ca31124c7c4c18253c498b4e855cc6862169d0fb98ffc42a6617dd040d8258a5f1309890bb1827242b9215d50b4a8304c10463b5096c4c20042d3a1573046587b2c3f961deb04b18d2242c6617cb0fd582d74187a0c0d0ffa825345ae134898400826242ec60af30b0d875241752088904e482ac42baa1d810b4a82c8418261ff5041185ed24a13080105d0829843b0131098b4e85d8c2fa60a33049987f4c2c66153305b5877ac2c360c6b1a04c258c16ba38098bee8208c60130ac31004c210c18253ff18b4e85d8c2ae60b730fb987f4c2c66153305d58306c3ed6081b05ae82b0c12c608431f78c208c18252ef18f4e8c8442c863bd09d78c20042d3a1e9d0b7685a3416060a830f468cec413861ddd05b587dac2d7a1fd30b198772c18560c0d0406822d45ae30b211ab8c773411e925718f4e833d43d42167d0f26485c63d3a173d1f584b9c6100209a10fd08760274e31fa90ea6879843e120c0d1638c5dcc68e31e330515491c613be177f047382ffc3f1e099f0aff87cdc127e16971a9885cba67631fa90ea687984636209c29ad8c7ea43a9a1e610f618c6c63e1233d10fb54fac6117a08529758c30042a861e4d0fa982a84185a0af49158c2f643bf20bb90f1c4d2c62d060a99063c4e2c63d3a0c39063e82f624163080105198242c49c21d809398c75343cc223d11ce88303246631605068282f9a5a6316330bf54d4c63a9a3e309298c7d8c2dda17930b464c4c617560b5c9098c970417b13e3193d08e9844ac226318ed9821cc3fa6153305d58306c19d63de09a18c2d7448631fd305d54e0c615862831966885faa60631ea305ae480c610020a3305b9876043ee217089de8c79f43ea52bd185848cf462c660b7291e8c7ea43cc21d4d0ae84d7462b460a7692e8ca74416e539d186158a7462c6617b298e8c7d8c16862a109f68c7a0c10a52ed18f4e87ef42f7a1f529d68c203455a31f6b0b19830aa45a3161d0f544f3463bb21e589668c58cc3ed534d199e082b2249a30a1d05894e3463f3e1f110aa74c346157e1f110f674fd46159e1f11045f4dd461622171105a74ed462e061e9295a8c58ac2a660b0a91a8c28e415f13d518fca82c4a5aa30c9b04fd4d5463ec61e1d0b5482c4c2e6a0a471f28c7c6c2af52e518f0e82c4a6ca31e9d0fb18580c1a060acf0497821bc15de1559068c830542b2a167905fc822ec5f231f1b0b5d4de462cb60adb1640820c2572315c505dd87eec3e36169b059d82aec732309390fdc4a64617b231918b4d824ea4323080104c4876043a9209210ed4857425523169d0fff830f4712208ed0b0885f943d25389184c48772417921e929048c20042e420b2105124dc46188609751d88c796411f12b118400826243ec208e10f684b4462ec63e2111b08270a72233e2106094a44618661d8b047c484463bba0939053c87cf43f7126118fd58e8462c66161a9508c264c13053211850e8590c3c993c118bb187d8c2b0608430f268304c143a171305894ff862d3a17630be98e9843fa61ffd04018f90247c31695047c4f7867c4238e096f0c5a7416ba08f51a1085eaa53c308011a008262243c3163305194fb8666020c829770c23d42fe936e184008568450413ae185f28320a55c31679064d832ea45c30801054082d9c71c134e18bda85fd249c315990aec4e3862d3a17631bb08200c7ac2312106094dd862d3a17630b6187b0c3ffa236185698304a7ac3169d0bb18200c4d41256184008262440c21d810f48856842ba22f210bd48752274c3169d0bb185f4c146609330fe9858cc2a660b6b0b0d831ac6341206184c4821844e422f210ea449e862d3a1763047982bcc3de61fd30b19854cc16d61fab048d8c6867c420c1305698c4843d8626a18bc182d72754309890f8f829fc3a9122a184c487ffc1a3e1fbf0ea44928612720a789c50c5874159128a18534825a4159120a184c48f4842ec52f218ed4856442ba127218bd482f843ba12b218f4e857f43dfa1ddc9e90c778c17c61d489a90c26242ec616490f248304a62430ad30b818270a7c430cd3042187b0a6c4308010bd5831ac186615330b55824cc40421d809a10c30cc179524218430876d41819282184308760260431fd305554808610021d7505e682084101927c18b2d8850414612bc1861985daa67831f1b046d48f0616ba1d8116e0c31ac6b83153304994970618021e9d046c831f4148215c1061c4bb063d3a093b0643820e417b21ddd0abe87bf41a321e3d0bbf8288c3b5d28c184fe820e261831de1051848306182a0d1915c085a6c15b6173b055d82dec3c8e0939160087ee42e6a0b110eca82b2262831f1b0b8d485062e2232809f20c2dac2d852e41859e82f626c831fa50b7e8776274831de50f5285752648316050fbc489062c0a1f79052a89c02688317630f0289e0413ca0c130b5c858e45f0316951bc0c210c2df12781844185f943b712b81860087a741536093b0edd87eec190e0bd9061c831f43bba153d0ae285b143f6215850bac829026503165b1140c2b6c79030c311640c754415913481856485944148138818b4e85be43ef21783051c82d743e061db89380c7c542caa1e850f224cc063c0a16b89180c59b4123e0a7f0abf8b0024a031f63056d8776c16f61e47160085cd42f2a1f95056482c4c16220bb104f6828a2580330010fb14d0063b021d490519858cc15e5300184e98774c1625) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x305505138215c5eaa38f504b1877ac2fd61feb040d87f4c2c661e330a9985f4c11e61dcb0ab58306c3ed60a2b0fb9894245a921f0904448c7d449ea0c13052182534624131f58400826242d3a0ac30f6187f74129a1ff50590823d479eb1d8105b88d3d615621d48927ac7e0c63a938f5840085a742ec608230bee830f4147a0a23173a8942470ea34750ec082c843fea1fcb061587f4c2c660c1b0fb58f1d25ceb17630be9828cc3fa6163305b58586c78eb0ac3163ac294c182534758400828046d6938758bb18f6d43fa608f3060d8b52418261f0905b9858cc3ed60a5305614f6d62ec6157305b587c2415862d49052987bcc18261533048d4dad62ec632351e9a8a2d43fa61fcb05b5830343fea0ac304a68f752516b098904798772c5a921d49059482dc42baa0acb0b19830ac6f913d358bb182ea4156208890ab982dcc3fa61633060d82b2c3ed60c130aea8554c1585323584c485d54406a09c90ee4822242d821d73061982cca406b17631b6a82b0c1386094d18ea87f4c3f961ff51eeac773414a608f5060982f2c18660a1a98eac5d8c2ad63ed585298290a5dab34710ff54db5610020b6b0bb587dac3fa60c330b1985c2c2d160b4b05b9858e4102a088905a0826e25eab09890b4e85d8c16ba0bab0fd5831ac3fa616330a99855cc11961ecb0fe582bac3bd60af304998258c5a9225090f84822244d921d490594857541926285585228588a60ab1fff1a548d32462122b950533830dc7fd12b958400826242d3a176305b48b514744a2565064085d843ec208e1067085f1c164e09670b0082e245aca0c13198a82d7417561fd30ff982a2c3bd60963061187c4c19263ac50adc82462662b2c050b818258c3bd60beb0bf587fac3fa60c330b19878cc2f160bab040585a2c2c9609ab0b3582c6c15961f6b06858e38449ca35e50ab0857d42c120a090f1e88d942b7215d5050c87c543d0a15449af2c7ffc43ca08ed1d6288d943d2521e58eec85fa43bd215e90f138209c182a0c850f88828c418b620e5052d493963ffe27650f8485d54454920e58f8d8326c16760cbb1cc849d962ac215f50f1e8869446cb17e50ef2828625acb169504218c6124acb080104c485a742ec63fe90f18824c416621e010b80876241092170905848558412aa17551e5287f4c1366170b0ac582eac16ba21a506098210c4b4a1f6b0b1985fac4932096292d2cc06415860c510f8188d42434b1fff04118ba962e06096305f5830cc13560b1b1152c23b43d253ca58b4e85d8c3ffe0b6b0ef58c06412c6362505ae85eac186615b305058762c2d561dab06288f8941826081d0f898270c13ea0bcd13624f8966f0216a30f2c4d8962d3a38090bb14e896100209890b4e87ffc18360a1b0b0d87f4c18661633054582dac3bd61dab0fd58c06412c60b5d0bee828f4158608431d628ffa43c6209310598821242e12081d1b4c89b16165a15d69d62c200413121f61067082c9c3f4e09670bb3826e419da0827064287c4414620c5b0f2d87c6c13360a470b838b00415392d458400826242d3a1f630eb685fb462b20c810bb087d8411c20ce10f6385f1c164e09670bb38580416020b891cfc8dc142e121f0904aa8c614690a0c1b0b0d87f4c2c660c730ef587eac12c60b5d14c2c288c2b6131858b4e82be42b161d8b0fe9830cc16d61deb0bd582b0c790b09631642c5f7416b934858bb187d8c10860c130b8985874143a290505894dc162ec61f631802830742c3a0a1d0ed38a414162617131c82c2a8c1825290585238551c3e361d9b062d87bec3db60ac90b8887bb42fa23c058fc682232580b169d0bb185f7410462ed906094c0162d3a0c1b0b0d87f4c2c661fcb0ef587eac12c60b5d061e830743fea1dcd0ed34e7e62d3a156105428cae46af20c1b0b0d87f4c2c660a8b0ef587eac12c60b5d0fe185f74147a0a230b0e826e43c4e08270b3287c44182a0d1905188ae447af30c5b0b388d3426af317630fb18fee43fa60a8b0ef58258c183a0a1d0ed382a8c18261713064987c4c162615b905238209c3e3630798f888316c14613fb986058562c2ec61f63060e85874143a1da70478879645f020c130b8982c4c148e15470f8d8766c18b61edb05188aae62e220ac8995cc5a7445b20b5d05ee8a0e412c61deb05f585fac3fa60c330b198306c2cd61f6b060e828743b4e0aa30bb187d8c16860c131c7085c4c2e0615f50589878f4148e15e90ad187c6c124e163b0b438299471620bfd061c4a0e62d3a17630bee8208c5db20c13060d8286c2c361fd30619858cc16d616ab04558270c2e9a09f5060e82f343b4d2ed98b4a8210c15860af905b58cb663fa6158a916cc5d8c175617ab0fd587f4c186616330639877ac14161d8b0b0d8258c183a1da70ad182a8c3cb20c1319208308c12aa15b105844c566100209890b4e85d8c7fd21e31049882cc43c0217010ec485c241612156104aa85d545c320963124c87f4c16d60c1d0aeb82a8c6d320b5d0bd587eac186616330b558586c179a0c1304fa87c4c138536998b4e85f74104609c31a90827d414360bcd061985aaa4933169d060585c2c2b160bab060d82d742fba0a3d04118d484108616a30561879642ed608f90619828e43d66168b0408876e25c331deb0bf587f4c2c660aab05d58306c3ed60c1d0aeb82f3413ea0aa31c704c0661886094d0f614ffa6100209890b4e8b5244a121f0904448b5a43fa61dcb05d58306c16ba22e905f585fac3fd60c330b19878cc16360acb05158e0a245d308010b4e85d8c12c617dd061e8208c18260843055182b0c3ed616330615830343fea094d0590823d25ad3080104c485d8c3a9608cb0fe582dac15d61deb16c48258c2b120a9505b8855c42baa1d8105228324c198208150b11830343fea1f0304a6823d415860bcb0421830cc7b530a1b06094b6a63ffe1717068b82b1c13ce1fe7060b87c5c192e0ae705f38d3247992310912848d2a45a9233289a54c5a742ec608f3057987bcc3fa616330a9982dac3bd61fab048d8d0226653) (ReplayFast.packedGroup 6 0xb790aec4e8ce150a17631ac98f14c18661e7305f58e24c12c6097106788228c3f8609cd05328fb4c18260c1b0b0d87f4c2c660a8b05258212c3d72270104a78994c155d3ed384c485d8c184608930557833b44ca6094f0f5c82a2c13161fd30f19823cc3be61d490be485b243bc23791051885a6c18b61e5b053d8301c2c0e1f1b04cd822943e9a1ecd052385dec3e8a2d929329c7c44182a0d191b3e859c457213c538b4587e2c2c961eb913808253c155e1f11060a8319414620c5b0f2d87c6c13360a470bbd8b64e580217349ac9c5d8c19622a930ffa87f2c10561fd306198306c18260a651d894aa4e2ec60a0905328e24c18660a1b1d898304a71271fff0b55876ac2ed609eb180c820744e270bcd05d14ec4e13120cf30b4582c6c3a921eb9166e85ac4129e1fc31f5e82aba422708010b4e87ffc4aba17690fb4823a419d20ae905e387f1c2b2e0b97067b877dc3fee170f064785a3c3d1e1d8f05c7824043e02179d052e82da44d7a0963045187f0c5b462fa315b182b0c16d6176b0fb587f4c1866163304d98562c3dd609cb0615823e446ba16950f8a82534174616751db1c5ed43be92b638bb187c4c18261695047c8562c3b161fd306198232c3cd60aeb06798320c5a9215d504f28588a64c70c31062d8796c3e36099b046d8291c2e0e0ac9160087bb415392fa3860d8286c3fa60c3305b5856cc3b16301911ae4b68e131217630ac18310c10863f830fe985acc2ae60a8b0ea58232c3cd60a851e218b70c3e260c1306418286c12360c330a998762c3de63a230aea8cc042e2a1de10408828c42d921ec9062d82c243e3609711091c236c3fb60ac91b11c58743aa21ea89d11c26243dca0a5505f28c9043a920a910b14834a418620b09062d8296c19621f1b064d8236c2bb60ac90b888f70e3dda0a2896e1c26242ec62ac3052a8324c5c860c1305848286c186615b30ec58e20a55871f630f5c857543eee17150f8a87c4413ee0a3105328316c14b61e5b0f8d8326c133608db05238231c13f6177b160085cd43c2a2531056482c4c3c3a1f529721c26242ec609c9064982914102209b9040a4f10e12aa15a916a4833cc186615b30ec58314464813f8384c485d8c1366167304798562c3c961f2b0555856ac3dd60c1b16a48304c2e261f1306118324c1126174d0b7b833b47bfa22030f8482224196230831c41cc9041a520c509841c2624152a1f150ea4833c42d9209cd0ee68f80c3d721f77064287c446f22169b1481c301c2c0e1f4d0f664f80e2d161e8b0619858cc105615cb0bda87fd2440709890eb982dcc186616330b4582b2c3d7215d50fbb82a543e2a0c850ea4827dc2cca16c91b3e4f7f613120a850b328dbf464820c510f94834a44f7a0a2505d14dbf613121f630fff82a543e2a1d49040e827dc174616c913de828246cfa1f770f5c8262c3c661df30be48778414620c5b0f2d87c6c133608db052385c1c15922c010589878741539367d860087c44182a0d191bc88ae442d361e71054d824ec1482175905ec4c1f63d6615f30b4585f243d720c1093dec2f3413ea09c30bb587dac186616330b4582dcc3d720b090fbb832c47d7b1f11060a83464572126bd84c485d8c3ec61deb05f585fac3fa60c330b19826cc11e6158b060d85a2c2c960acb0fb58b52460320a8511ae8210c18261713186e8e7742e2a0a95052a87c543a921eb904fb85b243eee1f1105188de4418b6169b0f8d823ec11b61fdb05fd8291c118e0ac9160082c4c3c3a1d510f54857c45de23c110ef882bd273bb32410aea82a443dca17e50ef2830c43eee16f7062d8296c3e220d1910724b37613120a95052a875242b921e92986ec5d8c16061f130b498220c128a1f770b7b87c444a39235d84c4833e411f21729062849576100209890b4e87ffc431a211d06408238419c20a27053382d9c2c0230550bc182da4133a279d0ef587f4c2b160cf90ecc82a144339279d8b4e85d8c12c61dbd0651833e42b161d8b0fe9830cc6f1a0a1b1124486762ec61deb05f585fac3fa60c330b198562c2f160c1b04058592c3ed60af9056185a5414aa1f1505818304c3d0a1f13044185864104e09450f888789c4a3b0a31060a8346455c20a5a908ec20041312169d1e3682e847cda310d1eb6894243c62093104248215c699217830584825544bda1deb0bf587f4c2c6609b30ac587dac60320c511af6c76f42df125ed8b4e87ffc12c61ea30ede8328c2b7a28ed0fe9826cc2b161e2b0495856ac2df2160d0ff68c32418a128ed8bb182dac6f1a30190f898304c14360c330ad98762c18a216f89eb6c5d8c2fa60a330fe9858cc3bd6378d0b0d8a9227cdb169d0bb18570c3a6e09631284877ac3fa617d29e36c5a742ec626ad1fd68c4342b861d371ad68258a7f5b080104c485a7410ba3dad0f188215c475b34c90b844f6b62d3a1ebd1f564d6b63bd6081b0fe9854cc11e61f731b564fab6729220c91b56cb5243e1126ad8400826242d3a09311fe68c4345e9a099d119687f4c2ae61ecb0fe587af42b7a39490ffa8b52411120cc10bda48cb62ec617d304798306c5a92204d106482224549209890bb182fac2fd61feb0619858cc3c6609cb0565828ac4d921d490594857542d26318c9fe6c20042d3a17630ae18767410ba0d2f04b1877ac17d617eb0ff58206c3fa60c330b19878cc2a6617d304798772c13961f6b051587dcc5a923019044489b2441420b710ab8823d471912f4d84c485a742ec6310d04ce8ee346f1a1fd30be9823cc5a92204d0561883242ed61f6b047582224186616330f198272c185617eb0b6589b2412c61d4906498c136165215d49026c7af42d393f8d8ec0855c43a91378d8b4e82dac67193b8d8b4e8d634671b1ebd056148e3618261deb16c6c7f4c1835358d8bb182dac3fa60c1b18c6c328c1825218d84c485a742ec61ffd04018280c3cce16370ace878bc15860b6b0bb587dac3fa60c330b1985f4c11e6158b04e582dcc1856250916a487c24111226c90ea482ca4521b0d29057c4c4362ec6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26e70bc18f5842e8617ab0635830cc2a661d8b05e5824cc4a12080d1f738760411ea0cc10ee685c227dcf0801049085c843ef126e7840085a743d8615f51fb382d74630a17ab0619856cc3b160c511073c788411f13f67840085a743d4609a30ede823e43b160b8b0619858cc1066097318b3828042f69316784008760419e20cc10b844d99e64ce169c9333c5a747d4e1fd31933c562c17560b5d1eb0876f411f124678b4e85f743e06083d04b18593c17d60c850f88830cc1462164b062d8296c128a1f1b064d822bc16760cbb060a892827d4f08010b4e87f2c16d61deb180c8258c2fba33270ade82d742f560c6b0619854cc2b6609331284830342e863185049083142664f1ff50efa82e844a1217430419830cc2b661d8b062882be27c4f08010b4e87ffc42261f35045a832d4156a1d5d045382a9c3eae0cd70407877bc2cbe155f05af85d7c19be0adf068082204173a0c5d0ee782da46f36273b10dd8b21c1606266b15c387f4c15160a4b046587f2c3cd60b6b0575877ac3fea0c83180c8258c16721f3905428f11c2baa2d490f04833cc15e616f30f79830cc2c661e330a998588c2b661d8b04258322c12361e4506288d104448f0bc50f424f11e131217630b8a85a543e2a0c13050d8246c186615331ed987bcc2d921d4895c3c5d8c136608f306058562c18362d49060985a542baa0acb0b65858cc3c660c2b047587fd46032156106288f892590f09890bb187ffc60f63a7b060985c4c61f61fd3047985c2c155615ab0f758b5243a920a390b648d01c2baa17150f8a855e415861f6b0542858cc18561df504a682e8c103a2db305e64d01e13120ccb0565830cc2c66080b0b4582dcc185617eb0ffa8258c2ac20c23055787864150a16650edc833b43bc21ec9051882c2418b61e5b04b887c6c133626b3046d85c1c3baa083505648d544153930fb8b5987fcc151608cb0fe582dac3bd61ff505618258c2ac215790611857543c320ba916a4820442de61db90f198322c14713a7b860d8246c3fa61533046582dac3de60ac316a4855e42ba9307b8b4a8210c15860b6b047587f4c3c6608f30b658b5242ba93dbb8bb185c2c19161fd30f1982dac3c36300890ddc26246fb630bb12458752417ca15e5051c8a82c2e160c330fe982fac15d628bb8b118258a61771739051c8320c2e161fd30f3549cee131216290ac4856a4152a34db1bed8f8ec1606173904a7832143e2228ea9f1dcb76c10860ac305b587dac3fa6163306058562c18561ff50ab082a8c7c4a085f054882a14183a32629bedc5d8c192617e515edc258c14721deb0fe985c2a5bb7176306098306c14361fd3061982bac3bd632cb142a8258a4db70a3105148296c193615da916dc2b242e6a3e51046d4d36e2ec615d504658332c159616cb0fe9830cc2c661e33060585c2c2b160c1b0f598202c2d160c2b0bf5823ac147208110ffa8258c2ac20a851a2d876e415861e1904218b16e18460c129a2dc5d8c1606088314758304c2e223e2517cdca46c1591379b8bb18aaac1606336b0b14856a4152a349b0aea8232c15961fd30b198302c2b160c1b0615899ac3fea1df50609855842e8616a31d884d26e2ec61ee50b498b86c18260c1b050d87f4c18661fcb0ec58cb2c3bea0cb10ba18a7ac15f20ac905428a46e152208db108dc30c47c371f1b062d4b86e18a6084317f5832c448360c3304b58320c13ca201b05574906e13121d730ec58a4341611201b8fb1859c447d52feb8fb18912c129e09e505578a7ac47d70ac90f6d89bac3b3615470b9182c4a53d717110f76828a42d1a0bdb04cd877ea4dd71f63046d87b6c3e361d9b0ea38551c58020b130b768214a51d70a31062d8296c3e360c9b046d827ec15921eed0b464cdae1312176311d5830cc19e6096b050d8b5243a92266b06098320c17ca246a9335c220c129e2a6b864287c4419da0a310b468d1ae5aa20a5a9235c5a54108615d5046585b2c3fa61e3304d98562c11d60af919d5cc06418a123ab8ad98282c3b16082b0bb587fd43bea30190ab085d0c18a2235d057c87c543cb12aab921585d54175215a916a4823cc19e61fd3061985acc3fe60a8b052587f2c16d608110ffa8c064158615b90ab0858243c123c4304218253c2c32389304cc82f14190a1f110f22828c4155e165b0b32834645321242b84c485d8c6fe61ee5052a8922c791616290ac488d2c5e9632cb061987acc2d160a1b126582044182609b90ef28253c155e0c850f888912c7af20a309965c75cc13d60b090eb882dc4174524cb8bb18202c14360c130bf28779412312f4b84c48210c5db20ac306948af443ed5234b84c485d8c19622b8b061987acc1016168b050d820444896094f0bf2826e413ca0c130f0c8bb642ac20d291c3a4912e190a1f1105188316c14b61f1b064d8236c2bb63dc305644ae2e2ec6082b0bb582fac3fea0ac304b18558410860c9305228304c18361fd30b5987fcc15161d4b0f0c8b90a791709891185827243a91248b8bb1823cc3de61fd30a9982dac3bd6091b05618258c5617084306498304a46172a0b0619856cc3ae60a0b0ec585dac11120b09180c8558418a2260b8fbc830943cb12a0b84c485d8c19e616eb050d875242bca1fe506098210c2c460ac314188258a6fe709890bb18d9cc2baa08cb066582b2c2d961fd30619858cc3c6608f3060d87acc2be6080b0b4582dcc185617eb047587fd412c60ac30ab087f0c10860c1305428308c11260aaf0f0c859943d72094f060887c44182a0d1913298ae4412de0cb1058485f243ae21d489b39c5d8c2e2a0a950b4a87c5412de3a3305428d4cc7e6635b30b648f6cc1866080b0fc58592c14361e190f428304c184615449ed9ce24c5b67097113594d6ce13121d49047987f4c2d661ff30545820442b7216189359c300442461f1b062d828c418620d110ea88254415920a41056d85a6c15353f339599830cc10563893050487fd25667098906798202c3a9216b10f0c4d4ce2ac21ff50615858ac2c6615330fb582c2c1586) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8330519824cc150a1fd30619858cc2a6616b30639855cc15160b6b0ef5856cc3b1609eb0445831ac1022301904b1828e418a208a30fe197404133a0bdd0bee828f414461db90ed7856c419da17550b3282c2412e272810ad192a06165a16beb940c7a743ede0ba304e693c0414620c5b052d8596c3e360c9b0b4d821ec100e1f070503824ec3e9a1ddd0f6687d6471626f018462832929e030c010b88834444d661d9505648236c15b61f1b0b4d8316c1536430186188254414815d01860085a7416ba3d611bc68268c3d461dbd0b7c82c0c3ede16bf0b8a9e80451d61711068882b244d660adb05f885a6c15360a40bd00c2d243be226b2b500ce4fcf00264011284857d42fa609330fe9854cc16d60c6b1eb087b0ac8033c7f1e7f96002f0031db518df560061002169d05ae82eac2f56086b063587f4c18661e330a99855cc14960b6b0575877ac2b661d8b0625824cc603209630ec08314419820ac104448588c2eaa1e4511238890279ff08010b4e8267454fe0cc10fa082b0462fe08890ab9875cc3ee61fd30619854cc2f1636670b2585bac10360a5513808a2ea62ff09550baa8d99c3fa60a8b0f358fb846f192a7f8400876044b7e17d29e3fc2004140231bf1edf85e0c10b22fbf103fc30cc139617b497dfc20043ae61d8b067c823e42c4209550f844f6fe2d3a0b5d05d5896fe3fa639bf8f6585ed2537f17711b6f4c6fe2d3a1f63061e858f43fba096305f5833b418661eb30b45820441372174f064287c4414620c5b052d8796c3e360c9b04cd8291c13f61707160085a34153a1e8312684e4fe1002169d17578267417ba3b6f1c6f89b7c14023fdf1bcb8e95c2b161d8b0fe9830cc3bd61f8b04b18288c2d093fdf8400825543e2a25df0ffa82c843aea1f090ab987f4c3dd60ba292efc7f2c14561fd30f1987bac2ee62edf8f848db7e3ee20ba2936fc2004743e1fd30be9826cc1816158b0ee58837c3b0138df858187c0c54d6174e906fc5a746cbe1ff50415828ac18661e33059987acc2d1617730ff58258c3f860a23051e876bc7cbf0a850b328c7ba6cbf169d1b4f875cc16e617730fb9830cc2c661e330a9985a2c3ed60d0b040d8c06412c60c51047a8568c3f860a23051e87dbc3b5e1dd9063287964150a1f791329829543d72174e9b4fcec7c2fd61feb0b19878cc3ed60d0b180c8d27e18a208f504008568c3b9a1f090b848255411823cd119204ec7e2d3a09630fe1828f419da3e1f061982ccc3d66168b19778a8dc2e9d3e1f8f0585dac3bb2301912774e87e1002169d0e9985acc2ae6160b054587f2c16d61deb0ffa8c06412c61fc30bee8288c147a1daf0eec82a142cca31ef0ec0820cc18661d8b12774c7be65de174f050887c441a320c150b60832c4572132ef8400826e43d720b410baa8222249df15b3050582f2c18a208f50ad18853c3cb209550fbc4edbe2d3a0ba10530894242fa608330519824cc150a1fd30619858cc2a6616b305458752c14d60b6b0ef5856cc3b16088b06358204460320963062887f0c2fba0a23051e826e43b5e08150ba7859943e222653051887dbc2cb61f150b4d8e20413322ec09757c5a74765e0ba1128485f4c106609330fe9830cc2a660b6b0ad98762c18d63019062882d747ac21dbd067c4ecbe2d3a3ecf1333825543e2a3c2f10a7830cc2f560b5d1f17856f43fe93e2f8fe5828ac3fa61e330b3985dcc3e121ea306784f0be1002169d1ee787fd43f960a2b0fe9878cc2b160bab0bb982d747ac21f09042c8588419f13dcf840085a7416ea0b2105ae87c24639f0bab10e7c7f4c2ae53ecf84008a93c12aa1f1517a78933c17561fd30ab987f2c45921f089267c5a7416ba3d6105ba82b0c55a21ff497a7c5a74429e0c330bd582d747ac2378d056187f4c3ed616730b1982dcc1856364e90a7c79cc3ae6082b1b27c7c243fea1dcd06784a93e1002169d1b3387f4c2ae6160b0fe582dac6f1a1ff5180c82d742f560c6b0619854cc2b660a0b0ec5824cc7dce2de10628876042b461dcd0fbc85c245d1f1e590460877624d1f080104c485a742ec61fff0ab28759416ca17650fb28349c2e4e155705ab857dc17ee09ef0af78787c1a3e171f0f8f82a7c2d3e1789062485b8c2bc609cf05b48985c632e31f71b3387f4c2ae61fcb05b582bac3bd6378d180c8258c16ba17ab0635830cc2a661d8b05e5824cc4a121ff51f738b7de11ea1dcd0ec085c2453ef1eb10b114c7de2d3a099d05ee8e95c7cee0a61128485f4c10660a850fe9830cc2d660a8b05b5877ac2b661d8b04088c06412c615b906288288c2c9e1f79045787c441a3209990b32828c417b231910b2d4f9de100238d7155b877ac17d617eb0ff58206c3fa60c330b19878cc2a6617d304d98302c3b96166b0fb5828ac3ee61d81180c87fd418a208f50fbc8badc3c7a08c10ff485c2411e21e58975bc5a743f860a3d06768f8da556f08010b4e8258c3f860a23051e822bc19da2dd70fe985f4c13660c0b0ee5876047c6e0c330f05820ac2ed61dd90ffa8c06418a208f50fbc884de2b461e589f1bc2ccc3d66168b0f5c8593c546f0a11064287c442d820a3106588316c14b61e5b0f8d8326c1336080705238281c2e0e2c010f6682a742f9a1f4c96ebc7a7415161eb90b2782a142cca1f11068c8305414622b91062d8596c3e36169b0b8d87c1c127621310eee4e35e2d3a158b05c587f4c2c660a8b0fe582dac3bd617cb0ffa8c06412c608f50fe18288c147a15a3045787ae42cde164f0632832144ca53a57840082804174237970ac582e2c3fa616330fe58552c2bd61ff50eba882441745379784008fb9c3fea082b0515830cc3c660a730bb987fac12c60a23138b4c65e1002169d1d8b830f42c7a1db504b1877ac17d6081b0fe9830cc2a6617d30ac5829cc2c961f73128487604128a27178ad88e45a762f36670fe98292c3d960aeb0ef58258c422e17b49c8bc5c242c420d210fbc4845e10020cc10560879142c452617840082c0c48ce26671b3387f4c2ae61ecb0fe582dac6032) (ReplayFast.packedGroup 6 0x7df18b4e85904e9e23a1f0fe9826cc1816158b0ee597f4412c60a230bee828f43b5e74710b84875cc2ee60c330f1982ccc3d66168b0685828ac2d821dd90ffa8284411ea1eb90ad1829543cb27830a678c7dcc111174f18e9f833b4dee21deb0ff58206c3fa61e330a998772c14561f733fb8c7fd46ae21708b7b8c30042d3a0963051185f74147a1daf3a3885c242ae61d7305b985dcc3fa60c330b19878cc2f161e4b059987dac145616850b6082b0c3fea1de10abc825e414ea0a25054287dbcfb620a4104a885d6410625011062d8296c3e360c9b0bcd8236c2bb61ea10af882b3498e3753105645d1c612e27870aa38c253460322ad106065e1c695020c010f4e8568c3b9a1f6f0ffa820ac18660b330b6087784150a57b1bed88290412a2175904188316c3e36179b0f8387a8419ea1ddcbed8c5c6c15361f1b0b4d8276c6f2216713a98516c6100209890bb187ffca7a215650eb282d942eca1f65069385c9c16ae15ef0f0f8347c3e3e169f0bc4831242bc60b691d2b964c419624f310ef585fac3fd6081b0fe9858cc3c6615330be9826cc1816158b0ee587dac1a160a2b0fb992f443b014f3184b187f0c144608af067682cb45206169b056d8776c160e1e47160082a742c3a0ac90b889d4c6142a0a28aa98c2a2c3d72164f05428faf2b2635e310fe9855cc3f9617090ffa87734165a0a1eaf18c20042d3a17d304d98302c2b161dcb0f7587604bfa209630bee828f4f06248310b84875cc18660b330f5985a2c2d821eb905085e0c63ef208f906218314290630c2505d1879643b9a1dd915a887fd2bfa317eb0ff58206c2c661e330a9987dac1a160a2b0fb992f466032349f0ffa54f46100209890bb187ffc621234a91e248ffa411c20ce10b0082c0417122d653968822242e1209550baa8c614188656d116028ba94182556d1860d8286c3fa60c330fe582f2c6ae21ff4b968d73443fa662d18639877acf9a3298504b1573462ec60c1b16028304c12c6170305f5830cc14e609ab058d9c3463ffe15b10476877943d257f51b7a889e7463096f518bb18210c7ac2575193088304acea3158b05d58f58415f15b518fe982daad6a31deb040d87f4c2a6608f30fb992542faa3080104c487a043c6209310b24879242c6e1d3711d656546729220c924a8cb52411117151840085a743f521d4d0f309a444116a549134288289c19ee0c2f0f17834bc139e085717aa8f5b47f5a54510ec08f73c2c42080d1ce888f42a8a30801066087d04111225d10ee85a146100209892dc898e4411c20ce104a4855243cce0b6715889a2442f661783169889e72b7230801050087a4447a2207f05d958e462d3a17633d488258c3b8676910444855cc16e61fd30b1982eac18361f6b0f618270c7c4208031eb087c4c2bee0b0f06095da46100209890f188330496217a918400826242fd6081b0b19854cc2f661f730ee887c2411121f41049892c42a923169d061e87f74f123096314188270ad123080104c482a0411c20ce104a4855243cce2b1116b2876cc10e61fd30a9982eac18360ceb117052c464b7e080104c485f4c11e61d810afb82c3c2f6a09cb061982ecc5e421dd10f6487522d223080104c485d8c74e227310606834a411c21fcb0415830ac14561fd30619858cc3c66174b0f5985ecc15961f6b0bb9877443d8609c3044487b2414a60b410b0882ae42baa0b65041285de4132950118400826242d3a17630fff8b6a44d1e3e270b36879b412da17a7043382f5c3fae0b0f0f878247c14be1e5f0fdf831fc14fe097f0abf87e2414920ae304f1830bc16d26a0138209668484c27f6105ae82eac2f56086b063587f4c18661e330a99855cc3f960b6b0575877ac12960bcb04f58312c12661ff5180c8258c81c264a105908ff7c17461709104898386108a1684a070cb7dc10017f618bc1975842d3a09a30ade876f43fea1fcb06158f8bc3fa6163304aa826cc2b161f6b19d585be2bac30b75042c992843fea16bf0fe5830ac145609a30fe9858cc3c661f6f0b9985c2c2b160bab056585dcc147224cf2c3082c0c2e720a8530309318451d61f210b888be6a84c340613e30c7a8c95015c6184b19b18640fe0beaa630c25c418124f010aea8a3ac2e2a7a00ac30c20041112170904aa858842df160618eca9e80280c308010b4e82d741756086b063587f4c3c6615330ab98292c15d61deb0625824cc12c645a10ec083304111217090baa8845c2f8a1e84a2d0c200414023dbeacd0c5a74133a0bdd2650830f42c7a1fdd0eda8258c3bd60beb040d87f4c186615330b8587acc14e6168b0fb9828e410221db90baa827942b620888a650ce37ce6424a813250c75d43ee21ff505e68c0843f9548a18ab985dcc3ee61fd30f19854cc2f161e4b0f75828ac10361ff504b1875d414460ba30b4288242e64308010600903043fa617d30b858772c3dd61d81051c85904183208a33be0875cc16e617730619858cc3c66166b0fb5828ac3c7a30190ffa87f0c144608f50ed782a14139a15a30676859943ede72812c10830c43aa20951052085fc411360c9b0aad5608618020c5b0b2d87c6c2d36171b046d8a40c148216710af882b22ef8308a334e0830cc1056176b05f587fd460320963047a87f0c150a09cd0ee685c2419da0cb11481997062d3627c0a2e0c30c414621d51155c5a7062d16166b0f1e87f0c14461daf067682a14f18217550edc8c30418b60a5b0f2d87c6c1936099b046d8201c148e0a070b838b004153a0b2d0b0e87d34159216710f665e3063e120971059685afc2b461f6f06329ca028183169d0b59831cc2ae60a8b0fe582dac3bd61ff5180c82b0c12c615790ebc825e43f860a3d0511876bc2cca0a8529209790418661f0b051c945043b7217553f2087c22a283080105a085c24fc831dcd25405790610020bcb047a8568c3b9a1f6f10a785c244ca6175505a09c9063b72174ea920c20043b0208110ad8820cc146609330444830cc2c6615330baa8762c11160c6b1c405c1062d3a0ba10530894242fa6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ab98aaf92ae63d5a1d9eb95cc262418e60a730fe9830cc11e60ccb265cc7524152a15d4aa5cc2dc4953164b98ab982bac111216b10b115a2e613121f6b0675858cc2a660b73043997ce611121ec90ee853ce62d3a176306069a8243f960c2b051587ff43fa616330f198306c3ed61feb1f108892412c54d398b4e826742b3a1d9d05ce85e7417ba7d51316c8f12462121f09044499764f072080104c482c043ee21771256c82724e87209630ef582fac2fd61fd30619858cc18360b1b05658be22e873169d041185f7460f64a98bc1cc200413121d8132f49ec6411c20ce105c4833445aca7bd905118b0142b620c1b0fe9831caf7b317630fff8258c3bd617eb0fe9858cc17560c1b0b9587dac71c20c130b8192562cbb3169d0bb1830f43fba09630ef582fac2fd61fd30619858cc18360a7304d582c6c15961f6b17c482b0c108670d1060952b6610020b010ab893e22c5b3080104c485a742ec61fff0bd387efc3f1209e33aac830f42c7a09630ef582fac10361fd30619854cc2fa6170b0ac585e2c14e6164b0fb9876043e120889069085dc42c421e850ad88251414aa09e526acc28e464817559a98c95566f2b21f090fb892a02f2b31ead0bef8ff7c9141495985619c56618860b4ca8acc20043ffe16013b2c961643f7e0b693ecc5d966100209890bb18759416ca1f6506248575411960acb0fe9858cc13660c0b0ac582dcc121678310f8482224184a2e8eac2cc20041312169d0bb18f1243e1208890558823049f120a950694875c416e263990bee85c0ca4524b9984b18b5944719539996c68304ac733551904119fa62fb3309890b4e9f264aa320823051e9cc6478923875044482ac49f120a950694875c416e27e99a54c8210c15860b6b0fb587f4c2c660c0b0ac58242c3bb23e24a54cc5d8c18260ba3050d830cc13d57c998b4e85f743e06170304b182fac2fd6081b0619858cc2a660b4b056587dcc11120ab10f58820542baa0a9527c485f7c3a7e1fb51c6f5ec663ffe6019248c87efce6331ead0bef54c6610021d810be987f4c18e615730ef59f3441111551984008258c8232081b0460854cc99e149198fff938642c2e1ead0b8b5046612c61e3d05f5830cc2cd54e198fff87ea4f4320d1f0f5685fbaf433080104c48f12462121f0904448760416820ab127c4834a42da21db30bd9821cc3fa616330a998306c2fd60ceb1b128258ac033080104c487d8411c20ce104a485524158e1fa90b68876cc2f661fd30b198306c2fd62c0504b150fa62a660ceabef4c26242ec60c49054a87e447c4a0c12b2f4c26242dea547138a8947a41292154929e8547a61002169d0fff92e24196257892b3485904168208c10f5882ac4c8d274c90ab9875cc16e617730fb9859b410ce1fd70f878247c3cbe1fbf053f855fc1a2e1d3f0ed787f4c186616330f19854cc16d20ced0ee585a2c3ed60a2b040d87fd412c60a75047a85f74150a15a3056187dbc2b06656922b487b94182a7240b2b4d82a4a021456986009f6c492520a4104a8857c410620c5b052d87c6c193608db0aed828a4159156698400876042fa608330fe9830cc18e61fcb0ef582f2c3fea0963047a8288c2b4615b105d48853ac8d308010bb187ffc2c820b41046087ac4156274c90b368204c10ce1fd70f878247c3cbe1fbf053f855fc13c60d170e9f876bc16d20ced3e14948a4a25209630fe1954a43e121755319487fd414ea5ea90fe982a2c3b72174f0542859947d795ea9860085c2c3b961eeb051c823d43b7215a30b4587dbc1866176b05618560c150a77c130549f6c492520a4104a8857c410620c5b052d87c6c193608db0aed931c2c1530c010b8882c34b652169b054d8290412a26729852691ca618623e1b05fd56ca615b61ffb056487544149953299c5082a72c6531fcb041587f4c1866170b0b459d4a63b720a38aa94c25c4150a4a810ad187dbc9e024929860095ec43d3951298ef582fac3fd61fd30619878cc2e161dcb0b45828ac14721ff50edc823d42eaa1dcd0f84548a62d3a17dd0f818af6af853169d1d0f87f4c13660c0b0ac58772c3dd60c51381485f74bfa20962b814d7f4412c61fc339e483024906232410f8a8853c3ede0c33063282ccc3d66168b05428c7bae7931f0904aa85d5415f2158304b187f0cd3921ff50415830cc16661eb30b458f97ad3930c01053a823d47c3e09cd061985a2c2b72174f064287c44182a7db105208254410620c5b052d8596c3e360c9b0b4d82cec17f60cbb3fc48a40ae99309890bb187ffc9f1215650eb282d943eca172705ab82fdc2bde1e1f068f87c7c3fce081f045782da48b620ced3ea487f4c3bd63ea704b187f0c2cca5530bea4c5a741366158b062882be42b0649490bee85d0c12c62ed5060652526fc921feb0f19828ac94921ff4bf24c258c3f864a490ffa820ac1866168b0adc82a142cca3ebd0b275292618020a751f0f830cc2d1615b90b27832143e220c153ed88290412a20831062d8296c3e360c9b059d82fec19767f89849c829341a1a0a78a7c4c262469521d48abc4c262418920a491a548c42478923fe8a5c4c200413125bf10ec085904ab120c490524856a478920888aac4c26242ec658890ef587fac10361fd30f19854cc136608f306058562c3b960a2b0fb983034111217090ea6826a42eaa0ba92fe888a8475421f65145a859b410ce1fd70f878247c3cbe157f3a788345ab11309890b4e85d8c3ffe096304118288c2fba0a3d3504875349c12157305b987f4c2c660c1b0fb582b0c108651090609859b410ce1fd70f878247c3cbe1fbf053f855fc3f120d170e9f82da419da7df0a884c26242ec61d6505b287d942f125e30a704c22242e1209a904aa85d541752480939045a826181a2ad104e15c826131217632e0487d9469523fe8ae04c5d8cc8121fd3145a8578cbc6164098e9985acc151616c119778284290131fff0b368219c3fae1f0f048f8797c3f7e0a7f0abf876bc1a2e1d3f06769d1c2b7e317d3041987f4c186615730fe582f2cfee1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f5504ce85f742e064b98afaac5d8ccea21fd30ef58258c3e267f50a3aac5a745db25e5533a887f4c18e61ff30b0582a2c16d61deb1bc6856e41586096305ae9bd44184617ab0ad882464186617090eec8282c3b16260aaf2ac5a74133a0bdd18c28310cb8aa1fd3060d8b01412c66ac505f5830cc13561fff04765f15613fa1ddcae2ac5a743ffe0b2b05b5877ac13860963061e997a4169968558b4e8b52411e60af30f7987f4c2c6615330fe582cac16d61deb0fd58246c12c64b950ace8d892972b08010b4e85d8c3ffe71950ffe87c4c18260ca3055182d7410be08b5065a8557c3fea0cad0ecf5c6561002169d0fff82b0c13860c431eb0822d4196a56958ffa82d32cd2b1f1b052351a561002169d0474833a4178e1f011e218b524188629110679572561002169d3c4a824043e02179d052e99892f12b169d0bb1950548a2a7315380a8200c1406159d0fce82b0caf4a0b6b0fb587f4c2c660b730f848222415624ca4b98ac2004131208e106708799c2c020b01269c998942f06383113ce51456100209890b4e85d8c3ffe1ffd380a87d8411c20ce105338580416024d39331285e0c4f3a1deb0bf587f4c2c66158b0bd9833e42da21d99056382da4150a219d04d3550561002169d045a8340411020b9d062e943e2e02b080104c48d3243e1208893d7282ac42d621ec904e4934e4af4a17831eb6876041a42162106519c7949bca1fd30ac59179419f14de58bb1877ac12c61f13325c517962ec6170b060d828e493cb088306095c7966f1a0ac30fe985dac3ed6158b0619858cc19f2080b105887864c9c97ae5840085d8ca4ca756528729b3e460f60c1334528208cb1f20b41046098a94c9cb170b05d5828e47ac268e58edc82b0ce1cb2bc10b4554396100209890b4e829546fb6248b1dc68b9d47b761d49256c828e41a521d7105b8876043a720cc131cc9bd4416ba0ac32da882eaaeacb176329149f9942d2617391b6485c2c3fa61d4b0ef58205482cb0a4504b15f9961312169d367c9d1943fa608f30ac582eac3a920b5d1eb082a541a5235eca932df694d0ca6cf93a3287f4c994a170333d25d1962ec608cb0ef58575412c6169511245a1962d3a17630b4999e943fa60aeb0ef58258c148a17dd0b115de962c421d80abd2d1c94837167a584c485a742ec608f3060d932943a920c1304ce834a45ac97da58400826242d3a46a51245875242ae20d290eb882dc45db26ea50fe985f4c994a1d8104ce83304b0b16ea58bb1877ac6f1a0963064992a628d4b1763367c8c1ec182668a5041193294c54b1fd304658de342baa0a9527c453296131208f30ac582eac3a923d61054a8a432d14b09630ef582fac2fd61fd30619858cc11e60b1b05658b3742ba95725840082604faa14725840085a742ec61f0104409e4943ffa08030f7182b0c16d61f6b0fe9858cc3dd60b732292ca6fc3e117925840085a7416ba34c90bd587c2418660d210fb885dc42c421d8b04f58be0417456625840085a743ffe44c5045a856d4d04a41b90474833a43f8e0b970efb85c3c191e168f0f4782e3cc60a470520125a096100209890b4e85d8c15024f78a012c20041312169d0bb187ffc83721f690474833a4172e170f064785a3c171e63050ac4902142e2a16953ce29b18412c61f1306098b634c97179c58bb19331413860b6b0fb587f4c2c660c1b05b985fac1826088904b18308c19621fc30b7b8599483096ac58bb18258c3bd60beb0fe9830cc18360b1b0f498304a998b160f0f568303c3a9a5010a262c20041312169d0fff943e42ed21f690474833a4178e1fc705cb877dc3fee170f064785a3c3d1e0b8f3182856242d924705204285c542d2a1f1504fb979143fa615730545877ac11120963065885ac43d921fc30b7b8cc042cca4e84af22c26242ec609b30b398562c18360c1322228258c17d66b5106198572416361e93362293ce4ce096c458ba187ab4181e54710ea688d72888b17630fe187c4c11260c230b7b83194f70a08890eb982dcc186616330fb58270cce0a1d4d183e5ee1613120cb10f64906141586177928c287c243ae60b730619858cc2d1617b30f5c85b443eee160f04f38221416d2367ca8c2c25c4f90a0cf0a0c2c5dac1866168b0f5c93a163eee0c150442834642b8a7a8585dd85eec3e360c9b046d8291c3af628a116c95f2162ef270850b1985ecc3d1616d10f5c8279c3eee160f05b4832144d6570858615877343fea6704a042c575411961fd304d98562cf06271513382c7ab4181d470584c485d8c14aa09c90ff282224a80a1572b182c2624e20a09630ef58206c3fa6153304798562c3ee61d490f8482a541a521f78b882c26242ec61fc32902822242ae60b730fe9858cc11e6158b060d82b2c3a920a95047c8ac2c2ba952058bb1832c4b1f26af90f7282954148a58052a02c7f4c2b160c1b1004823e2b00b09890bb1876cc2ae61d4b05b587c24102a4bf906098286c12360c330a998762c3de61f7906948752297f309890fb18314c10860ac3047c82c0c15721d8b0b07830cc4dd60cf31450875242c520d29056485b443dda09e70b88828a413b617db0f8d8766c148e1f4716008214c16256af98bb19b3e41826169504218575411f232d904655b3e613120c1b048d87f4c2a6608cb0f79932e2b1f3176306498308ce57215b0a87cc20041312169d0bb1955e42d024f798470833843cce0b8905ae8d3245aca0bab0fd5822243fa616330639877ac2c36096306098308c2b6155798400826242d3a176320dc832d4156a0aa70407877bc16be175f2d5c87fd49e721d4d0fe5820ac18560a2b0b158305c2f3e1fd30619858cc3c66153304798302c2b161eeb040582d2c2dd60acb0fb585dcc3fd60b0b0f848222412c643b90ea482a543ae20b7106948575417460c9305228210c7c4a08150561822e43bb143b984c485d8c2b1216b104e48588c2baa08e30f8987c541586353304b7855e43c320a851ac9506e61002169d0bb1876042fa631090fe987ff410060b6b056156ae63ffe) (ReplayFast.packedGroup 6 0xc6b05ae5b3b616ba2dc112845d3b62ec60bab0fd587f4c2c660b6b0b0d8f88493ca2d10a876c5a74d75a412d06068203413861fdd2dd65ddb6107a0b5cabb6c5cd42af6177b0f8d8266cc89a1e5b05185cdb63a922d4905b887c2286db0d0b211687c22badb157336b6c90c4d7594d6d8400826243f52566d0fe9876cc18e615730fe588f443ba20c0d0406824843e8229e10694856c41a11566d84c485a742fa608f305d58306c3a92412d343685ecc10e671ad0b19854cc18560ceb0606820343d86786d8fee826f416b9686d84008262447a21dd10b48834a43b021f4105a08303458e20d08abd6c571c3d2e47ad9f1891ab4d7595bad8aba82d72d75b169d047e82df416b953ad8b4887522c75b098905d587eac18d61fd30b19854cc2ae60af30499875245a92250905b883422e35b1db3043987f4c2a660c1b0675942b2dd5b0c010f4e85ba43dd20bd8b356c76442ba146ad85d587eac18d61fd30b19854cc3b660af3049989582f95b21e10b0d572b63fa61db30ee8532b6b6a208f2ba56c7a743ec617a30fd182c4c3bba1e470b4d8321ae15b0cfd05ae542b6825a09c2b056c291c162540ad863687eb410ed5f2d851987602de5b158b060d8be041825572d8f2382c4ace5b0c010f4e87ffc3e6a16b50f5a826d42bba0ca7046b87fdc2bde0bef0f2f8757c3ebe08df0b6f87b7c17021f5d0b6e856b43f6e09ad2e16504b62ec60cd311b0578b63e36163ab716c55643bf14e2d8bb18316c2c760c310518820e418720a910ef0826642bd26c4cb116c55c43b01422d8f1985dcaf85b09750ec0570b62bbe16d3043282a14ef9a09d316008291c2c8e1f1b064d8316c2ff60b87061882d4416861d43044e82132ef9b169d0bb199b34179e160532a6855f415fa1f7d0ebe82e7c16ba0a0d05d585eac3f560cfb057d87f4c186616330b4d8766c15161d8b0b0d8596c3a760c310518820e418720a910ef098932cd9b15950aac98b34142a17350bbd8266c3cb6764cb166de3342e6a157b0bbd87c6c133608db0f2d993361592155106185e336de9a155106188316c2cb61f1b0b4d82cec2d76093b11585bd3616860ac925a68236c3e360cad0b1d85a1cd69b0bfd041c52d36159208db066d87c6c1936163b0aad831ec17b217f10ba285c92ca9b0bcf22a6da534f29b1ead05cf565362e22088cb4a6c34b4ac9a0a6105d0894247ada41b8bf26c31843b4241b91eb687602ec9b0b51061855936b5aa0bceb326c5a74d6a2170904b1855cc78921fd31c7a8c4c2c49b15e9068c826642a9e6c4d97c089e041825744d844c87772a89b5f0d0520591361802171b046d9613614821e1105645213613821ec10562541363f7a0ca4b026c5b6419ea1ea0bfc6c2b6c107622d1056453e3618020a31062d8296c3cb61f1b064d8266c2e3608db0fed8291c2bb6177b0b83829045802798d0564876542de23622bcc6c7d8c3b62418d0614827b4a31b173505ca82c4a831b1f63051482a741a2a24d0a746c5a6418ea17c0ab46c7a242de20ac8a346c55442b2a0ac9050a85cd2951b0c010f4e82d0c1536175b049d87eec3d0e0a410f8c87ec4187238b105ec87a2417fa1e253846c54f41389508da04682622c11b1ead0eb7502362f521da90ea457c362e360a9b0f8d85a6c18b62280b386d0c341001470d840085a742ec6158b05d582d747ac20a032186c839c15f17d0d8b4e85d8c3ffa080305615d4363bb21633048559436131217630fff96b543cda096d0bd382c3c14be1fbf063f87e2414920ae304f19cad4f2ea17830621937d4841a7318a506c20043e12088914df912d2841b16f536fa875343a7e73f505ee910342b6a5010a206c20042d3a1ff528f487f2c10560a2b05008ff7c3fa60c330f19955642b161eb30ff585d546f2e081104b1828f4c65173f58b4e82d7480c20bab0ffa87f4c3f956df59d688270a9beb46f5068b87ea4e2a2169d377a82d74175617ab0fe9830cc2ae60bcb0f84877342ee96ef58400934e414027b18ab7ac7f4c2ae60888a37ac3344e63242f505ee94bd43dea5490a97ad97a43aea4a80a17ac20042d3a0b5d05d585eac3f560c6b0fe9830cc2c6615330b59855cc3fe6160b054582dac15d61deb05e58222c126609c304b187bd481c22eaf050082c842e423dcf051c820442e1215d90baa876e42c8a1e18aabac30e471621dfd0eee5e5d61002169d056182dac2ed61f6b067587f4c186616330a9985f4c2ce60c0b0b858562c3b960aab05d587bac14e6168b05b98242c185617eb04398258c9b6a15bd05ae82f74147a0c3d051187764fb6a0cd125da87604cbd251590fba825542eaa15a30ee6879642e1208f905a09d4a2976b0801050082c84f06a15b12c305f6d61a2e46b50ea6830329b6b0801275a87a8c2d7e51b5068b87ea43e125cb50b109aad2a36b0cd1065685f7c3fea15b52808874fa9d6b169d05ae830f43fea7318a35ac345cf6321fa922925aad6195a23d10bef5cad69baa7c613c5a58ad62b7a169ca15ac5d6411320bd8ae5ac7a8c13460cf0a65ac58cc2e561f6b325ac2d343d8544b594fb87602f16b08010b4e82d74175617ab0fd5821ac18d61fd30619858cc3c6615330e99855cc2c1608cb0fe582cac16d60aeb0ef5856cc14161d8b04a585aac13d6088b0625824cc12c65a350ec08a7dc111217090fd482554ac6a78310612879643bb20be90b11558d614721f39059c901842d815a35840087ffc8faa5bd51b64857548b421fa914df9e0d4906a1d790bc882484ad2a1ec2bc1ac20042e421f991389520d62df2174306069cc62c06b0c0105238791c3e36169b062d82a6c146267d58688829028fab09550f8a8bb7ab7ab3ee73eea85c24179a0ba30fcc9838414497dd58400834842c423240a6eac20042d3a099d05ee85f74a4521fdd04b1874fc3bd61fd30ac59db5414024d3904aa8de5ce63176d5b2f485f7cf6321fb505b48e37ab5ab080104c485a742ec65c950fd4825542eaa0ba9234a9a1542d021f610470833843cce160105808d3248eaa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f76bba1c5d8c93065f830b8a9f90c3eee51430b1482b2411b61f1b062d830c414620a910ef087de42b161d8b0fe9830cc15160b6b050d89e047221514384c487524d0866704bf21c30041a3272430f8d8316c2c760c31384e82f6415520ca12f8e82902e4871e9d046d856ec3e0e0ac90eca94a742b0a169b049d87eec71620c3934c185b12d087176305f29b20c2baa246b044194e6411955f83860087a742e6a7a850abd82dec2ef61f1b0b4d8266c2e3608db0f83824ec3cb60ac90618828c42ca20a4104e087b0471620c390ae29a60e2a7a1ddca4c1c26242ec61f630f7287754182a16150fbb9b20c11066af90ac499c1448d6748306098316c5f4608a30f8d8560c148e08c7311e5b20e138670e50f5c5d20e2ec60a310ef085ae41516168b0fe9830cc1836176b2cee8304a81070cd10fd487ab4181e1e6136be91c0cb5aa0cf6a381c5d8c3cf276fd340187ddc2c1e69110ada9d40ca6ba1ec304e18294cfab9750386009d80c2e6a4dfd0abd87c643e36171b046d82cec2d760a410564878e42ea24e038eac877e2ec070c010fb185e543f2a159505648236c15b61edb0f8d85a6c3b36085b05dd87bec3b760c870aa38561416263af1242683242d0071e9d0fb1830541a324dfd0bca87e542b2a0ac9046d82b6c3db61f1b0b4d8766c2c760bbb0edd8321c2a8e38b10ac282c4c3bba0b230b62537f63d3a17353d42855ec16f61f1b0b4d856ec3e0e093b05ec8e2c4187215590eee856149dfb153d0b625dbf62ec616f7251e82cb4121e15a32e7e8258c15460c13327e8306c148a56f4ae7ec26243bd66b510fe985ac4f03964fd8bb18304c18360a1b0fe9830cc11961f4b04ca8575281fb1e9d046d8336c15b61f1b064d85a6c2c761ebb063d876ec190e0bd904c285c6417721f250eee829f417f16d7d84c485d8c3ec616290ac482b24e67a08db056d87b6c19ee1f1b0b4d8766c10b6167b0abd87bec120e0c870aa39eef42e6a787d0fbb83054122a16f70589928f418a60c1305968306c121e1fd305b8855cc3e11787d860087d8c2a72160f3488856d4cf7a0b150fc98ebc43b260c910f6082cb4520567bd8fb185854cbb97bbd8fb187e542b2a0b1304fb85c4c3ae25d3ca1dec7f4c3b6615d0aeded16f43d396dbdacde82b24fd7a1d51235e596f63d060b12a2dec24ec190e5574acdec236c15b61f1b0b4d8316c15366ebd3f5ed52f413cd5ebd868c99a72dd7b0c310518830042c1e66bd84a899f528d7b0c310f2d8266c2e0e160f0b0e9e772a57b0c0106189c274f97b1e510520572f62f2a15510b9a96a74186154bd8ea699c12c97b1f530589512f62ec6158b0ec587f4c18660a8b050d89e04720940bdbaee830542d362500b79ec245416254f3d8bb1823cc97ba1fd3239ec2dac3bd609c3359ec7c4c12c54b3d85428279ae67b0a9530ee54cf616320a40b19ec270c12c60a531124574f62ec617150aca827dca27a0a250fe98252c16d60c330f618286c58e9513d8bb18306c827b16a306095f8f62d162bc104e15b8f62d360adaa71ec2c6417b1763d867a82b64cc7b1f510f50518f62cb60adb3266568f62e6a6a3d8b0a82c4a947b0c233dee940f412c5623d8589908f6143a1f52be1ec5d8c2cea1df50fe5830ac3fa61633060d87dac18261f830f61520f612c61d45281ec2fac1866164aa01ec58cc2d260acb0aea5bf7618020c310518879442aa2584ca3eec7f4c14957bdd85d28308c3bca0944a5eec5d8c19e61ef30619854cc3b16091b36eec304c9bbb084311f05d776182a0d1915c05977616260a1d3ceec33b4153959dd84e18220c3eee160f28eec7c44146161dd8bb1856443b521f790ac58762c3fa60c330b59876cc16d60a1b04e88270c7c420c1304418584285bb17630fb18562c18363241047c82a442b060843060985c4c18620c5b0f2d87c6c133616fb05fd8291c2e0e0b13050e85934153a1eed0f065ed7618020c310518825443c220a40a9aec7b94182a515d0fbb5f5761312176304418304c1836091b0fe9854cc15161ef30ea487f8417ca16b8a8aec262416d6176b0fe9830cc11e6168b0ea487f846601665d8f5e82d728cbb08010ef585fac3fd61fd30b19878ccc739625d840082dac3ed60ceb0fe9858cc2a6617d30479830ac10e66d9cac2ec304c4c220b5ca42ec58641689705d8b4e85f4c12661fd30a9987f2c16d60c6b0efa8270c3fba0b5ca3cec2d643bb97b9d8f4e85bc4114a172504be8318aa73b36e1287658e762fa608f30bd9828acdb3b1d811b7094234101a09210ae85167618621ff92ccecbe4418b5699d868882a3468d60a30a8cec326c14b5619d8600830c418b61f1b0b8d87f6c14820af10f5459a7671620c39344e821e2b53b177b04cd8796a953b1e89065485cd2a53b1f630b9d82aec16f60b070f23824e410f217350b5482154153a0b9305895a276127a1ddca44ecf5b46211709d8488828c2a13b1f592826820e2813b0c9b0f1d5fc7613820bd8af8ec5c6c15361f1b0b4d8316c15b60a31058882b22b63b08092d6a5ac76fc9a0800a58ec20042cc25c1ca98ec2bf47c61631d8b858562c9ab17d1d8400826242fa608f33a8ed4eb43b01551db5d68f8c2ca3b1d71044a82892f23b1d4d0ecf5647611e60af30fe9858cc2c161fab237687762fc3b08830f5c5787610020989139087b243b0217710484518762c36412cbd0ec76cc3f661fd30f198306c2d96412d0aea5087610667c1d86198282ab83b17a10ec05b07610021d8105b085f4c3fa61f32a20ec873cbbd9781d847987522b03b169d0ee185d8a903b17630be9828cc3fa61633046582dac15e6161b16a4904b4e7d967ed84a5828928fdb1f170f82878bab7db0c170f828773a97db43ed04005cfb62baa0ac30bf28802287db17d3238687602bbdb09890b4e85d8c11e60c1b0ea48b524825a0b71054a87c2416e61633056587dac2baa17e506098210c15861da33376c7c0c16b946ed8b4e85df4e1595aed84c482eac3f561fd30b19855cc15e6736cbe76c54ccb9db) (ReplayFast.packedGroup 6 0x164b0af285ac43c89500b8b4e85d8cb3e61fd30be982eac18360c13251e87cbc155e76130ff294dcc10020989041185c0c12c64119356282fac2b920c3335a88272c4a121d4105da567ce2ae60a4b0465877ac12c66ef3251e9fbce3e5e15a33cb95bbce1312176306098286c2c361e1b048d830cc2c661e330a99856cc3b16094b05198212c3f560c8b0f798b524dce61d49307987cbcfce615e50b5889c042ba960f384c492dcc2baa0a2533318272417ca177105578222414722e713c1898dca96e71f1531b95cdce1446537384d182d72c6e70989373987524fce615a32cb985754104a0b090b589e5ce165a15aeacb9c2624ccc609c90557822244a121ead0f575f9cec9fa15e50f975b9ce2d3a651d04b787cbc14460b5d0f5185dbca4e615d521399928aa4e70a450444909ce4a120cad0eb7571ce100209890b4e85d8c2ed208e9067482ba4178e15970ffb85a3c12021f010bce82974d0260b490b649aecc14ca166504fb85bdc947a50d2b5d9dee4ce7654bb384f68214ae76709890bb19f34c2dee0aed201993ccca06665330f72834543c2a1f7739598304ccf460c1b048d9428c3fa615330b59876cc151608cb0f7985ae42baa1d490b948204447a26704b959c7d8c18a60b130b238791c128e0c9b0b4d8266c2ab61ebb063d876ec3e7609850f1c99d4c180215590b92877e411420b2d0bf853cce13120cf725ee93c8c8ea62d490ea487f4cccc609e50ab9879ac3bd60963052282c2416e24a9906418bd2aca671e9d0bb187d8ca06617350abd875ec16f61f1b064d85a6c2b76087b0f838291c168e093b04c29d0cc18260c5305899a14c3fa6761304fb85564f5c60bd93ae1820e2e8670989050d8246c1866153304a587bcc3a9208a33a51540ce131248d30bb1500ce2ec616050f028341416aa0cf70fbb8279c3c2a0b1124e98304c18a65753060085cd4edc61d7b0bbd85a6c1936099b054d8576c3cb60a2905e8829c4f97949d384c48306c1436091b0fe9830cc2a660a4b04a587bcc3c8a1d4906588228cca3a0a2904fb8776c2b2a15590b4d9eb8af9a709890bb187614142a5b530b028781419ee1f77068c937f491a7159504fb9434e2d460c13050d8246c1866153304a587bcc8c2557538aca99d4e2d4609f6a3a9d2f745a926af8ada9dbe4c18a6415328a987f4c1546090f0b0787bb43ec65953342982c4c148e1f1b04839c54ab2a70b47064d8341ce2a70c1d054e5454ed1464f23067b5054e3ec617350abd875ec3e360c9b0b8d821ec148e0b470589827b4d0a61fd3289e93c8c13ee0cf70aac8300411460aa305528243c17e20a410f8c937f2d0a7176305b5877ac12c61fc305298214c16060ac2b7c9c5d8c18260c1b0fe982bac3bd628babdc9c5d8c2e264a3d0b7b8285485260b550baa82954192617e525518258c3eee1deb0fe98562cec2609f7068c93a4c2b2a0cf733128c90415a242dd04f353a4e2e6a157b0ebd82dec3e360c9b0b4d82cec3e0e0cbb049d937f48645429384c487a743ec67a133709827dca22655130fe9823cc5a921d492189857542e2a0a950b9a833dc2af615590f8d82cec2d761f07052382c4c9bfa0d19044c878e43bba1e4305fc50c4e19960acb0619858cc2d1617eb22895544e15161deb2289df87412c61f770fe1834642ce215c4a889c7d8c17767a850f8d82e54c1596e138ad182cb4121d761384c4823cc3c964613b28e87522f4271f630b02878141a0a0cf70fbb8279c16220d1926fe87e5416260a470f8d858ec11761fb90f7c82f62d02755630b02878143caa0b55067b87ddcaec657e3251e9a00c2ded57e38f4e85d8cb3c61fd3060d944f4d1460c1304fb8314c2ab276e30b4d824ec190e680305ec820e4f5c617192ae15678e149608a325718314c2d4609f70aac85654edc6169b34019eb8aedc71f6305bd8791c8dc76f3d0b9a5eb8e3b760a7b04c287c9295c709890bb18304ccf460a1b048d830cc2a66680304a587bcc2dee1e450b58828243a920a250b14827dc159215590aca8236c81fa1f1b0abd85cd2aec7176305328599413ee16f7251e944f43fa60a4b0f2285a8c182667a3050d82824eac70c3333f65558e2ec6772337d19398c2eaa426306098246c14ca16650a99827dc2dee1ef333315398eb8c6176321318304accc709890af2944f43a921fd30eb8855cc3bd6416505845098e2d460a6504fb5718e13120c1b050d8246c3fa60c330a998292c12961ef305328599413ee16f7328e9fe8e3c8a16b10ea45be8e947a16650b7b5de8e162608550b9a59e8e2ec60c13060d8286c12361fd30619854cc2ae61deb04a587bcc12c62d4931515d68e2d720c82aad1c5d8c11e61ef30fe9854cc16d6091b163a87b0aa34717630fe187c4c13866c830fb587ddc2c660c15068c82dcc2b8a0cb104445aa8e8e7a1762a551c5d8c2d260c933c4858a8e131264b90f8487524ca3a54b8a651c794c2ec574a3b28e97c8c13ed64a384c4992e43e120b290ea45a28e2b2a513d04fb5c28e14a61ec2a851cb5243c1208f323ee87912be4715590f925bc8e119615d4a791df48c2ec57723b6de9d48aae4708db056d85b6c3e36169b04cd858ec11760c870f9d90c8e12726d22be91c562c18366ddcb691d7af43d394d23860d8304aea470c0120418279ccb86463d0b4d82a6c12761dbb053d8321cd446179505648236c3e360c5b0618828c43ca215f93f8e82902d4470c0135e197e0c182a16150f7287ddcd90608830b079a08c3e360c5b0618828c43ca267d4b411c5d8c3ec608db059d85aec148e0ac90f1c82c4c2aa20c530ffc8304c2b067bc3860d96f0eb6a21ec2b5e1c7a74130a0b2d04878568c13ee155905ec820e43e4a75c3859e9570e3f7a1ddcb2e1c5d8c19ee4f3d16a49dd0c2dee4a3d05968243c2b4609f72e6192b0c2e6a1ee5357c82a8c2d620c130f2291f7418354ac38abd85dec3e36099b046d8796c79015cc3860085c543b2a0ac9046d82b6c3e36169b062d82a6c18620a310548877843ef20951225e82904e13a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x653b369d87a14ce766eab3d9d59cee2c0a09053ab55ecee10025d3b39759d5ac907a1e790f589c05418421d80ae9dd1d6cd9b56d3b8400826243c6209310584594ee2eaa493b3a0d8795c18ca0a56a49dc7a145a9209453dad584ee2d3a5fdb0ede958ec2c0a09050b6a937aaac77080104ec9f0ec5a924deb0f3c87e648372701504a08309416117c3b8400826242ec608e1067082c04cf5616590f3c8b5943e2a5ad506098e9043bca1e0905a25ff6e3e0609b8afedc200413121e310698921aaafb7080104c498facf9367edb0f18824c41a62163726ed8295c18ca1e570ad189b129bb717630611985ac3c8a17550584855cc3ee61fd30a9982eac1836081b39555fb6e1002525b236d9f434ad361f6b06109d4328db7080135ad9ed6c8eb66cdb16a482bccb23a1633061083184be596cdb84009136c18420d2121b68776289b708013fad87f4c2c16364106309ac743b02421d04ac5fd6e100217d306058760412b20c610f3c9e2528eb71dbd0b4e5ed6e124e0c650f135ad6e10020c2305119b1ac6c820c21063085584aab63d6d3cd587602aab7080104c485a742ec60b5d0bd587eac18d60c330b19854cc1416161b04998256418261d8137a885a5411c20ce118c25a96e2eaa1e090f225c96e9d561762a92dc2e642f32569b3fcd82ea42b52585b0fe98582c6c820c61342d8a782b0b716a32f4d5a16e2c1636410ad1855843b4e0cad0b535fe6e100209890b4e85d8cdb36160105c4830942d461fc52f4d87f4c2ae608cb058485754c5a20c932c2e5b66e10021763061285a8c3f8a5e9b0fe9855cc11961f090aea8318419261d813e568304abd37169d0bb182eac1836544aab4dc20043cce7d0d05b587dac3fa616330be98242c3b020c611b205f26e9a3667ab39759c1acc93616650fd75926e2d3a489b16a4876f4d13716a329255226e1002169d0ede830942d46471b0f3c8d3243f32789520dc825041611471b840085a742ec641eb041185f7418263875050d8308418660a0b0b2c5346e2d3a0c2305119206cc2d6641b330d876f4a235491b8b4a9a06c2ba9511b840085a7416ba17ab06198282c14b21e59061091c92cc3708010b4e85d54e8361dbd05ae85eac3f560c330b198282c15e61e5905808b522e83708013c0d82622c837176334d5904f2f0371e31069887912d03709e506415206e3cce16373e868299416d61f6b0475833bc3fa616330f19823cc16e616cb16a487f14184a73eb8aea82914161163eb8b02824142daa49eb05329e32a9bd708010ef58206c3fa61533060587dcce2d61658a4f5dabac184608233975907ae1002169d0ede8309416ba0bab0bd587f4c186615730505923aad5d7776b31759cbae14ca16650f9758bae1002169d0bb185a8c18260c1b050d87f4c186615730505876f4184a48eb8b2c830843e1150eb8400826243b020b61047082b84129a1d8cbbb5c5d8c8ed6536b060951dae2d3a0a1b34d5830cc14161dbd052c54dae2d3a16a33ab59a42c3b7a17ab3e0e82962ead708010ef58206c3fa61533060587dcc18b2716b8610834843e11616b8bb18292c2c961fd3061982eac18360beb3955599ae100209892835826041a62163734359c1ac14ca1e570b519a6ac6a416c6b8bb18582c1a161fd30f1982eac18361feb39555a1ae947a706aa435d20f4e0d71665052b541ae100209893c5585a043cce160105c49baac8f5667ab8b328789a8f5769ab2cd58308c3bca09630ef582fac3fa60c3305d5829cc2c9609ab058d82d14dd9653730b4e5e6ae3d5a16a6acd5d04f42ec569ab8b4e8306c2c361fd30b19877ac3f56737304b15baae14ca0926a755c5e2c10960c4b0fe9858cc3c661deb0b0d821ace557690b060954aaed4960800b155c294c19462c850561572ae2d3a17630f898208cccba0ac2b255c25bc18ca0aaebc55c5a742ec609d9053285994919678cb219587cbc155e16850bc58212c18961fd30b19878cc3bd6161b04358258c134616a32a2550cae13124acb16a49f8ac2f0a0b850af28258c3a921deb040d87f4c2a66178b0fb987a143ae20b08bf15da8ac2d46096f0f4285e2c18961fd30f19877ac10d6690ab515c5d8ce8561e850bc58212c3fa616330ef58586c58b60962ba15c20041312169d0bb199b2c3fa60bab060d8304c1846096305f585fac3fd6081b0619858cc3c66153305398592c13560b1b056582acc14561f7305a285ac43d621d49044a875c474821f0906828268cfd9608b5065a8220416c21df504619c342fd97169d05ae9bb2e2e0670d0a765c7d8c148e08c7325e59b2e2ae61deb04b1821142f8a0b08a565c5d8c11e60af30f7987f4c2c6615330ef58212c123609630f428308c827978cb86778568cd1970b2d0adf5232e2d3a17632a45878141a0a16d50f2a82d54f4961e5d0ace8338c19de1faf066787c5c131215a30adf9852c3fa60a4b0575825143c8a0cb10b588a7dce2961d4914f0833cc2ee27562b8a5c58a448961f3eb0a5c5f4cec2616b10f228592c18661d73044489424195a0c3ebd25d762cc8967ef2b525c2ac42f921e4104445492e2d3a1763057987bcc2c6615330fd58246ca8973ef105ae5912e1312169d0bb1928f418260c1b050d8586c12361fd30619858cc2a660a4b04a587eac3de609450f228288c2d621d49328e825bc16ba1ea3059685dbabb17080104c485d8c2d46096f0f978594c1946728b348582eac2f561fab063587f4c186616330a99855cc149617f30579824cc3c8a16b10f589942c3a91728b8b4e877ac17d61fd3061982eac2c960b5d051182512a9176c0b280585a8c12de1f2f308587f4c2fa608f305f982eac5a92690b0bf58206c2c661533056587dcc100209890b4e85d8c3ca6165306518575416ba15e5051187524907a1eb13285c76042ae21f090fe0822a2d217169d04b18288c19460b5cb085c5a742ec615730465877ac12c60a2305518794c1946176f05ae87eac18d616330a9982bcc12662d49293985752d8177d0d067787ebc16d6176b0fe9830ccec26) (ReplayFast.packedGroup 6 0x6857860087a743ec60b5106188316c3cb61f1b04cd85aec2df60bfb05238231c2ef6170716009345a972f08830adc87ae41032389104085f65e3e221711058a5b65e13121fff04f285754192a1e950f42875243eda16b10be4832e43c8961978bb19a42c3ca61fab0aea858cc15e62d48ab4bc2004d6a21f092e7e87ac4c4596a97983c8313a952f1763284b9725c18260aa33e4bc2cb4105d5c978b4e8306c2c361fd30b19877ac3f560963051182d74165a1ea304175425e18021e9d0fb182d4418620c5b052d8796c3e360c9b04cd8236c2d7616fb05fd8291c118e0b470bbd85c1c58026617268bc2c4cca2e09b52bf35945e3ec60b13050e87e542a8657e7054e93b2c2e6a0805177892b9cbbf61e0d0592830a44d656617aff382a742c3a0c1d0564834542e6a15950bb19e05c144609630ef587f4c18360c13055185a8c2edd7817b4b39051c3fa60b6b0ef582b0c12c60b030fe191f9abfcf1f6304f687e4cb97a0ac8abf3c28742a86164ca3f3c345497657be78600826243d3a17630ac19a59c144609630ef585fac3fa6163304798306c1596172b0fb58b52418260c530fc18554c2baa1ee504f2857943a9216292d7387ad4136a0bcf05a899ca2b5cf1fff05a69339a95cf0c010f4e87ba413d20af705a8830c4b33a17f8a673c30043d3a09c305819fd9c2dd209e9057b823dc10f20b51065d9467418617f678fb195feceb0e2c01058992d9c18620a3105a8825449c0e1fcea5b3c316c14b61f1b064d8236c2bb60b470564827b46ea208530b66906328acf165b231e85c44146169678b4e85d8cbcce0c130b0d858cc3f56665caf33c294c2ec56e678ff887a829ccf1e791a649227413b2626706538235c8a9a1fb6a533c5e2c2c960acb2ed35899e100209893e1387d8411c20ce10be392e9caf4e1fd30545879ac16d61deb04b18288cdea20b2d05618769cbeaa6407052a9d68aaf4f17630ac58306c182608430b4a82be2974f1f630b898269caff67587160099772bb4f098916a4857543e2a0a950f42875242d621544acd3c5c643bb969a78b4e85d8cca1a74a704ce8288cf98e34a904b18310c5a921deb0bf587f4c2c660c1b056587dac18260ac30b4a948a42baa31850af287e449f1174a78fff9bd44bc4e58270fe987ccc13e608cb059587aac3cd60b6b0f6182b0c169a08010b4e85d8c3ffe0c830fb682794a24e0c13050d8586c12360c330b19854cc1a561fab0f7982d745a9215bd367c94aaca1d616b13893c2084161151278b4a8328c2baa34a916a45789e2ec61deb05f585fac3fa60c330b19823cc1836096b056587dac5a920c13248d82b0af84f1fff0f469f71c2dea60273e639bd44e04e5e872c13c5d8c17560c1b39555c09e3ffe4cb50bf55809e2ec61fff04718308c12c61deb0bf587f4c2c660bab060d85cac3ed60b4d1c705cf1e100209890f18834c42a897dc7840082624bd8e1e310498834c43d2e5725058485d54c38e0c2304b1940f42a8961c7b0b59a96cc80e26c4af63ddb1c156e5b0705075db1e2d3a17632bfd8b004ed0e758724239d91ca18e7cc705969ac1c17bd7cc78bb187ffc144609630ef585fac3fa61633060d85cac3ed60c1305a68f882a18f169d0bb187d8cb60e494704ce8288c12c61deb0bf587f4c2c660c0b0ac58306c3ed60c1306298210c2d2a0b130561831dc2dda5229054e93774ce1a0c1d1ae887962928f169d0bb182cb4d60e0a76a0a3c5a742ec60bab060d8c63416b976478bb187d8c11c617130ef28308c947a0b1304b1828743bd60beb054e87f4c1866176d0bc582c6c3d261e850b81917943e2a3666a423c20042bd20bd9061c8e2c41332510705ee9761c18465a8704b18280410321deb0fe9826cc2e16158b05d5828e47ac2235caec3dbd44b30e0b2d3c435d61e2e0e5f0704cd82544f30f1e5b06185661e10021fff043b994342a821d810fe09981cbd0f1fd3059582dacc9697687849d9181c2d361d510b2d830c2b50f1f630b898779418460b1304b18287417d60a9d061985db410160b1b0f498220c2c3178878b4e96c1c14ee640706118258c3bd61fd305d58c0c2be0f09070b8387c6c13361e5b0618828c43aa2644cad83c9424ca196b078f5182a8cb0b973078f818c342a60f0a3127c68316c3de209510f8d85e6cc09975078f4e82f6410720b3d28838218c5da27ae30b4d8331aa20f1e9d05a18777417fa1f070f8d85a1a9c0f0c01068885c44a8996607b79685d8a8c0f163b049d87c6c2d36171b046d8596ceff562078b4e8306c2c361fd30b1982dac3f56776d05615901e2d3a17630f5182a8c18260c1b0b0d87f4c2c661deb0fd582d743efa0a3d04b15dfeef6ba0ac8abfdc291c3c8e15470f8d85a6c3b360c5b054d87b6cc7f70c313dae8b202fbf742fb0f5b577ee16a21f633f7d830c4183a0c5b0f8d82fec148e08c70f268b00416261fcd0fca87d4afdf71f6305a8830c418b61f1b0bc38291c118e0a63160082c4c3f2a423cb97dc26242ec617650f4250bee2b2a7cfb85a885564100a211b0b5d5d3ee13121e291826593ee2d3a1ebd10645e3ee182a0d1926fe5a3ee2d3a17630ab982dcc3fa6163305d587dacc5556f7b840085a742ec60c3533359daec114e1f5705af82204173a0c5d2d3d85d542daa1fa916a4823cc19e60af30f7987f4c186616330a99877ac1416084b048d8258cacf616a306098308c2cca0aaeab3dd92ac12b21e8528519a152b4f74a7b0532825ba94f717633cdd95eec12c61deb05f585fac3fa60c330b198302c1836096b056587dac13b216590b3287c54155e15d51d208279418260843064182b0aaf7709d90b3282abc18464dbb0f8a85d8c2d460c2506098306c3fa6157304659cfaa9b7717630b2c8282c186616a31ed45e6ee2ec616050482859649bd60a0b0b328258c18660aaf0b518286c58b576bb8b4e95f6c12c61deb05f585fac10361fd30619858cc2a6617d304798302c2f160c1b0b2582b2c3ed61f733f9d8799c2c6e1f9d3e868b5242c0a090526f55fceec276))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb0615856f43bea1d410bda59dbe6b1a64d6a3b7c5a742ec65eaf22d78238c99465d6f31b7c2d74d2ce5bc305d5575be2d3a17632a489a5bc2fba656f84b185fac2c661f6b38515a5be1002169d0bb18270c5cea0b6b0bb587dac11d64b1d0fe9830cc2c661e3304d98302c2e16158b0ee5878ac12560bab0b4582d2c185617eb0b659ed5c3bea096305108294c2ca60aa30b51828f43b0208f50f2c87904875e160d05c69aebc9e467de927c482f9414716baf84c4858e410a27fdb0ac482052875f15d53472828e46e2255af0b0682e32ab5f09890494821428b5f169d0bb18304cd5461fd305d597a6c16ba096314188c482bd5f169d060d8586c3fa6163305b5877ac3f563c8504e15aabe19aa0ad50b2a87554d89e57d70ad287e94e95e4caf8ad687b9ae95f08010b4e974bc13860b6b0bb587dac3fa60c330b198302c2e160bab0b45859ac1856404f0500879043a8215410edc877d4147262b505ae879643c7a08233e27574be1002169d0581964bc3a821fdd3dc7881fc1055592f8b4e9753ce45e0b830fc1958bcf87a16750b81877d49c5f0b5d121887f2aac5f169d251782d742f560c3304f582e8a945f1703254c5c8be1002169d0bb197b3c133a17030f819473c809e0a0138e78304c14361e1b0619878cc2b660a0b0ec5875ac19161e590521828e43cf21f793c1882a442c520c31062d8296c2cb61f1b064d85a6c11b60b3b065d824ec15926ead1ba8856b43aee16b7049c8785414f171cf84219713aa39f17630fe587f4c18362c74af67c5a748d9e1df50fe587f4c1756665ca367c20042d3a0a750510826f416ba0bab0bd587eac3fa60c330b1982a2c3f961e6b2f078282c3b161d6b04458586c3c8215410f2c9cd3ce9da0a390fbc82a4418620c5b0f8d82fec148e15ad05bb875dc7821734f8bb1858e4148616b904718320aba9f08010b4e87b0c16d61f6b0fe9858cc1816170b0ee582eac18360c2b2027877d414025a4f3b27856f416b9764f8b4e85d8c133a17031c82823d2b49f169d0f3a82d743cb217030f81828e4f89f4f232e27c56b4a7ed6c4f8432826944a1216970f7785f4c7fc21fd30b9782dac2b2a1ec30ac19f3ea809f7b8f2beb5fe3e10021ec305b587f4c2fa6092b0ec087f043b197b8f8400826242d3a17630fff82e942b4a1fa52f0787f4c2fa608f305f985c2c2b161e2b049587cac155615ab05d587bac18361d810ba68288410421fc10610877d4961e1ec30b7c85dac2c720c3305398202c139609ab058d826c4b61e0a190bda826743fba0c3d0b0687634fe1e0c130fb68594cc11f307d045487522fe1f09890bb187ffc11c61e9305d1823b440421589040e56c3e2f6a410f0b4e52c3e2d3a15830ad687b9cb46e7dfb1eb08be04c63a38e1330387f742c7a176b061987acc2d1609ab058d8aa444f01410f8fee858f4d9055e0f840085a743e661ecb05b58758413860a2134fb877d2d41f169d0bb1833446a6215ad24fb9c5dc19aa5ff73a7b821846dc2625d0519824cc13861ec30b19854cc3e0608830b0d831acbeed5ff7a9fb82194134a1da50427877fc2ffe24710f6787bbc14de73f78aca9e3eaa7ef17770f5b82ddc3aee0ab70b5b968dc174a15953c7d826da8bef169d06069e1b4101969f78fee85ed293ef09890b6982b5413aa412d0bbb8306c2c36091b316b879843fa616330a99994dc3b661573051987bccbe722190a17bc2004181a5d770fa0972b4175574f78b4e85d8cb6ee625d04e187b0c3e06088327bb87f2c3fa60bab060d97dde16ba1d83060953dde2d3a0c0d040685ed4137a34310f6556dde2fc21dd10ed985ecc3fa6163305d5830acbaef08010b4e83034101a24210fa082d743ba209bd34bbc21cc87d21ec2b8bbd5edc2eee6177bf1b82184ecee1fd3047994234f4ed76778fe582dacd5462421326b5e9de2d3a176305d5911dc181a0c2b0515858cc3c661f6b0ff587b0c12c60a530f5e97a6a88ef08010b4e952443e820b5d0ee885ecc10e616330a99830ac19d6080d04de87b0aaf6f080104c485a742ec61fa90f30994dcc4ba09c30f619b2dcad6e1fd30be985d2c17560c1b2b36876042b126eb70fee8f73c16ba080d0ec1830ac18260995201e5bade100227310b108e9c2ad6f080104c4876cc2ae61fcb3b9b857443ba20889040685ca412421ec914f05b2de2d3a58b70606820343fba09bd12df98cdab16f1fcb0615828ac3fa616330f1985f4cacda17b30bb9978743ba1773784c485acc3b661573046587744111215d5055c87b242c216337840085a742fa60bab0ec082d742ee21fdd1d38594dea8a20c0d0fe5830ac3fa616332b3685ecc4e4161378f5b82194e2a17e378b4e85d8c8cba625d04b18270c3d861f130bee9a59ab46f08650ad2856da946f1deb0bf587f4c2c660bab060d87dacd86f1ec3261bc5a742ec61f8305c18304c62420b5cac1bcac84187168378f4e87d8c16260a1d27658590c2a862110afebc77fc18da1d76a7ebc26b42bbd77d784d695f5e2b5a1776b3ebc30c41462709d05888d202d7af1e833fb352f5e3ec653571ea89135ac7af1f63062d8796c3e36099b046d8291c2ef677a305645175e2d061ddcbcebc30043d3a0c5b0b2d87c6c2d36171b0f83824ec10720c390b8c82c643bba08d9052051b5e18721d59299e56b5e1a5a162d053b52b5e2b5a0c76b96bc2d3c182a09aeb16bc306c2c361fd30b1987f2c1466250904065535e3d465e9ab26bda59c3d8544d7ae5e85cd4aeda177b0f288266cf30d50d78fb1856542f4646e2bfabc7ab410ed5f578b4e95d5c12c60a23181855d5ed6ae169cb3abc288c16b947578f5682f7af6af169d34859ad5e3efa1d7d05ae5cd5eda761e96a9abc291c3c8e15470f8d85a6c3b360c5b054d87b6cdfb9655784c485d8c2baa61570609832543d2a1e853fd15855ef7ba1dc50f425f95e3e36163b37565b95e9cce4a970b8987794184609630ef582fac10361fd30619854cc2fa608f30b2587dcce78e68570f5b8289c5a925697128487ab42f9d) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d67c08270c2ed61f6b0619858cc13960c2b0b4e856f476c5cf81e6c0b5e04409a69770f6875e0612c2cb81066a859543aaa15a505d282744124e1e270ed9a7a041765cb818b4e85d8ccede1f1304b182fac2fd61feb0619858cc3c6609cb0fb5828ac3d8609bd1db1736062ec60ac72d0fbc604cede08e30b8987c4cd54609630fe985fac17560c1b0b1987dac71c2685705137c6062caa1d550432856943f4a0ba50eb08249c3c4e1f330459a7a063fa60c3333a88202c2d160a270f0c856542d7278fb041369a062d3ae4815a4082d74175617ab0fe9830cc3fe60a8b05b58282c3b161ec34900859543aaa15a50fd282e94124e1e590f13878643ef216b905139cfdc104db481ac2f9a825f4025490f240c5a751e0271ad04e182dac3ed61fd30b198772c12560bab0659830ac16ba8081066a821943f4a09d10eb0602062ec65491347f877d414a60aa30b2982e3411e98f018b4e82c0db2029b0105ae82eac3fa61db305b5827443d860cd5490066c062d3a17630fee85c0c2fbaad0151808274419aa656f347f68c063b6617b30fe9858cc3b960c1b06159d93c3be9ad018bb1928dcf87a0963066a8569413a24a2f0ed987e0c2ca61fd3049582e33b2030ac7708087c0c134e08270f88828c418b61f1b0523b3803c203169d05ae82eac3fa61f3305b587b0d240208650fd2875839c031f630f818269c104e1f117d009a3fc18a60b130b76957bbf40308655d00c56b42b8dda01a33f87d7c2bbe16d338ff98ffdd00259ff71009a7fb24036aa334b3788061002169d0419828cc1266705d0619858cc2a660a217c00730062d3a36e10ad0820cc14660933382e830cc2c6615337c00c2f2c2c360c6b3b2782d73d003169d0bb190ffc1606585f05ae82eac2f561fab0fe9830cc2c661db30f6587f2c16d61d6b0579830343d866967302f8238c142e0a43103085ed2c7ff65ff2d0f50ffee35a09c3350482dace9be1fd30479986facbff69ff0b4e87af48fbd59ffafef9a7fe4a1249ff8ad687edae3ff6eff05c1879d4c43e1ec33d7f82032ddff4f7f257f9c1746dc20a17327f953baf5ff7d3f05b587f4cc47d4aff8b3a8317cb9fe47df128485ab43f6d5cff8fc1923fc6dc20a17347f993fe2b4a0ba50ab799cb42d5d68ffaf57916ba91ff17630be9828ccbfbe1fd30b19940fcdeff161b060953dfed2fe1f832dbf859d4a6fe457f2fef56dfe2d3a6df504069617c9c5d537f8400825d42cea098d0ec0915fce35a6a090fa087b44e9bd457fab17950fc2b4a45aeb4bfc20042d3a621f23ef87b0c181a080d05b5825d43fa61d8105d5876d416b9467f8b4e85d8cb7be17fd0ffe8200c18060a0304c7827fc2b3a1f9d067187b8c2bfe16c30b6982dac2ed61f6b067587f4c186616330a9985f4c136608f306058562c2f161e4b0ee587bac2dd60b730485830ac2fd6087320df82e9412c665bf22df820342cea68cab2dfde6fc8b7f250928df5e6fe101a0b2d0adf875d481c251bf8ad6855dac37f46bf0400506fe10021faf0b4291cfc181a080d279f9aafc8d7f508d312e87d043ba16abf840087c5cb17e64bf2e5f824842e420cf8ae5fc20043b02235d05608d9043cb164bf8ad28568c3e2a6f3eac5fc78bcd0ae1615226b85c542b2a0cef0ad28568cde7f2091047a53cfe2cea162304b1856941745473f928492c746dc215770f8b934fcfa7e16750b56856fafa7f08010efa87504ff1d4d3fbac3938fc3c5e685705a885854186244d7062d856543e360cef046d8568cbfce71530adf538fe10026a3f0efa875043b021fc10610833e2d47f08010510823d4426e235cb11fc78ac2c19423f8af382a5c112e17e705f39a00c3bcd543f860d8586c3fa616330fe582dac3f56703fa2fb87b0aa07f176304719aa8c2b4a562eafefc5f4c14661fd30b1982dac8c3a09c2a3efc5f4ce13e0a32adefc5a74d41e441f352f9d37cc3be55df20968270cdbea0b6b2a0f8d0c2abbf169d060d8586c3fa616330fe587eac101a541f05ae5877e10026adf20968306c2c361fd30b1987f2c14660c0d0406876d4d9bd6adf84008270cdbea6a0905b5876d43fa617d3366fc76043aea641eba6fc20041312169d0bb187ffc2da609c336fa9a82416d6176b0fb587f4c186616330be9823cc17e6170b0f9582aac2b560bab0f75829cc13560b1b061585d34c56a0b5d0b1e830f43b6a54910ec0833542caa1d55043282e942b4a0b210b908248412ea1d7504d89fc3c17461f6d33038594c2c72608eb52fc5a7416065a1f364f85b4cb0be0b5d302f82eac3fa60b6b0f619a59cd546086526575617e2d3a17030fee83034a39e621eb02fc20041312169d0bb182d74175617ab0fd587f4c1866163304f987f2c16d617f3057983034101a1ec30ada9a59c11c60883054985a4cd5464f77066a8595410ca15a50fa0833042f92562f0ea4857343b9a1629045482a4418620c5b052d87c6c193608db04fd82b2415da37510b4692b5ad93f169d0eff85ffc2d2e561f3f8f82d74de3e0bab0fd59c27e3fa6163305b58586ce83d7f1fb9839e87c157d6f1f840085a742ec60b5d37a882eac2f561fab043587f4c186616330f1982a2c3f961e6b0eb58222c2c360cab06068304c2e9a1f8304a982cb42f7e15ad1b1085ddc3e820cc1056098eb475c2734eab0fc220c157e30d13d0fc33b4abdd5a1f8b4e87af42d3a621f0ade82032c43f1fcb061587f4c2c660c1b0fb59d07e825a1ec2aa0fc55d4c83f0b2d0bdf5107ed55e54ef0eff85ffc2d2e5fef20968586c2c660a33367757fbecdde72ef05819cfbcc5de169d0bb1826f43b060c13316b95f5ae7df0abf0b4e833b4abde730705ae831ac2a6609333677557be14620c5b052d8796c3e360c9b04cd8236c148e15db04fd85c1c2d1a0a9d0b0e82b34831a0ac8b377c5a742e2652ef397785c0cd9da77d6b977d0bbc138552efa67798bbe3d8642ef85b587f4c2fa66cef928495f5a99df1783342b85cbaa9df169d0b6991dbc133a1ebd040085a743d86176b0fb5830cc2c66) (ReplayFast.packedGroup 6 0xf5e184c4823cc19e61fd30619876cc2ae615b30ae8a27843e11d9e184368767b33c308010b4e87da4b8e61f8ec4f0c34a414a1f1e18bb199e8c11460a530552825c46b61c1e18b7b928f4cf4616a304fb8556411467ae2d770c7a741a3238b1061c82f643bba15590a9ea30834dc31e9d068c8e2c417b21ddd0aac87c8d1841eae1b286833db55c315ad065b72b8618021e9d5270a33841481d2e18b4e87f2c18561fd30b1982eac3ed60b5d0f5e87b0b39c3409d0bdd7b3861a0a1e615c10733862f7a0838c670c75643ca29c21041c85ef41009e4e1860a9b48b49c30b190488859e309c3472906267e3861802e2210f4e763863f7a1f24cc70c300416a20c31062d8296c3e360c9b0b8d85aec19761df97fb0875641481ff61858c824443f71df61b34a8316b3ec31f630472833942e69cf618f84b1d841111f7618f84822241962db6163b09a00c14ddc7618400826242d621eb11fc676d86131216c90f0a82bb416221d490514875c42bb61eef064d856543af61734c1b0c200413121f711e7a7758669ea1d80ceb0c2cb4177ded618b0f82ab42b3dcd6185968775b1ac309210ec07d587a2c2508d047982bcc3fa616330fe582dac3f56eac0dcb0c2754825a0c1b0b0d87f4c2c661db305198db842ba1d161c5908574322c3c16170b0e1b042e065fdee0b0c94252cc181618fe5830acc43e1fd30b1982eac18361f6b261b6398610020889060683304737d9661840083034101a1db53e16619863cea23c0fd30c79d416b9ba61860082a6c12760c87052082c64b06d8a618f4e8236c15b61f1b0b4d858ec190e2b212c1b820e42e32479cee30c200413121fff064082a042d0217610fb08238419c209490f6385f1c164e0ca70fd38299c12ce17670b0082c0593420a050b02878141a0a1ed5046a8289c104e0ac705b4a568411ceeda105ea830d43cca15c73cd587a743ec60d2d37bd857a4a6ae09a722b387c442d360a3106438316c14b61f1b064d85aec197616790f4185a0c16261ddd05ac8790c16a20804f6d0e18843ec66857050982454b97a6bd704d36568612caa4c1295e830c42aa25f1cfcd0c7d8c162676e3048a85e5514420ac8e4d0c27657a42daa10b6987d5413aa412d04738306c12ca1fd30ed982a2c13a20ac705429da1dcd420a310618825449c0e09a6f350c316d49821f1b041387c1d018216b8ed50e1284145a79ab4950ae805a1420ac74310826b5298192a18b4e85a94126a1e6504b299eac2b8e08e768509bded55820ac704b185fac2c661f6b2bfd8270ceb0e083d7d90612862e0a088505138209dcc4257a74a1087f4d43820b6b0f818270ba143169d11e8879843b660bb30bd9821cce35a8b210fe9830cc2c6615330f168772c17560c1b04e5830ac19d61ec3261baec83f6435a877e606ec87d642099d0fee8bb83d643169d05ae826f469c18b218ed985ecc10e671ad0fe9858cc2a660bab0615833ace07dbd2184d4875a416d21e350a9a8a2842b8e0ac7046d82b6c13a21f1b0b4d876cc10e671ad0b1d8321c3fa6153305d58306c19d6412d1ef087b0dbc420a26f090c23c43e11a1218b4e999742d3a176304ce8fb53bc43169d0f4e828b4409a0b5d05ee87f743bba27315f6085a9bcc4317e57be08220cfc798621abfd8b003f4431fa306526e8862b820a40ed10f6f0410719a21863596bb5544315336510c24cc4a118a21860082c4565820bd1058c9f2f3c4431d5905acb2f0384431d710f8460886f23a0c16fe10c2d0c12761e8735a6670863d3a093b06439669c17b18c218edd87eec2b0a16c4ea10e930417a194219f1096d44af4da4218fd4824238843159564e0ba703f043535716006e0863d2ea8214410ba08615aabfc0d410c342419aa1708c410c55cc16e617730fe9858cc3c660bab0fb5828add581ffc1d7e087d8b7f8309d520968306c439e7356d7e0c7bb42dda2e5105647df06110615b8dbe0c5d8c2fc61fe30f33858dcfa1a4cad16a47ef063f522e710f8476f0618021e9d0fac85d659783d4c10eee62f063d3a1f19044ca3b043bb993c1840085a742ec608b5065a827bc14be0b5f0ecf877d4c43e1fcb0615828ac3fa616330f198306c3ed61feb319e617062ec609632fab8308c15465750f4e0c5bc42b2a22dae4e0c5bc42ab240fd05646c7063d3a093d0f9e830e3c38336e13356687062ec60c1337a89ef0bfd831fff0b9f6fb0616b228c0ef60c33cd3d830c330ad97bb0616261e230f6273b0619ea663cc760c30043d36153b0520823641071e6c18fb185d4c16a61e4cc360c5d8c146647df0b1987e0cdefdeac1b81f8270b55830c230511bf303158308917960c77b41451b2c18b2d82aec16f60bd10fdc827e42e6982c18efe9f153f983676f58606f3061a320c150b62673063e22a4c105186b3062b5a087ee660c2c4cfcae0a46fa60c30541a320ac4ea60c3264148194c18b7aa3d03c9832b21041c6930618b679d70f8d87c1c5641b8c1865e87773b183176304d18328c12c61f6f162d87cbbe1831ead056b6c3073e821762e860c7a8c154668fef060c7c6c3e0da0c18fd687cdb818309ad0f9b603062bd25836ffa0c79843f520d08efa0c269414499f41b47f8238d1281af4186298304b9e8315ad0f4b63d062d3a1f635a208239419ca0ae50b7282c9c2fee0bef044f8327c3d3e159f0b9a85b4c2af61d7b05bd87c6c1936169b043d87c1c1976093b78a0bb504133aee40f6a0c5d8cd1fe08e344a0a5504bfbebc4121ff655062d3a0b032c2f85f743e060c1f04b18793c946e0a79660087c44102d8941b1b785a73e2831e9d043285694174adc4105db879bc195e1ddd254687d643de21724f720c7a742ec616bd0eeeb71047ada676f355187f4c11e6c241058187c4c11060c1f04b18793c3fd60a790f1987c441456081728468db8485ee7e36e120c5a742b7a6df55e20cdb84a9dddc41843285694174a0bb70f37832bc856a4a8cda20c20041312169d6d0087d8411c20ce1057085f1c194e1e6704b385d9c2c020b01047385b4d4d02))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9d1590b9304b06e09250facae30416c5c7b18fb19d61caff60c31226b8316c3e3608db0b7d82fec3c1a57e70589834543f265328d1d8c7bb43f92418cc1d8c2754825a0c1b0b0d8246c3fa616330a99855cc146620310f79bc1432b631d351600b7d841061c5b18f83877730b631ead051f7e6c617561fab0fe9858cc2ae60af324a8726c6100209890b4e85bd5d16208d30b69855543eaa09d520968306c1436161b0f0d8246c3fa60c330b19878cc2a661573054587f2c3b160bcb051987eac19161ef3044487c243d6208c1055882d04198283610ea4830343fea0d290eb8825343e8608f53975876e59ac20bbd05428e205dac209ad0673877fc2bbe1f7f042785ffc3d9ef7610b977a2c6150acb3105e98274c3ba6e0b10acfa42c7df22ebd0f058c30043ec68f315b9885b843dc20cc90eb387d9c1062df61058963cc62bbeef9176e86dcc7e662c7310fbfb9cc7df228630d398c25442c99c731dd98822dddf22cd60dd98e5545df22a9d14eb0ae5443ec5cb31c998826b5e6631dff5998fbe45a6630b2d0edf64cc7fa6209ad067382cb5df220ba6fe98fbf442eaa2d49047982bcc3de61fd30b19854cc16d61deb0fd58246dffa2993104d68567c2bbe08b74898664c62d3a176304b19a154b9560c130651b44c671ea0b5cc898c30043d3a09ad731887ba4111e08dd0f6e8213d9b22c791342a87bdcf92e166522b385a6df841e631fd1887dfd8f228631859687afbf4630c010676b00c59462095174188290394630c010bb187d8dd0620a4106189d61caff60c5b052d82a743e360c9b0b0e8287411b60b3b0f838576c168e0ac9058985c442e260d152af78304c16066853183dacd43d063171b054d87c6c2d360c5b04ed87bec120e0adb0f23b2643806317ff63c8a7583ffa309ad055fb1e453fa30b2d0a9f7bf47efa209ad045bbe3459ac1f7d1860087d8df7a2156d0eb68223c12beabd1054e7ef4727a209ad0acfbe345d7a30b2d0b0f6af46120e17070f8d8266c2e361e5b218064f47fba209ad059682afdf1a2153efee8ee744135a15df7c68bb746165a0c5ed6e8c7c441305cdd184188316c14b61f1b064d8236c17f60a4704fd83135ff82088cdce8f2744135a084f7c68aa746165a0d0ee4e8c30043d3a96d10bae82b74135a17ff65c8ae144165a0c5b0b2d82efc3e36169b0ad185c6c2dde72eb052085d65f84196d1d368879e589a1a6d18fb1ae144eb0e57fb062d8296c3e360c9b046d8576c19da0b2d04d6a1344153a5c950bdf85874143a0ac9058985b242e22418d4d10957bc19621e830444910743d9d94d18618828c42ca22ab8e268c26b509a357fb58687e3478f221deb040d9ad443fa615330be9823cc3ee6f050d868c3004eb0eb851062d8296c3e360c9b0b8d8236c16761f070aed82d1c1482095159a885a743ec60ced054e85874143a0ac9058985c442e2655ef3c0b82c0c133a38f50eda9546366a31e9d0fb185cbc19da0a9d0b0e8287415920b130b8890634abde0acd0f4182a0c3c721ddd056cb65432aa31f6305e98274c3ba6084f0bffae546aff60b12eca8c5c443dda0831062d8296c3cb61f1b064d8266c2d7609fb0b8385fe4b29a178d054e6f9461536093b0643960dc5642f8e1041c639462ae61fcb47306d9463dda16ed056482c4c2f2a2ef117588848bf4a31e9d0fb182f0c2f8617ff059785b3d97224567063785a6c2cca1fbb5e6068946148e53570f8d9aa5bf8a3094d04ba82033b8a31f6305a883074153a1eed0b7682b241626179530308550c5de25dfae228c20042b7217410f5c6e14614620c314c28c25449c0de851d960aa1462d36093b4428c321d5dc1f051c1b087c2360a30aa32a6b741462e360a9b0f8d85a6c18b609db0f7d8241c15b61e4774c87be478f221deb040d9ad443fa615330be9823cc3ee683611b5671e4612c60aa30f519492c5eaa2d491c7a879e4e029cb918bb1a06454022096334858308c182658270b0d8246c3fa616330a99855cc14661ef367b0736462f8e1d97040782add0322096306118288cd2ce2f551eb6965447b5a394963b07a64658020ced64c8c2a742c3a0ac90b88820c4831a1f8d05669653383230a854748606463bd6081b2e7e87f4c2a6615a90be987dccad2d8e918fffa5a4416d2173eeb48c78e43bf196918bcf87ffc2e7e08bf0ad68569c13ae09a7060f82cfc197e6e570f5687b5dc52208774a489bdebc5230c770596829942a7e0b6f0478a17043bd6081b0fe9854cc2fa608f30fb9894246d599491840085d8d9222c311392d985acf7ce9f1104b19609c2c8a0c450fe987ccc2ae608cb30cb8304cc40e59511ca48550416c22d49389367c461002169d0bb1877ac17d617eb040d87f4c186616330a9985f4c11e60c1b0af98202c13560acb0fb587dcc5a920c13056195a5c107a154136cb858638623080106118258c3bd61feb040d87f4c3c6615330be9823cc15661f7316a495a5c2a820b61041083084161216b10fc29d84c14ca0b6ee488c79e4913a34c934d38308c3bca09630ef582fac2fd61fd30619858cc11e64a66f708c239419ca16e50ae7a63843c9db61185a891673ac231fad0eff6584617560c1b261b698463ec617f7044785e3d9981ba118ea187933b42309c34d08ea8442ec5ea11d108bc8435423a21124f2728462ff217d506027c8462ec61db338d687f4c11064d22d108c5a743d8609c30ec199bb37823161b048d858cc2a660a330f79a104318231dd142088574368231fab0635858cc2a660af30499a1046100209890ff085f84ea3998118400826243f560c6b0b19854cc15e609334808c75244e421d80d008c2eac3f560c6b0fe9858cc2a6615730579824cd9ec1cfe18ee8857443fc217e13e8e75f863ffea7e14df08557b4fc31fff2bab9aeb43dfe17770436824fb37c309df0bdb82bf5b3c1cbe18fb18574c3da60b12d9f0c200411121f0963b085884877a08f2c1f0dde941211fde184799568c3fa66aa2cef0c21941a5a6910d6f0c219415fa93c0c6f0c5bd49571) (ReplayFast.packedGroup 6 0x45d6e014f1f242cda17d704478787c12bedc89046982f4c3efe82894be489425cf9197c9d3e4b9f262b5a1e76d3e4c2025ce61c7c9e5e4855943e3e169f0542bf5245802df095f8472f27f49208d3041a824d43a6a0bd304e98774d1992a5c90eab8247c2b3e82891284ab7262b5a0bb6e6e4c291c2a8e60350f8d8766c18b61edb4a6869727fa9288c91180ab325799282891284b73251a921e9d0fb19da1d70a20c5b052d8596c3e360c9b0b4d85c6c17f61d8704fd8561c3d0e96c90b018780c12060cdd6ca465b263d3a0b43160085d7415ba0bfd7e10830e418020b43064e82275c5920a4104a8875642d42ba10f164c300416860d11058c82f05ed11bcc98effa5543b9931f6305bb875dc1625acc98f1b82cdc58018cc98fb1b7925d6921d970eab8235c3c6e0b3705898291c3e360c5b5c28663263e36099b0b8d8796d669188c9860087a743ec616b50f5a826d417de08df0f6f87d7416260a470b238551c3e360c9b0ecd87bec130e17fb0f6daed243dda1f1d0564875441899bb4985a1822355ba21f0cf5a4e4d242b3e15ad512462d2611324efd061c6cd2789120c00e9a4c21c42f8193498fb1b352411be1edf0589bf526148e15470f8d8766c18b61edb22e073527ea928d498ac7a9843ea931e9d0fb1b05242c061e0304818340c19ba1dff48a4b652770a20c5b0f8d85c6c3ef60bfb044e85ab54e62e870c8a4c75dd62e2b611049770526aff62c010ad6b1cc416edde498f878247c3cbe57fb1180739262a660b832e767d9262d36093b0f4382d0c150a6ead0fec8259417f9fa49ef84aa62374930a854a247692618da159ecd24c20352cc2fa60d524c78543f71ca49840085a74129a816157d8a45850cc2080cd124e42c4176dc2498ad6821db04934ad7060087a7568921ee9046e87b74156e0c6d0f32aba2368938e890ad6b962328930c010f4e87d8d70a275872bfd8316c14b61e5b0f8d8326c1336171b0bcd8236c1676097b0fbd82fec3e0e08c705cd8576c19761e7b04fd82d1c2ef69e0969c482a7595120a1d0b0e8777416260ac9068a85c454b120c890b44876c4a60e173505209d8f418a9d3898f4e87d8c2e3a16ed0f76af82416260ac9049c8215442462ef130ce82a2419121ddd0688a66242e69e5898fdbaf3c34b131eed51d8828a30b1315c706368239b73131f37063687a5b331334b1274682c53531309ad78c4a26262b5a1d76f8c4c30043d3ace890f7485e5c2fee088f046e87b74156e0a850f328783d5d1365c17e1073a276d128e898ad682ddbed1309830b466da2693fe0c01754485d5c176e0a850f328307d3ec2157b6a4485debd513c2895544c56b4132dca898fb182a74143a161d058982b242e22a3b14fd870a277912fc88c144ea2257111fc89859fbe2237913f8896e44c30043ec6156d0eb682a74150a09070b83b52263e36099b0b8d8796d89130c31335e828c3f1130a8574446e2262d3a09331eb69f3b3d11315ad7f846a2262d3a17d3049987f4c2a660b6b0ef5831ac12c65cab0bee8b9d3fe13bcf1063b6fc262b5a1db6ef84c20258e12156505ab82fdc2bde1e1f0f8f85a7c150abcf1040f69c26c09a1ddce384f4c24172e1df7058785c3c3d1e1d8f05c792cf4135af3098fc785b4d33c1d3098b4e85d8de212165d0f2e8799c2c6e159d0fce8338c3dc60c3f7a84a3426135a15fefa84c5b4d6f827d0d05b585dac3ed61fd30619858cc2fa61eeb0b7582dcc2fd6250925068258be213c6090f6385f1c164e0ca70fd38259c2ecef8f104d36f8263ec6171d5b286782618021d5104a8a614415920a410f76a8ec414521dc11e0282a738c13581d7d0461826135a0bfefd04c26b584121fef0fef828fc3c7e0a0f0b6b82e7c150abcf10eef648262e220a150b3889b6b8413f4090b3687f5c3e1e091f0f2f829fc2afe0a855e78874fbe813a0097c04b1025b012080f0ef7bbfc388131d970eabbbfc3f013084f0acfbbfc3b01316d36ff8b71c5df22863105968775c177e0c5f06878587dcae1a0098f1b85d7c3bfe16d35998b7fc64a12489d6cb87bfc76de20ba10530b37c50fe21f35066b8597c15be0a855e7885e7b0fe308010ec085f4c146609330fe9858cc2a661deb0b0d831ac825addf10aef822dc2ffe1f7f0542af3c4157dddf18b4e922747adad13104b1737c610021f6304c0858c411ae17d7059b87cddd0420a850f6bbdbc42bae75872bfdae144183a0c5b054e87c6c2dda1eed046d82fec118e0b130564b71443aa2085512ae8848c121a082d42707dbc6139adcf0db78c2005b8e2f2f104c0858c411ae17d7059b87cddd0427d51042b82cb419da1f054fb87cbc739e21f35066b8597c15be09df0b69ac5c4b7dabcf18596b73c619da9f70ce78fa3c5b1e2e4f177c8a18c4165a1dd705df8317dcae1e4f18aef822dc2ffe1f7f7c78c2cb419da88f0ec78c5b4d0762641ef478c20041402164164d8623c6150a9f70f878c7a7570a24567062d85a6c3e360c870b5d8777419b20943040267dc618021e9d0fb1ba0c4eb0e76872bfdae144153a0c5b052d85874143a1f1b064d82c4c2f36095b046d87c1c2bb60c3b04fd82d1c15920d150b8890634abde9fb10538859c43d061ddd052087a6419ea38b1046c8254414ca6e66f2b8c5b4ddf22b1715cb887c14f92db971e828bc5c3b2e317d31eb687f4c5eaa1deb68b88258be2e30ced70b86c5c63cf25ad4e8b8c5a74133a38f4f0b8c30042d3a1e9d0fb19d61caff6b851054e8316c14b6161d050e87c6c19360b130bcd8236c3e0e15db04fd82d1c2e260ac9068a85c44f02e0a294fd88267419620a71056687774cc9a0a4112ae825c43ab2cec0ee38c5e7c157e1ed70b69bbe453fa18c718b8d8566cbe1a1f1b0ecd8316c2af61f870543828c51f6208290b9a661c62b2ac7b0f438c300414820af534ce85c741099b0718aacb41c62b2a1f24c838c2595c981e071859d85aedad21c0718eee87d65f441ffb18fac877737f6308990491827133f632171054185a335f63094d40b0bf1431f63)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc5065e8764cfb2ee158f8acc2c54fb2e0c290b466456617da9fb0f0acc2d0c13060ccd046685a33fcb30c5b0f2d87c6c13360a470bbdb396797c21734c72cc57b53f61f6598fff828142c0a1e050b6a87b5411aa162f0467a7265d4b1da598f34831a41591ea598f4ea11643faa0a350f34831a4159208db066d82b6d14c21f1b064d85a6c2c7608bb0f5d82a6c190ecae1424c824f4a20e0c7d0bde8e2c42f720bf8c22cffb043e22d799041a858d571320b4305a882f45a8420c5b052d8596cf3ae1f1b064d85a6c2d761f07065d824ec3d0ea6a96570ac70417fa17b91c5875e67f532a99905a8830043d3a1fff05e8b508418b60a5b0b2d8796cf3ae1eff0f8d8326c2d36099b059d85aec3e0e0b9b065d824ec2ef6a6a90b9a83054177222b10bd78e2c42ab21d590eee823bc14821d3d34d585f055c32ee190438825db53331f630eea85e543f2ae4990b4d824edcd320bd1062d8296c3e360c9b046d8291c2bb60b47056482c4c3d060bed042985b341451e6998600879442bf24e3d05207ea663ec6171b054d87c6c2d360c5b045d855ec15b61e4705e88554415921e150b9a87e5413f20b130f41829e339331fff04b2879942cca0a650f7f825dc2f5ebb190477792662cb60adb0f23be683093308397c70830e371330a9b2f8e85a6c1692463cd44cc2da5143209d70e9f8269c3f3e0cbf0f6b8783c183e08bf059f8207c2b4eab190b52824d412ca0abf0b69a6c642daa1e650b328299418ee09af05b7aec67dc3269ab570c66c67d2321e65063b6ac6613b20a8504d6b0c63e6330a9b049d8321dc982dbc12c1b68c662b2a6e2ce18cc2afc2da6a51905b7bd4643b0a0ba52bfd8b0059c32c190fa8cc26bd523286214c8c8219495ada5198ad295fec580291190ec2aa46532334ad7748cc2025dfe1a9198b02878143f9e0b4f5f0c9cb5d50a1911984d79a6ad832216d5570cbb86495adbe198b2d918f46ea20a30f70cc94259721ae19eb1485d8b9c331f630b02878143f9e0b4f0aca8556489ae09150f0a903f41626463d056485a6c3c3a093b3a836286618021e9d747485a95f3d20841062085cc43e6208b10ba487d242a6e17370542b0064116e086505d285694132e165704abbc1a43ab60b5b0fad87c6c1936099b043d87c1c2f76153b480c942743bb990198f4e82264e11a0c38e00cc2f4c18da099704d28769412ae16574af485a6c16f61e4761f4a1fa42bfa08995fd8a7384187187e98f4e877743e0e08870f8d8326c17760c7b49f4822942e6a16153a5664fa63ec61dd505cabbb0387d31f630fac87e8c3dfa0ca5043d87c6c2c761f870bec82d8c3c460cc528c6657a63d3a1fbb053d8321d7f62c070fcf4ffba43e4e17f705f7a47a42b3e086556e4627a63bba1f596c70820e3a3d38b490f4e647a617a60a854fb0855ed3192177aff74fbba4135a1dff0432a2623ddd3f6e904d685ffc10ca8e88fb74eeba417a60c014374bdda42dc21ee14ad861ba63efe086573e46eba755d20c6704478257db911aae98ad6b4ba4156e1fb70ee3be3c3a5d30865054293f5d5b52bcf104d68213bf9d30ca50b928558c3ac61dd50beca73842d898ce98bb087b1c2f8e0b27065387e9c12ce17676c74be3a610cab8e984d68239bb1d315c77bb4ae923d1d309896bb485d8412921ec70be382c9c194e1fa704b385d9d3ed20a050b0287815da519f69e7b482a15eed28248e7b4c20258e12f7698e9abf5245801d7698600b41a5955208410620858c42e621f31045885d243e920b570feb854dc2e6ef9690469824d43a6a0bd304e98774c580208b7052387c6c18b61d5b62b4a0a252ad225090f448265b2ad3a56978348265b4ad308097058715a63c0a51dd0fcb7e5a6135a08b70b69a71a4150afa490b028781418ae1f970f88828c418b60a5b0b2d87c6c1936169b059d821ec3e0e0a47065d85eec168e175b78348265c4a1217d30519824cc3fa616330a99877ac2c360c6b04b18228c3f86c26905ea830d4d06e16ed1f68709a62d3af4c158388595db1826756ce34c2a1560d216050f0285b5418ae1f9705a887c4410620a5b0b2d8326c2d3617bb0badbc1a4132ecb910b2b85995e981f0698f3287a2360d3df095544741a6180217810fc085b843dc209e10af082324199209c70b938219c3ace1f674ad882a1410620c5b052d8596c3cb61f1b064d85a6c13360bfb0f838291c197609fb049d85c1d3d520c270f02bd6a42c4eeda904d68339c2da65b1d62d47b6a79b52ada984d68339b9b5316d34144a96a3eb5385a9067385b4d0512f1a952d4c94258b5315ad0ee3616a63d3a2b2148388259418720b590eee82af563820c8cf8d4c7d8c3cc616d32bf382c4c2dda0a9d060e856b4174eef910ee367aa63d3a1f634b5482c4dd5521ddd050e8590c2c9996a98b7687a0c1519a6a98f4ebaaa43bba0b590efcb284417aacce0f554c5a0c2e320c78e554c30043d3ac0290502858143c0a16d50f6aad2a42d6a1eb504da82fbc12be08df0f6f82f3c71a20b5166e86d2a618021e9d745485ba43dd217f70447823743dba0af77b249159bd1531e9d0fb1bd0a5fe52160304818fd4414620a5b064d827ec19da0a8cff94e8ca43d3a1f637194a8945da520b370b4f855fc2eba0add0b098784c165e16cf22b385a6c1536093b0f43826b418020b437d2882ff5b9921e65236bbf083c653ee110fb168ca6135abd290ab285a7dda51bd298fb1a34a5dc22ed29d1288b0059a5394495e78634a618021e9d0bb187d8c16860913059b855fc2eba0add0b098784c2ffe0b2f0b67a8944ed0e45670b4d82a6c3d0e0bfd6d14855643ab216ef052082c6418721e650b32b732418de250934d5b58a62fa609330fe9854cc3bd60c6b04b19ed5c58b5da298bb187f65f84215e9068c8799414ca0c6f6e6485bbcd35625090be9824cc3fa615330525877accd960c6b3deea30a6f6ae0c12fa14c7d8c2ada1d6d05b6879fc16fe0a2f0fa787c443d3a0b5104188316c14b61f1b064d82fec3e0e09fb0b2682a341286) (ReplayFast.packedGroup 6 0x15d105a09de93450b1d4d767070a1610cae50505847f216100209890ea6bd5846a628b214410935b43ba21589139087b259492ff410b108760414a29ec10419762163e828d60cc42c5654154a17351f28821eb110b09890ea482f844e4216d10aa682943410b080104c485b4d62e2e50565c8822243e1208c105a082ac5da0a1fd3047985c2c17561d490b1c834a42da20bb30bd987ecc10e60c330b19878cc2a66168b05a585bac2fd616cb06758258ce9f65cab040a9ff6c53eded0584c4876cd620a16d10aa6834a414a2dec10ea4794162ae61f73327d87f4c2a66081b04b19a3ecbd35e9058400826243d920ab13bd285b43620b080104c4876cc2ae61dd10ae8822243e121ec905a0858841a5229e0d702c2dac19d61fd30a99821cd9fc1d6058aa682e444c6215d0d302c550c17f1c6058ef58206c3fa615330f2587dcda40adf40d502c799412ca1776c502c20042a826c1cd902e0b043d39d2058fc282c23240b160564887881612ca1e650b32824fc10ee1eaf40c8a1705d80b0b2d05ef6b01614663a11570c63016d0060c15068c82c45d0a194058441abd03c80b16f52c0ea6013880b0a470f23be0163e36169b0b1da2143300b169d0bb187ffd09f217fd0ffe8200c140617e30ff18799c2ace1637049b8263c113e1f5f0b3f827fc2b3a1f9d067187b8c11fe0b695dfc828142c0a1e05769487cfb77f399f923f6878bd4bf216a5056a87554fa1a176b06198202c2d16e5f90abb821942f4a09a50ed2857fc19de1faf05e985655abf278fb0667757e63d72c4510f0c797e7f04294f8d2fcfe7e42bfef50928df7e7e617a60c6d6984855db33f31e7964fc85b4d1a11c9f9be8682dac2ed61fd3061985f4c1816158b0b45a7be44a1215770542b53e33df3ccf90667832154df20c6d0abb886342caa17a504d2b6be34df315ff757c8799529f2caf9160076be611f29af9b38687963d5f31577043296c1b95f30a470f238251c3e36169b04cd858ec11760c870f9d824e5c9c21faf05d2856b4b63a1576e67cc2a15c9f2218d0abbb53e70c4294f9ca2487cfbc9f316550eaab114497d984f98fffaa26419fe16ff05338599c186e0a3705478347c163e1d5f0fdf821fdecb20a85060087ffdb0721eff0b69a88e5baf21fd50ab4b696412ee08db066d82b6c2db608650f8d8326c2d36099b41448316c3d760a9b0f9d8942562e2173f0b1782d443fa20d110f88829043c724e02eebcc7d8c3ffeb7b90eeab79e412ee086541448942562e2173f0b17b372570a20c5b0f8d82ceda2f217af0b0a8305416261e390aa1ad843a2f38191770c8258c5a92d17106118bd54d2ce3948ef3cc7ffd30f2173f5c288316c14b6165b0f8d8326c2d36171b046d87f6c2b76087b040385e1c3cf609fb05038561c2eb6093b04c283005cb72947905648785418520d150fe487a243de209f1052087d3410eaf1590f66ac70463a194798ea885bc43d520d1d048e9ee73f0f35a1f21ff9617d618198798fff85854142a173f0fb1b372570a20b13062d8296c3e360c9b046d82e6c15921d51068e986743e320d110fd8821d42f81b7b9f95c820d54f72b9b8f3dcc5a6c1375a7b98fff85cfd70a20c5b052d8596c3e360c9b0b4d85c6c2b76087b0f8382e6c1276e5b90f4ea42e4130a89e90f4ebb6e4167ada20f6dcc30043d3a0c3905ec874f42eb20a412703b4d23cb731fff047787ffc115a15a304df6e6e63d3a1fff04bb821950512250958b885cfc2c5e0b5122b3ae1442d360c5b054d824ec3b761fbb064387c6dd1b2b6b97878855645c81b6b98fff823bc2b0aeab90bd79a6ad0322ee1904b18b525b182689af55cc7a754dc2d1e923ceb81c3e57317630fffac2e41012086541448942562e2173f0b17972f497ae44d75c28857b42e261595062d8296c11de1f1b064d8236c2bb60ac90b88a4824145217af06589a6ad0322f9b146146c2e63ffe9f3904bb642e63f360c870f4e8ae04951a08990f78825454e119f398fff85cfd9b92b851062d8296c2cb61e5b0f8d8326c2d36099b0b8d85e6c11b60b3b05fd8781c3e0e1d870aed830ec197609fb05a385d6c1276177b0b9ab74e4115ae838ee9cc7a743ec60b43049ca18e5e27217114c289381cc7ae0ac905788284c2d524a9d12b88750c3bba164d054185c342d9a0852f89cc7a754c72ae39056487544195216a9254eb78e51cb21ddcef1cc3004716225715d106b8e63d3a915905f687774145238b105d8876c43d31a639b1eb85ec5e5818639860087a743ec61f113cebbfd85d5520a792883829043d06087d04a8b9b041625a2398fff85a950512dc390f32825dbb8731fff1284a72642cca0a6516a485ebc11de08f30579a0644d3561fd30b1982dac3f569930ec1ce936412caefd8f41cc30043d3a0b512e5e92f5c3f2a0ac90b88a456417da0b1d0eee828a419121db112b882903dfb31fff44ec826a42ad2da5904bb8236c15b616db0f8d85a6c1336163b0643bcc657ca258371590b930411de162f45e0ad3643e2a09a50bd78233c13ca8dd9128485f4c74c2481d0fe987d0cde458dd98fffbe7642baa412d060d87f4c3e5a15737090826fbf3b308cb056587f4c2c6617d3047982dcd9ec189d9860082d0dfd82cdc94e60b2f8570a20c5b052d8596dfcb21f1b064d85a6c2e360a3b04bd82fec3e0e1d8704fd8561c12760847798caf9445642e4c12c1bb8b6412a208d90b50b9b043a860c550b5487933c5b30c010f4e87d8c14821ed9270382f041932097d05b1b856463a215930b466d3663d3aba610b8c823643bb9a4d98fff830d4146a1635646c85cfbb1b3169b4c6cc2a6dd1b3093b0643a126391b3bd595c288316c14b6165b0f8d8326c2d36171b046d828ec17f61f070ec385e1c3cf609fb049d8758c18021e9d0fb182d0d3982f3192c1ba41c50932097d0eee87b6563820899055e825442d42f1590509834543a8616630564824743c99bd59ce60ae1443d3a1f63062d8296c2cb61f1b064d85a6c3e0e1e7b04fd8561c127608471590960dc16c6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b214410b0a95cecb17ad04bb69d9714c29ac544e285a6c16f61e47672c66d979f0a36e141d2a1115eac18b658668bcd96145ae404d9b2c766c150eb204c9b2db8f51389e36584968b9c5f782f9b1748296bb37acb0cc349e2775963ffe85b1067f7b5961002092d7282a0a25f7822e7175d27559772cae164cab2c7ffc2abe8de10ecfa9e95f2cb0d2d73d26e597d2cab0c50ea69e6abd2cbc7a5040487ea522ca1ead060785c14e2a191658f56be993c2cbcfa5040487ea55cca1ec705cb8335d774a1ead0b6b6b9976cca8de153d2639963c8e169b7e526d99610021ead633282a05e74a16a6e332fe9942ed2f264fd32c2005ca0a82897de08b9c5774a0b2d75d282f7be4cb08010b4e85d8c3ed208e9067482ba41202179d052e971cc181e08350b1a824d458021d4d0f309ea142c8e1e477ef09a4451ca2eae1064d85a6c3fa60c7b60f08306dff4a09f70aacb819411c6f1e0f032c5d8c1826c065a5519468cb8c1ffa58bb1aea14138616a306099b184d679cfa5cbd2ac3142b8e1d4d043685a9b2f4bc7a573d2c56b42f6da7a5c110a4f038f4baae16dd2b0925774b1d4d4ec276e962dea086d3fab7ae963ee2a0850ec072e96ce0a0c8ec5d2f9014142df3a5d8628269c3a9a8a19056378e963a9acec567c2a0e96a11a36e16c52bb493bb4b179f7bb4a5123db4b086556d2e6d15f411cda5f20282b9b1b4b15ad05968245c3dce0865414489425df21c5a58f4e82a6c2eb6093b053d8321c951ae1a563a287bc42eb21fbd1c589bc043d11e1a58f4e82a6c12760c872546b1d143bba175917207ba9618421e58d752c7a74127698d91720bf0836d4b15950aacb42932d4bb0c5057e8239b4d4b6bad1218876cb0d4b153304998db856989daa5868288f43354b0c6b0a99b2885f361caa585eba2a963ffe17a7052f87efc18fe097f5e529cc63854b0d050fd4a2a13f94b0a9b43a26f2962deaeca50ad6859dbd94b08095a528345d714af4a5857ea8313694b0d050ea687985f14a1e2d6fa282ab42d7df8a5c452ae296135a177eec52c2eac18d61fd30a99824cd488988a58b6982bf59689b0a5ac0eafc93a14b1f630b9d826ec16f61e470f1cb5d142e69bf258400826248f5a9d250aaa87d5415aa412d49e2ae584f43a0c1b050d8586c12361dd10fe9830cc2c6615330b59855cc2b661fab0f799aeb5f28abd250ac487b2414a2162152106f4961002abc504c467497a78ab924f692eb815b422ea110ae8af0443ba1b5258fb1857443ba20a910ef0820142cf2154332de6e497d24a09ad59e282afbd24bf1256892826b5678a084ef892c26b5678a15dee892c7a743ec60a2d5ae2855f415fa6bad05d587eac18d61fd30b19854cc3b6615730fe5ac41415e609330ae887745eb0a16a504d282a443bc2841159128780c125e17051b286c8974f8ae22504d685cbbc44b17054c6c85a6c15b61ddb05bd857ec3ff60b070f2385d1d484a1f7f0f778a2845802159577e26909617a61f634412855b43ada0b6d06268223414ea15b505fa620963ec628a177e2877543f2a15950bca82c4c3e5e0a4f0564827b43c463ed0f7e2c26242e6aa3b105649fe342c5209710ea487b25fe81a7c58fb185b942b9e159f0f3785c15358ae7b9518c6af163a921611069482d054841b3c5857eb9713a78ba5c54ba264f162aaa1f55056a904b4f43a161b048d858cc2a660a330f798b9c518218dc5c1448b9c55a89b5c5c410a9615eb0afc84f2e2c34b55a89a5c5b5d6831ac6b82b4c4fce2c5c6c2b361f1b0ecd858ec150e9ec4e4e2c7eb43efd89c58434859a41591b1c58bb1827942baa16950f8a8304ce5f6088306118b3742a899ec58f4eafb04b34e0c38e762c23cc15e61ef30fe9858cc2a660b6b0fd58246caeaeda10fd62f2f843c8edac58b4da6b162e0abe50f562c7ffdc58a15ad0aaf62b163ffe08ff057f830dc8f5a162ef162c7ffd058a15ad061b60b163ffe8cc52356bb3142b5a08fef662c7ffcaa3a15ad057f633163ffe15ad0b176d31617561fab0fe9858cc3b660af32846ba313f18b1dd15a0885743b18ba899044b6631751320816f462c5745c38209914c08623170a8a36e17ca26c316131215490f3382d9db8c1a0c58696a6013818b15ad3fab603163ffe083f0b96826fbbe8b1677069685dfbde8b09ad049f6bd17ee8a0d2d0f1685efbee8b093f049682f7bae8ba605351e65d17e88a85451738a65138e8bda21061c61d1612760c872edeac815b4419b458e9aa1883d68b1e9755a2c7ea58509cb45d2c2821943f529de16ea2a9114a9221ec304e187f4da5c20bab22fb7751610ca2e716b427b51610caf878d6a2c219562e282895882b5a143fa6fa850f6182eac2ad6a120c2a2fa6142d39f945f322bd115130a9945840085a75ac0a15d104c8876453022f6450fe982dac3d864c3705c18286c12360b5d0619854cdc2c215b30f79b0913ec8b08010be9826cc11e6c244f322c200415a609d52096a1b05ac0a0c1b050d8246c3fa60c330a99876cc2b661ef30ae8826443b22c245c44287603048b1ff3052592173788b09d520968306c2c361fd30b19828cd4889f4458ed9821cc3fa615330675bea13488b1db30fe5bbe13088b08010b4e823cc19e60af30f7987f4c186616330a9987f2c16d60bcb0fd58246c101a8d85287687b0c137a0921047a7be16181aed85040673e162fa60a33049997f7c3fa616330a9982dac2c360c6b4d087ee162d3a17630ffe8200c2c6e1f170b6182dac3ed60ceb312e87f4c2c6615330430823cc1856087330df830333b0b16d330bb7b61610021dd16c42857431b0b9a490b4e7d6163b4ab3e17af0b3d832b0b412d16c6ac4134b0b17d3049987f4c2a661fcb05b5831add581e985849991f7dc2c2ce48c4c2d423411e60af30f7987f4c2c66153305b587eac12366c36df42c7d8c2b2a50d74c429db8c100a1e150ea987aa41591d6858fb5833ac2c66153305b9821cd1509fa85cb0887b0b750b09890fb59a2e42c661d4905b9b0883150b1f090444820043ba2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff05bdbcad4145a8ab50f3087ea5056a9cb50477876942f5e0c155b5262ad63ffee764f95ac7ffc2e6a15950477828b43ffee765415ac79843f5209a54e5a772d7788ad1e4ce5ae5615620a6d6d68f2732d63ffe0cd14d6285a6c15b60b7b0f23b2f84135a08ff057f8299c186e17ad405a825db516b17630fb187ffc3dca0c150b0a8233c16261e054a02b57e3016b1fff4d9a828b5c80a6bad05d587eac18d61fd30b19854cc2ae60af304998b5244a12463d050a85ebdb66b1da567b066cd63ffe17350aca85e5411de0ac904d285b24145ae40535d682eac3f560c6b0fe9858cc2a6615730579824cc45422d491284b0883aa6b1fff0647b94d6135a1f8ed29ac20042d3a1fff0f3185b4c15fad0350bb487da411d20ae905e387f1c2b2e0b970afb877dc3fee0b0f0b878323c2d1e1e8f0ec782e3c1202179d052eb90d413521fd5051a878d42a6a0b690eb48a284f50a09e7065b8236c19b60adb0682875343cc20865069687c6c1936169b7ef0bab853bc2163b063d8321d1ca2c1e10fe9b7e541836ffa504fb790d62b5a0cb70432834b5506a0a050682a6785368a09e6d41aec0d419a24b3d4da2a6783606bd56504f3740d7954a581d0b4e85d8c3ffec7d50f33858dc2b3a1f9d067187b8c11fe15ad0abb821941a5ac2d57a84834143e2dc7d5f36aadb559daaa3d50fffab3043ffec7550533acf55e6ca1716d9eac34143a9a531d0516bf75347ab1fff04bb879dd8ea9fdd58fffb9d55c74a16a50ad282e955daa0cff0b7f8599c146e0a8f058f8757c10fe0977047785ebc2c5e08cf0b9f85564182a1705068c831c45702936505ec8ae042a76169b04cd82b6c3bb61f5b456095a335dabe7c963aa73b563ffe1e1f63aa8347b6dab1fff0bebb1d54186de6d58404821941a5ac2d5796a834143a9a1fa90f30afc551042735744527cb563ffe0ae7056385c5c3fce82d546d270b5619a2f4a4c16ac7ffc140a16050f02834142daaf4a545d285c5c162e23310ef38205c152e16e70b6387f9c112e15e74baa8785c2fce1665060a834643ec60ced7baab1014580278fb211f856543f2a08910b3882c4c145217230eed85a6d1841f75594508236df00a0adacbaaeb015dc31e7558ea6afc553b09c755e062a3554166a1e350a9a82da43ad215c70f4b82ddc3b8e1db70ebb82adc132e1fb705db87b9c1a0a1d4d76aa828b53b09ed5585d2968ddecaa09b6c6aaeb725caaa0d050516a3954995de5558ad68571c3d2e0b770ee3876dc3aee0ab704cb87edc145a8e550f73875346a62e3a55dd2984dc2d6e16a505d2968dc110a09b7060ab5655880a2c00c72ac33455131f6558fb1bf1542ada1d6d0fd385f5c2e1e165f0b3f875fc3efe1ead0fef82bf5c4aa1e770eb482a74160e92558b4db1693c4ab08650696a761551320b16fe2ac7ab567cabf155acab565413521fd5051a8a28416d21d693d428236c19b60adb0f8d8326c2d36163b063d82a6c190edf95056b858fc187e161706078767c10ee08655fca855f58e89bf958516a3713bf2b08010b4e82bf5a72a15810fb4823a419d20ae90acb85a3c3b1e09010bce8297413ce0cb70432834b43cc2eae10aaca778580caf1e0e9cad6075472ac0950bdb68e57fb2afb850696855dbfb2b0a2d7aca87a5c3dce57ad4db2984dd5dc216b6facac21956529b5958fc7ba453ab2b08016a4aa7255632a15810acb8763c181e09e7057eaab8410120865069687ea5e4c9b195fd4a82b5c2c7e16170ecf828b5fd2981958b1082423fd2bc6952bab82eac3f560c6b0fe9858cc2a660af3049994235849208651738ac4138d2be1650432b0923f52b169d0bb182bf43b86ea95d04aaf254101208650696aca57c52abba52a77bb513c52b080104c4878c41262a28505736f2579e820a2d233f672562d3a1e5d04ae830fc15fafb850696946fba92b169d0668b62542cba1e5d04ae830fde94a51beec4af42543b1e0c0f057eaab84101208650696bcc23a12b80952c0eb7c55412be7a5604ac34b55bc180958b1f8767dbe29bf15cb5285a9bbe2bf9157b8a67c5615b6173b04dd82dec8d1ad690fb8af74542f9edb150ea7aa05410ee08655d8a855f57a29bb15d60aaa853b62bc3150abe95d5c175617ab0fd587f4c1866163305458762c2c36a414e18ac56b410ee08655e8ac28b5e211dd158f4e855642b2a44d7050a918f42d36093b053da63655d4a0bd90fde85d1560e1f915857eaa2642b5a0b2d2d6b7a4563e6e09df047382ffc2bfe093f4df2b20542d2e57d77f0aa57955131fe158abe9aeb4175617ab0fd587f4c1866163305458762c2c36ac15550a87b3d482a172f0acaa63642e6a169b050a918f3542b0c15068cb90542e6a1d95061c95c8c2c761e3b056487c6c19360b11059d832ec1272aa48d60ac55ec16f61f1b0b4d85c6c3e0e093b63a2790562b2a4dfcd20ac7a74ed0e4e2d061c820e43e3608990facb16c3502b40bd1060720568f5a172f0acaaef94f1f61ecf7bf29423411e60af30f7987f4c2c66153305b587eac12366bad6d087df9745cad7e105d5831ac3fa615330ed9824cc6dc2f8c4ddf2c20243f52f3e4cdf2c26a416d21d690b4b85ddde7cb1e6158526cf962da61f3704ef8239c17fe15ff0fc7824fc825a161b0b19828cc3f566bad72f285a5d513257d74af2c2cb55e89e5e59b70828b57889c5e5d5a295d5c639e0b08dcf2c7e1c188e1f1b04cd87c1c2a7689e5c5e0960dbe3cbf94542a28b9c3a3cb1fff45b285c5c6a621d4d4462858bc2e7e09654fb28335545ca08cf0582b3394146a16350f0a830542f5e1da50f52825dc11de15594d62b108514c2169b0564820ec13760b7b0f23823457d09a2e5e7c28db85da4a0bab0fd587f4c2c661db30579a304399cbf8e54a726339615b60b7b0f23a27159cb194e58fffa9d9412ee1e614272c28b56b89f8e58fb187ffc2f2a15950fca823bc3d4a17af068ca6b1541ca169b0f4195cb341cb8a614d6282b242d360891055d859e33ecb1fff0516a3d943cc2e764c7b2c7ffd4b0a) (ReplayFast.packedGroup 6 0x8390b8cbfec3699b0c5b4cfa9e75b299bf1752bab82eac18d61fd30a99876cc2ae6093371b287ab50189c8cd8fd68567b119bc0cd0b7aac3363ffec0c54866c2eb412ede0cd8fffa7fd410fdc0cd8400afd342b02d174dfa6e1d35ee9a17b70ecfa0885e2eaeac4c7a6c28b53699f74df8ba8d4c5ec99d74d8f5685bfb2e9b15355dfa8a2834e9b1d354732b2f830e9b0aa750067ed362b020c8f48ba99c13369b086563267ad363ffef17558a685bd5329aad4d0b18828dc116e8e550b73875346a620c6d04cb87ea43cc2e9b4d6a6c7ffd6a9a0c37472ab10336a9b1fff67baae53419fe16ff058f8757c10feab74dca6ec234135a17fecca6c20043ffe0c810f638299c2ecee08cd8a6eb935ec99d14dfe5285a6c2cb663fb0b8d978b518e1fe4d8fffb584419fdde4d8fffb271410fdee4d84d6822db5c9b1fff0f56a39363b5a1efefb26c7ffc107e0a3f0fef85b5c3c7e970ce326c798c2da6e175752687ab43c7eb08cf526c7ffde2ea16ff058f8757d56eae78d0b8b82a150f1ae38d05d585eac3f561fd30619858cc3fe60a8b046582dac3bd61d8b05798586c12c62d49406285d8c3ffef1750ad1a1704154608ef397585ebc1826fca55dfaa223419261f13041185a6c2baa0ac30b2d85cec1576764d31fd824e42c5eec8d0abcaa2d3cf1bf1750fd4bb5950189878df8ba83344150ae38d49c682dac3ed61fd30b1985fac12c6b051406264e37eb1a80c4f1c6c7ffde2ea1e356d2c82b6d77ea169b0bd78321d9222b2054c6c858bbeb1b169d0fffbc5d5fd1a0c1b0fe982cac15d61deb0ad18258cbeae08ef2e55b4304e5d6fca50b1185a6c2fba165b05619d934e2b2162eff46c7ffd091a1deb05f587f4c1866158b0b45b5a3414cac68ceb46c7ffd0d1a169b7e52b1a362b4608eec346c7ffde2ea165b056d85cec1576764d0b17824e5240a17af31fd85c6c2b36ec8d0f8d8766c182a0a870467ac8149c59ec8d8fffbc5d42e36159b0f8d8766c2c760a8759029b48c9c5a08cec246c5d8de2ea09632e558e413311b16e7054b85a5c3f5ab08cc446c791d37ea0946d846f8234147e1fdf4b8678237c2ea8e555f86b6314162e970cdf86c34143a9ab0c56786abc37ae1a5fd6e786e5c343efed70d5b86c31b43cedd70d8404b80332e1b0a2d7d86a9c362fdee17504d68267bf61bee0d0502858143c0a0905068285b543daa1e55046aa7435ba1a830d0ff7830fdda19830df202ab034102eed0cee86e2e94173d9d0de6d282b5bda1b09ad0400bc5d5bc1a0b6972028283c2d4e17cf049fb1d55368a0809059691d5d821ae2050b3282994def61eaf0eb7a28150b8208f10610b1813821bed2905a8a61c42b461d6eef06c585dc2ea1696f706f083415ae0b9f0ff78283c187e16a7690682025b41a161705b4826b5db4adef4ed06fc5d43f520b2d23ab826b5bdea16d30432bb593a41bf1752056b7bd42da6c754e106fc5d5c2eacc0d0f33ab03419a21d4d7dc26b037c80a1f16e606c200413128e556206ba03411c2858973ba82b1b881b080104c4bc5d43c6209317abaae623d01bcf757806b2036135a159f6f7a7c037d2ea0a17063687eddc01b1fa943ba680363ffec00d8b33affd43d5a1ea6dffaf85d55b51dff584d6ba5d33feb086d0f3b7bfd7e2ea63fb18a0938b31feb169b4f8a7dfd63c5ad330dbfac30042cb60adb33eb79fd63f5a08b6d3fac26b413bdc7f58f5682c7b0feb159b59b2be71377eb0adb0b6da6fd62d36099b0643976f5640a8bc0f9fafc5d42aaa1f55056a904b4f43a0c1b050d8586c12361fd30619858cc2a6616b30ab9856cc14661ef3427a657d63d5a1feef2fac7ffcf29a1d5ee2fac2b6c2d360a9b0643ac815d1b199f5f060ac813d3ebbef50ad182cb48ead89f58bb1bc5d4aeae0bab0fd587f4c2c6608cb0b0d8e9048279bef58f56824fbbdebf175049fb33d5f5ea412d0b0d858cc14661fab35d6a39542d2e1d4d1b70af113f5ebf2f50b4b82a1508e99af5f8ba8b5244a12caf5f8ba8269542e9f2f5f8ba833443a9a47ad0b97acdd526ea16ad0bdfa21d4a11af7e50f6782c156ae9ccf584d4875a416d2177743ba85a5b29ebf1750502858151cea172ec27af83d45ce2080104c4bc5d5e3ca93c50ee8857457a4afb750ac487b2590e9e0f5840082625e2eabd651738877442ba2bd250f6489c8507c1cf758fffa3dd6151e09ad0427b85d43d5a0a0ef3bac7535b54aa6a5586261dd63a9aed74fdbac20041312f175179087a452021ab758fffbc5d4107ed1e561ba6cdd7c2ea177749bafc5d42d2e1d4d5df270dd63ffe083f70ba87bfb7aebf1750ef28308cbb4ded758f30bc5d56149cd75851c9b7731aebf1756fda7d5d7a36a0ae6dabafc5d51ce9d575840085a05c2ea16a6d2bac20041302e175056b7e5d7e2ea092d78288222332eb79d73b267a5d63e6a0b9f70ba8577b12eb16b141227c5d617ae0b0f4552745d6181e9175ea9ab85d62deaa534d0bac200413129aa50f84875c42ee2dd60cf3ac3415118a6bad4352831ab1ceb1fff6e3a85a943cca09650b32aa8143e6e08e705ff857fc3dfe0a6f693a85a5c1a0a1d4d0f3087ea57e49d2758668a89d4145a9474d13acb52415e616330fd59aeb5e6c9dc758fffb7ed43e6e08e70aff87bfd30ea169705b4a11d328ebe40535d6831ad5442a010c23ac2afd2aa2cd28dc3acb005b1b21e46cc3ac34143a9abbe52beb721d7032a0a50c43ac23cc15e61ef30fe9858cc2a661fcb05b5828cc3f56091b29ce77ed63ffef1b504d487f54146a09ad047f82bfc14ce0c376cda85c5c1a0a1d4d0b9fbaed412eedac546727aed63cc20a2d0fffa72d5b96a82b50ed29aeb411de17af475a82eac3f560c6b0aac85a6c3fa616330a9982aec13761e470ed982bcc1266daa50ee8a1044119e0d195a92766d7358a6e3d6d2c7a6d72b0ab10569e29b5b56b89f1b5e65a826b54369d1b58404bfd04badae294d0dac7ffc11fe0aff0533830dc2e2e0d050ea6beb15b58ad6b4c75ac7ffd056ab6b5f98c823bbad6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6b04b282f4c3fa616330a99855cc15e6093316a489425153a0b690542828b42e6acaf5560a879bb153bd70d040b7ca763fdec8cd0fd685b4c2dfa086570d670a76176ebc9d043687fbb793be1756d2477277e2ea889d0b7ab2275a93a1f35748e82bf54fe9d49dd30eb85d4d75a1fab0b198586c825a4fd704d6b33d4145afaf4d44ef74743ec5c89dd2bab0303113b080104c4bec7413021e310498878042e020ad7530ea7c7410da1e96cf8eebc7410caa0c0d78ec2765ae3a1fd305d595d5d8181d71d8f99855cc145aa821058487ea416c1fb1df2fa87ab43b3e0a2d60628202413b2b31d0b69b2033663bd91d640674c762af60b7b0bbd87c6c2d36099b0f83824ed13c9dd1d85ca82c4c3c461e9d5cf282d8c124a1fa30b12834941072163b0f8d821ec3e0e744d7e74764763cc6086568d67a4763b3e09ad04ef85b4d23da82ed0ad282e942d4a17b704b782abc3ad2ae1d0e9a8b00524aa1e46d70ee387518da0c16c70efc5d419a21d4d754a85c15119a1dced30ec7ffde2eaa00d70f6a70742c621ec705cb828dc2dce1ead0b6bbdd35c2ea1d4d4f3a822dc18da09970fd487985e7ea84e4ce0ec7ffd883a1597064787a3de83b9175060787eb410da1f8f42f6832db883b1e9d0fffb407413ba09670f1b833fc112eb01d051fb85d55e19b01d8b7ab7593a03b1fff4df685bfc14ce0c37058f8757c10fe171778ba828b58fdaf64d61baaadd43a9a412d6e5a8586c43c236e0e3f6c5bd43b5a1fff0f7f85b4d26d99bed840082625dbda1e31049882b9dfbda1f370b69a95d5e2ea0a2d0436bad13fbdb1e63051687eb5881a0ad6f6f6c28b5f3da1767586282b1d611a1d4d4af6c7eb410da08e70ae3a17b62da6a86cfcf6f3bb42deae1755aa6ac235311a09d50bff8753418daf3f505bb647b62da6ce6cf0f6c33451dda16d35f76b54d5e6c9beed8fffbbbb51c9a083ef776f3bb5f4da0c0ee776c7ab5ec998eed840087ffd55da1e810b1885f5c186eeaed056b821b56ada1e970432b0303d5db0a2d66d26abb63ffefced0f6382e5c146ea8ed0b6b821b4132ee7f54176c21959cd9fced8fb187ffdf1da0d130f47833fdc9da0a3f5ab6bf93410ca0bad0ebb793b62deae175472abdfd4bfadf8ed8fffa43b42e1e087f4476aa3b62dea0a2d472a623b63fbee86d0fd6aa1b5bc9990ed8fffad5b42d4aaf6d0647a45d4181e086d065b82195ca69af6dedb682da58edae76d0b53821b5f1d215c6f3b6c5bd519d209a6e3b6c7ab5ec9ae1750516ad533b6db1fff0b7f8299c163e1d5f55ba85bd5c6da1e6349b6ea1b52199e36d8fff87bfc14da09770bd287694134a17af047782a154e9a9bcd5dfab45336adb1fff54b6bf9b42b2e0c8f0f47a45d4181e8e6d04368798d50da0cb6d4b6c20043ffe0c8105338259d1cda1e6370baaa1b5aaea086d0ae37f9b63ffe0a2d75a6ba9b59cda1ead061b739b63cc6ca6cc736c7ffd74dae66d05c782b7d34d9e66dd3faa19b5aa6a970cc336e69b5f4db1fad0fc76e9b6191e155f4d36c28b5d699ea6d8f31a95d594db1fff5a3687cd419ae1def0b2f8557c2ebe0adf4ab28334416d24ab90b7abe595e8da17b74636c2a15bb49f46d8404ab69368dbe1756eb287ffd08da16d74c36820fb08db1fff0f56828ddb0dba86d5866661b750dac0c4f436f83343fbda86d8fff8202410ca906d043fb41b63d5a1fdec836c7ffd00da08ff6036c7ab4187d806d8fffb2e943ffef17578d685bfc14ce0b1f0eaf820fc13b28f4d0fbe95d5c17561fab0435831ac3fa616330f19854cc2d66157305458292c11960d1b05798222c2c360c4b04998b525cb5a2e710b8b828b4150a95ad0b32829942f5edc2d0477656b7379a9d2cf2d6fc5d50b5a0a2d6d9a616b63ffe17af0b32ba6b5299a1716f4d6c2a1577ea9bcd0516ba0b3e35b09d93cd5b46b7c35adbcd0f1f786b7e2ea0a2d4c1687eac2c660af316a4b5ab5355a1e350a9a82da5bc1a0a174de675ab7e2ea0a2d4c1682eac18d60b2d0fe9854cd259a4756cd56e57d5cbeaf1750516a6d35305a157d0ebeba7d4175617ab0fd5821ac18d61fd30619858cc3c6615330ab982a2c149608cb068d8282c3b160af304458586c1896093316a4a22b5915a0a856396722b7ce5af0acc456c2994c119f0adce96875bc3d5edd2d4b96a3cb42f9e1559041c858ec3e3615bb043d826141146d070c796c5d8de2eab1c55ebab35d32e5beea5040079cb62cca872d6396c7ab5bc19872dce96875bd465a17cf799685a6c1536093b0643b1d13e65bf1750f238b005762aa4150ea768cb731b215595c3aa30142b2a8ff4ee96fe5d5d8099d2d8fffa14b4d572f1754c1687eac2c660af316a487ab43ffe9acd0b8b614b62ec61fff78ba83345b05a5ab94da6a60b43afa1f7d05d585eac3f56086b063587f4c186616330f19854cc2d66157305458292c11960d1b05058762c15e6088b0b0d8312c12662d490f5685ebdb66adc2d0477bf2942d36165b3b26858bd638abd75051c8304cdea24ddd0b4aa6be3b85b080104c485d8de2ea89f5052a87c54192a089532ab858e418261d490aa08308c972e8974ec16eefd5d059982dababa6d33d05b1fff441687ab42abd882dcda6855f4aeae0bab0bd587eac3fa60c330b1982a2c3b16161b7be687ab43ffecfcd84778568d0189f7cdfe5285a6c2cb61ead3b2687ffc2c5ebbcd77fa8233b779b82cd5bfa76f363ffed74ccde6c7ffc1352d74d0fffacf343d5a087ed9e6c7ffc145ac7f50400826243ffef17542e6826043c6209310b24830ddd0421e974ba682da43f5a0a57057387cdc3b4ac5e4c2e6c7ffdb39a1ead068f767363ffe1ead05338557c12eec2cd6b66823bc134acecd0bd7876b43dfe9b4d4d66a27d42e2e1f156d2cb17d42c5dcecd8fffaefd5b4b2dacd0b8b75b363ffefca50b4d82b6db4b217176d66821951c99dacdd726a6b37e2ea9b4d2baba031417560c6b0fe9854cd259b1db30ab9824cdc6c9c2cd8b69ab933059b1e9d0b8d8566c3e361d9b0b1d82a1c1872) (ReplayFast.packedGroup 4 0xc8dd8fff85bd586ea09657aaea35d42c5e1605530ea5e742afa6bad0b8b82eac3f560c6b0fe9858cc2a6615730579824cd36ba15696d2c825dc15b69af50b4dadad336bb1f630fffbc5d42f5a097716a4a6bd44a1208ef6d9abcc65582a17af0b4d8348d73ca1e4765f082d8d513a17a32d1e7d5763ffe0a050542a5e742e2de55dd8ae877bc15be8b9d0502858143c0a0d05060b82da4b57216f5769485e7b62bbee5d059385d9d173a0a050b028289cf356be5df8ba85bd5c2ea8e74f72ec7d8d98ba08e506728227c3d3e8b9d0502834142daa08d5040b82da578ba0bb7652ea57d3d4bbb4cd43fa94af394bbf1750b7ab85d5318a94750acf855f4195e0bd304b2b4c742e69bc5d8636821b42b3e1fef057eac23398bb15ad6a2e85bd4135adf9cea2efe175173a1e3f05bb87eb50bda17fefc2ec28142c0a1e05068287ab4187e1e3f0be78753c2c2eb08d05b4855f5de8a99750532875bc2b46ec04efcef85d42ffe94f545ce6be763ffe175f067fa16c5c2ea09ad0eff65e77e2ea16f570ba87535158a1705473a6ee763ffe0c67041b821fc16fe8b9ce5cef85d5dc998b9df1ce8597da0dad39df0ba826b43efde39d8400af6742b0215970ec7bd0737b3b169d46ce855743d5a163f70baa18231b3b080162ce832042d02a59d4af685a9b4b3be1755c74716762d3a999d0f2eb01b5c2ea8d08cccec7d8de2eadc9d0472833943aae1def05f7a98742afac29d0404bca75c2ea6bad0acf82eac3f56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e37059ba2e74140a1605042baf975e181cbdd8fffa4f7413de0d1f0f56a9c3327bb1fff0516a0f74101e8f74c1eec7ffdbbba0aa76006777763ffef5dd066b828dc3d5acb9d0b6b7d7763ffe8edd0fd38597c12be087f0b3f879fc3afe0b7f5dce828142c0a1e05068285b5411aa0a2f0fa782c5c16d2dedd05d785995d4bad39d0fef77b77a0daf17570baa51d56e1a1f7ec76ec7ffdcdba1d5f6ffa85bd4f299e6ddd7ce960743ffee55d047f85bfc14ce0b1f0aaf87ffd91ba083f616eb7374140aae4d0f3185b4db0d9c2dd8fff8259414cacfcd0f7f773763ffe1dad0f7f85b4d09ba16050f0283415f1ba162f046785c5d699a764cc26ec7ffd26d9f8dd8fff858141a0a162f0b8bb17d5b4b1) (ReplayFast.packedGroup 0 0x8010fffbed34100209890fffb2f74130216310b248271c3b2e1d57046b85f5c186e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 38 ||| pos 42 ||| neg 56 ||| neg 59 ||| pos 68 ||| neg 77 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 108) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 65 : Nat) ||| 2 ^ 76 ||| 2 ^ 84 ||| 2 ^ 113 ||| 2 ^ 119 ||| 2 ^ 136 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 217).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h119 : (2 ^ 119 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h217 : (2 ^ 217 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h76, h84, h113, h119, h136, h155, h169, h193, h207, h208, h213, h217]
      rfl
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b59 : CertH5.Sinz.extAssign p w 59 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (59 : Nat) = CertH5.slot 58 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (58, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 58 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b108 : CertH5.Sinz.extAssign p w 108 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (108 : Nat) = CertH5.slot 43 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (43, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 43 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b56 b59 b68 b77 b84 b96 b103 b104 b106 b108

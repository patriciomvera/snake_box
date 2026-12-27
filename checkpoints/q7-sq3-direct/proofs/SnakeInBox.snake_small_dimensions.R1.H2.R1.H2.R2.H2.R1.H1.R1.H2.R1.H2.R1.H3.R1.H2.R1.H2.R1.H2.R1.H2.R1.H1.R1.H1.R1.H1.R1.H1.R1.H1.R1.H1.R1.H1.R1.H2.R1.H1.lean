import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289417)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431))) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 131403384938639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085)))))) (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322573477))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 1531963) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 44535120453641) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 139035177109791426989342916)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028331806791) (leaf 44535523106831))) (.fork (leaf 61028331806735) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (leaf 53331750395977) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651))) (.fork (leaf 51132995624981) (.fork (leaf 64327672045637) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 70925010313305) (leaf 53332555800609)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 70925010280529) (leaf 53332287299617))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15772442819) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016824881924623630434348)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507191877809)))) (.fork (.fork (leaf 132507057660081) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124604948656))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816699) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727731888189) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489633)))) (.fork (.fork (leaf 4522401) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 9664552976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 15772336214)) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 16107044955) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe4c58264bb3a890b220e7e279ba14380e38074e077903dfc0f848f87274f87bca75a07d6d9df44f2e2797a389c1c7c072e9dd94f259e570e9b07b701f1277653c889e3c8716074583bd81e2d3b760c020ebe03e94eeb839483adc1f3c0ff79dbb4c58264ba18900e744ea242c8839f89e0a4f102775a1d400f94967f66b007c6a62c1325d0e744ea242c882c981cfc0ebf03f721db99ac03eda98b04c97431201ce89d448591073f0225c1d56b1ea66b00751a62c1325d0e744ea242c8839f8179e072a03ae01e180f800ff607ed336107d941c481ce44c58264ba1ce89d448591073f13b751c4c071603948396c0e48cd841c7f0e7e276b23a381e0e0f0e078b936f275dd325d9d448b26073f01cc89d9a8fee076f336f26ffc39f89d944dbc9d834c58264ba1ce89d448591073f03fa81faecd841f5f4c97675122c981cfc4dff076d13160992ecea242c882c989c004da30ed30fff262c1325d0c48073a27512164412960e2e03a301de01e0c0f0b0787a1e281dfe968366b00ef78733839cc0e713a760e744d840f711f5b473f039fc0e84073e262c1325d9cf84e80274283b2c1dbc0769474503b680e28074407631368d9b784e616715938481435388e1ce44e79472d83af89b79380211f6848a072f139e47155325d128c0a1b9cc34c97464d011c49cca8a57050d130900e240400664ba1ce80e684e664407038980e5207184390b30ba590c1cc6700539850e2407310388cdbc839881c441d0c07340fada18b91cfc4e554635839589c004e201db54c97464d1393d9406071207394e40847db325d0e744e34271ca13a89c8c848a27108720a62c01ce89c808e9e07bd334507b9531600e744e00271001da51d144d811d9d4c58039d01e450e320f1f9c314e2b271681c641e3e074803c93380270b413a80e2538a2992e8c9a055fc9c1a711138009c404e1f074513710767ceb46595532764035387a70ad1dee64bd31600e740552073d21d000e6536060e904d831e4f4e129b890e76664ba326a4d7d325d09c804ea0cdf83a180e804c58264ba18900e7407321cc2a4a101cf4cd65455f937449b0039da0e680732074301d00992e8624064d01ce89bba4de926fa213aa695d3795992e8624064d01ce80b2249c103c9323519306056c93854c9766f2a15480b230536992ecde223bd8faaa62c1325d0e744d84228b8fbb839d02afc9bb0855226c24c5fa6e72139009d40e6a664ba28681ceccc97464d016465045325d19344dc8450d039d90b23280e0e744dc403c8ac54e46a5325d0c480c9a039d016449838856c23c48e6a82500295c14b410d643322332d199c86520655032bc19ae0cdf0344819501a8e0d6e03991317d0e800e8626d0332500e68073a26c18e76839d03b189afe3b3a730a1289439a01ce89a304c97464d13651162e0b2a073b30cc473dd325d35800e6a664ba32680e740e76617690cc446040e6f473db0f81085c1a1517ed873c839c135801cfe073e03a10399c0e220731264bb345d09c80a6b0298013a809d209cf0cdf84a241ce64c58264ba1890193412841cc2a3999932e0e7b4593935840bc4bd1a992e8624064d1103073bc2b7e651411c40b304d1c4272029a80a600a660275013a4139e05e2073f8399c0e7c071103a1039cc0e624c974312032689a924aa49a694c97431203268085c11c1435d235dd1af486be46bb01af01af60d7e06ed0372c0de206e106f7934cc9a588adf21e30e77a64ba295c21aca4565cc2a332d19548d5a9a54e616878c1e4a992e8a1a2690215080ab4cd23668cc184857382af8167f327e992e8624064d10ce473bc1c441cce07319a3108ba636f0e7f073981cf80e844ca0455f82b7c998a4d0d458b81662665533359a104b662452217987354100511f6862e662c1325d19340a1e050f814401e3e85e604390b96987a64c1f21ff037691bb68dde46efa3ded1e9c8d76035e035f81afe0b1b035d01bd81be40d9a06d986b4c7e7a0ae7088fa265d1e6e87a24fe90144813940f5e517e21868146e230003142c9b8181c060921e40c8b50820865202160341c11ee84a014bd4c97431204a101ce44c9743120326825132a7e992e8a1a265c039c898b04c97431203268942a8b17059302c6c9952399a992e8a5a086b219911996865206550337c0d600d47265422c5c163612894739117dc73dd325d19342e59421704a251ce526ba992ec517600946ff992f0de6037c2e62a62c1325d0c480c9a055f82b7e50ad10640e224c923eb73f8c45b5cc6da633215481d0e8650073f01cd07e6c84a102510295c14b407400743039c80e620738073f81ce898e887420733839cc0e64073e25fda4359163418e14665a32aa2234e6142512cc58038901cc81cf4ae3e1cd504005cd38fd08401e3f4004c7ac3b826441cd01cfc0e87662fb3179165e05991d9d4c581cf50e7645e501c480e640e66439d34f582ba130f5162e0b1f02c602c780b200fff03a0a1cd081068a57052d01d001ce40e7e039904a850ca04c4207db81c8261fc2f281d0c3fcd1ccd0ece5fc68faea61d232680a5d10620e70073e260ca295c3eb68e86260d81cd01cfe0e87450d01cc6616413a80ad92a5e730a0e72038881c480e80073203a101cea611c2afe2f7530850ad9243a983845ee1cef05e623e1a65623e2c2afe550c18900e68fcda96da84a102510251814b4074225ce839fc0e680fff03a0a39cc1cce4bcf03a001cc497f48e7e0d0a83a180e240e66473901cc80e740e87473b2194017943f1031093fe411f508fa473f01c481ccc8e860388839c80e64073a0743a24290ca00cca4665a1999194e0caa032b01a440ca8068e25e8839d97ef239851ca0a39a9157e0bcb1ed722aec3fba49cc1d42a637c223e873c5cd5a46d117dc48810e6d0bca1f88394182b601cc40e240e7e073901ce80e8008fa473323a180e2207320743a24290ca00cca4665a1999194e0caa032b032ec0d220699034712ec81cec859a05e53fcc82002fe9c1cd48bcb1ed72ea1572828abf055d81cf1735685aa02a4015a12368864105f702fac7e76844842109178873f83ffc0e8287340398816d00e788e73073381d000e24073a047d239f81ccc8e860388839c80e64090a43322332919968cce61f501948194e0caa06578e6141a9c06b0034c8351c1adc05a017a7a39dd82684b72073b2c0108bf239ee0b5405a12499246d1185cc9ba0e620e8603a10399c88308624073fcb65a54091c1a59132d610ad80711073992a141ce407340fada1d00730a237d25501884873992c8c0e78ad7d03888100111f4c89423500e6988f5e2c69258e8b5fd79b03c3c1e14a34f90ca40cba033201a300d200698035a035bc1576474108d512cdd8e84842105ad3f188200223e9102c88aa020a023a915e485a2231c904fc121486294497c88b87ff838e81d3c0ef307b781f0491be3e1a0e232a160e232c7e0e3084ea91090e73258c1f5b835821ac90ca40caa033248d5a57a92bd80e684b0703a012c380f24c97f07dd262116bfd2c2115be4b09079332a883c8d244d802439ca54fc261c0e8008fb439d12bfc95f6848a2549872282b6039c80e24073291a9073223e3215b01ce44a9331090abf888f04e40535814c009d409cf039901cd00e7407121ca0a2afc0e804adf1cc2abd6492180e76456f924711ce40e7e24c08736821712b041cd4af5921f50b96161ba85da073b21a891a8c8d4745d902b7c0ca40ca7065501ac01abe0d6b246aa39c894d60e7e25602190018ce8608031432a0c61dd01d473552ab195548e76447da16c023828d77435f2de310d780d7e05d7017581bec070006f782b981cf6859621fc858887672bdd03b5439d923828d775bc621af00e082fce5cb4859823ef0adb8d410e67073981ce895268a1b050d039a91cfc498243890c54d950205e61cac4712a50ab2a011cfc4a8b603a86854910446a01e4d0e76654081c480e64118608e0ca3d97ac90faa51cc18a1185f0bf60bc51dd294f04a79472781d680fb0ca14203a8f2b98a9c91582a90178891ca87122517839f82ddc4a3d47352bd6487d44a6b24490e7b847d3005c0b6405a202d08242918ce8a3e0617101951954066906ab035c80c88840047ff81cf192780beb202f0159815940628499c0da680d6086b146b3220590ca40ca7032b0336c0d44102646a5819c812f6146c02df22ba812bc098b42e4a13985efc39a95eb243ea0733253f4364418bb4330219480d4406b40a360666436486c620e6408fb43173289d167c16ee24e611dd250b528951cfd1dd211f6862e650fa2cec2ddc49cc942d4a1a05430158522408e7e93990de7435e036bc1bb61fd7132d0e7e94273a9c91a94a090389128381cd4b15393050e6a42f3039e90e64477593c94a07940d492c921905e2940916ee2501039d9933c1cf28ee849e864cb90fd80e240401447da39e90a8449eb444f011401d5e874c4593830a815f686f846f9235d80d780e1707059bcda4f2239ed164eba120e240e6643990b94c73d41508939485e6218285bb88ee80ab648fda4668151e0b2f0743a39991cf6873c42d512730939a0e6f430d1267d93601f8e1cdd1ef493810dae4b1eac5287353020d0bc448a40b77046681cccc9971cf718849233056e8a2749b846bb0375c1c2e055148018176058a4447e1b5c099642ec015450dd886bc03860400c892416aa4d6526b439e416624cc42b6e3d9c232c0c3449a8593506b09937018a10c12322d4329019801a6c0d3e203588eaa4ce0629856d92375ff1c1ac10ca40d2a034c202d82f13177a17d1263928d886a246a521948195e066006573ffda4c6053f5912419450ca88cae4329032a8195e06b006b58352a194468564415220a48acbd6487d525da1a7c86a04329032a80d4406b403591003d28d8666611f485b202d0016880b42490c0485239d91476493c073db25710d688d6a46b5b01910ca40ca706550349c46a486782007a73c40bec05d41375040047ff8319d927a8c2b0617818580c820e6f6007a32a80cd20cf2068d81a480d280abb056f273c415aea1f344dd2212c097032604dd18343d1cccaf744329053f58fbc3ffe49c43ffc802e0c674617101951954069406b902b7917dc19121ffe0bbf6023017400c508aeb160d0651432a232b95eb206520655032bc1ab606b006b58352828d823620315218a54632864a1cfc0e722041a18901d0c46ff455fc912838901d024894286a03ad2435143407321cc29235073541cca485ce69d0f6d23bd09c804e904e7923e9730ac8dd039e2bec491ce3fe30a36018a90c52c8e92474109f473dce6150e788e664735a1cd991ba2fb10a7e851b0538a23543be148e3646a039a90e78c8dd1ff1b65ea08bad7f82d5446383582ae2c35941c440e68073a038901cc81ce5237a8f8c3c7e1cfd234e0ca2865446572194819540caf069f01ac2448c1a8108ec261e3da523200e7c0e7324648399c0e620e6a473b31bd4734e8636130f22320aa4488e073981cf80e6248a9244a122e01ccc8e7a56348b5dc1cce0e6a4f9610fa8c5dc39dd15be16ee2449039a91cce0e7b473d2ee2d85f42d9b600b8846419544036803d489424512166029b6300422550adf0b772e5a87352399c1cccb004073ba5bb823340e7b541c0ee2d85f40caa032a07cb186e42afc1ccf145e0b2c4a461ad60d4a0a36466484c381cf80e631eb61a1e069006ab914540a9c327542d60568839c01c463e3410ba433c10050c5c897e1f9eb1e1408208dae46d7a1b612006054606bb01af01af604b402f881b380e0406ea0383017390bfc9051162b82fc84fa229ba1ffe485c4300818c40c640e5a039703afc1fee0ffa427547c687ff920d509924838242b22f183e143ffc1ce6484c072b83c3c0fec0ff302f203ffc8fd61f6a0bcc4846443b838b81c9c072a8fcb0711242021d180eb2075c075d47e1a41e21e281fdc0ff68fbb1b1923e322f3c1e171f2a0b2247ee42f316e787ff920149016482d43a701f091f0e04ea9041482743a301d400eb2075c228b8ea787398e61490408ff603c503fb88a2e3f1a0e700400447d239cc902e880f024201ca08a2e1c869020c81145e783c2c1fd445170fc1073e8f8d0fff078781fd81fe645170fc30e2e038e038f81c9c072a228b8722855f839c88fda8591059302c7c8fdc84ea23f811fe08fecaea6443907209754221c83a9418b98fe28bd607d9a6b3c76d439fa3f7d083076f51dd4d6050d418f6c1c448fd47d6e8f623f3e09d447db039c06c640e251f8e0e40c7b11c8f0e86039947c6a3ee91f190ea4c7b11d550fb763d887e985e7839581d740f0b07bf83e781fd447cd435d235d81c141991456f91f1c7d9c461831be3f1d1db505e607d9a16448f623f3a1ce51ed2142e1fd81e9d0401450b814241e9c8f5e6089a36b91b5e8d76035e037281b8c459144bf8235c503c39fa3d6c286c0aa51c1a5f6223028d8d0d2a5d608d2b873991e25162e0e7f23d2910a88dd48624320f05e623ce315410c480b1b058f85a0d0f02c5f31dff4083431203268164c0b1b058f86b018f2688722509128463c591e3487880fbb62f987de87f3311683f742b7c6b8d002a8e180742206691dfe041c385d1c348d7606bd836b81af4fcf60c480e67073f91de9157f145e8e58476b23b9a39d91cee91864c6836a3873bb1dac8ed48a1b050b864c11d9c8adf8e1f05e68dfb0e7647332c0102ddc073c5d120f36078782fb123a02b5fd1a7c86a04329032a819740664034601a400d3006b4035902aec8e8211aa23a5039b911564110460b82bc98cacbaa611f4c416039b2f51c0b44090a45ad016848f5d1100200416aa38a423e91cf4857108cd015081cf68ab656cc216a8151e0caa1631016d90d340d3e458322c1d0ca40c2e0463913a873bb1b8915be05e60439117e42ddc2e5a073da39e90e78ad9856cdaf3600b540caa069f21a680d640652065d01a400d684712228fa16857d04285c1cdcb1f172851fd85184258f46d7415480e840e7f238291ba919351bf28deafcf28dfc40cd23800fcd8896e3f1e1cce45171cef0abf8dc50742073b2399c8decbf20237aa286c3b44fcf0733419450ca88cae4329032a8195e0d3e0358035ac1a9423028cc945501f9b01ff880889907076fab8c58c36ea4e8c3240cd235b22958810686240d6001d08178c2fd5073b2399c460446cb473b31add8d9246bc21c6039ed0e788e6f608946b2873b31b01085c18df63621fdd97d88fc82360c1cf175b22fb117f02fdba35bb1af01cdcc6341cf70b2a222805a942d563f3d2c1546a11cf5461a231b81d081ccf1ac60c3418a681068624073b239ad8d48842e0c6fa2f183fba873c5d6c8bf545fc111468d228bc6234c01cf15f62411216bfa8c081a7c862a4314a194a31cc100511f6862e450b814241cdcc6511cdf0e7a45e311a29142e0509073731998737d198c8ce00e6f6176919f81cdc873c57d888c080c52861a23328e7b828908b5d45ce23024c9181a891a8c8d4743290329c19540d07069d835ae31c4a6ad8ccc0e6e6334839ed5b30c1368c690b2a0b5587f48d4a514711654c132801618aa0d6086b1435921948194e0caa0332034e80d680d37068501a806ec0a186173c0b9f02e8018a10c10434e8716c51a0fec223681b5c86d846bb035ec0d7406ce07038385c0e0c1051110b30abd116e045a062301041122e863644bf8a71c9e3c182a1fbcdd8052f417d08106c62f1ced2d98465501ac80c52c0480c550742073382f185c940e6e450b91895085c18df57f7a373839e304485f6223022088018a90c528e7a60241114073dcfc803f542c5e215432580ca01003470ba38691aec0d7b06d7035e831be0bc60fec0fcf87e7a099644cba12e012ac1fd20aff058288c048b1750b90e67073b21cd91cd68e6e4743a39bd142e05125f0b059622fb407a98bc247050bc435c63fbb05e60439059d087a696a582ed45ec450dc418a2d3a1cd01ffe45dd22e9214381c6e0e9b03bc03db81efc0f8643e21174c7e6c3e2e1ffe08770713838b80e380e3e072701cb10e5c4076431243d78fadb020d0c480a1a050b81644163e456a22d6b16e48b8a859c07cdc5b3a2df116cd0e4c0758078301ef81fdf111e0e3c0e9f03bd01ed81f4d111e112e0e2603a301d380eb20ebf888f434d439483adc1e160f7f07f545878b4085a0c2f2631ea076501dba223c100111f48fff22cd2102408140906048383a2c1d76875e228b8fcd83b046c648afc8ada22c0a18901c8e0efe07bb83f2e2c7c104112cc7e468208077e22c5916183b442e180e520eba07cf03fde1fdc3aa8889407c903e4100361e247d6d0e683f360fd5455d220c22868142e0e6707ff81ce00b40456a228ba1cb81d7e07c407f783fe91e5e8fb643f721db98abe3d6a1ffe0e3e03a803db81f3407d043e321d990f208f4f43e5213a810e5146e0aa4452122ab228688a988eef07b5c51387ff915408a268ef603e82fcd87d3c3ffc12960f0f5f9b078c87ff81890142e05090cc4a10b80b4045352289a252c1c5c074603bc01de81e0c0f0b0787a1e280ec48770477fa3ba98a4c1dda1ffe0a6f071f01d401dec0f6e07cd03e780fa087d203b321f290f208f5f47a7a13a88718c3a845950299e0a7c2de816f7144e0c54862943042f7ba1c62179a1b3c36691afc0db23fb107110398c44785cf017402b4c15480e2244d762719139114340bbb039c0100189ca86020302018c40ebc0b6f05b9869b50b401b52035821ac51acc8d6743290329c0cac0caf0328832f80cd80cfb068b0331c734e1a51055721559168e0a7b040b222bc084c215d44c7214a409cc80de363300f689b713821de40f07078b403c87ff83fe81d7607c203fb4041a224911207e6c0f8a80850fff2252113451de407c25f9b0f8a8200a3ffc897084a8025483a2c1de60f0703c203c380f108f16078b83c690ee2b76914f302f2c09d4400142d001e010b320ec65d49ade68fadb11247e6c444803b0110f986083b8b4ca4a32a81a7c8d2b034d019480cc80690047d21fa90b540548889d0400447d23ffc0c48445b444b811301134089b022702418120e0e27074583a6c1d3e0758075b83aed0ebc0ebe0747a168009d40eab623983ab988c28b2a14d7a10b8178c44500b5585a943528a6d804cb2c1300e9289560fe903a5909700e97428903a69146e0a17746b0aff0ca8900e432ae23022230b1199142e0509074ba3a698718842e53bd403543153117c645095c50b6d0744450dbc49830c016000b7c8a7a154f074288a744500b5585a94132c899758260fcf572741cf80e71111e4604bf6e16540bc6508f05a002b882c1955642c1e15b41fa27e6c1fe27e6c1ffa1935103a883aa456438903999750a3f427e8f084602100568839903ffc8832442d477981e101e1c0788478b81e091e34b76903b8a3b19179604ea0597400187ff81d051cfd10a6178ca172730a0e7203a003a1d0ca0442103cc110743ca42f2c1d0c4001620e2fde1fca41da90b3205a01fad0946039a1020cfadc7f611b5c86d846bb035ec1c2e070618f8901e831210f5c88148a1b88134406073321c480e810f7208e2094621f10168087fec3f60c42321182d0327486efa35fc1b67044e143643c61db5058a449d8b5f83042364990d253f50ca2865446572194819540caf0358035ac1a94146c46370ccb4667232a8195e406551bdb003d1adc665e0adc43de85df42ee45e3159584a30a799d49c1cd00e7407320739039fa1e241cd00e741284473f43caa1e8a14d88dc444a91bb48dde46bb035f80d740d9a783d0732038943c78545407b8739011c40e804339452b82868142e050921cb215480adc05912177a64b8085c3985118107d6d1cd4c3a502d003a1887568a67073da39b91cf48b2a829f0e6f4737239e9178c438b45954366857f90c105b3099510655034ac0d34439a03f481ea9871839be0a9043975f9a0aa799172150a1b022bfc841c1f5b5cc2839a91d0c436b03d4a1ec5178c0401447da16c03fb0959506d7236bd0db08db246bb01af01af60d7e035d01b381b7e0e1706e301ba81bf631f108288d375166c88ba0479211a811ae09174208228b812ccc84a0bcc0e6e42d0039e90b30c1323fb08dae46d9235d81afc0d9a7e730fff210710d540fe487da479721eb10b2c16a502f210970fec4e6141cd48e76473da165a162c3ffc0fb488721e5d0b17058d90ce83580b985219fb0d1486861e520bcc43414b3a05a960bd43d5960984d961ffe07f2479721eb12d4b044e841a6b0285e412072193215b81cf6c3042195a43590cc88ccb4329032a80d600d478653192e0ccd88c080c52b2280c550e7b42d008df486084307218d0666c5b308caa069581a681a9f0c3e21ac866446652332d0ca40ca70655035380d6006990695815c4645c0fff0314ac9b8177e85d008a60b06a17d0435a17e416618bbc1ad11adc86520657834f8199c10d6329305a118cf21190a3640258665a333919540caf06a388ded80ca8d6e64510aff210a83a1a170c15ba1504236847bc199119968cce4329032a8195e06b006a3835b84604062a60160629a149a15b88540842e21622296821ac86644665a33397f4e06520655032bc0d600d4706b708c080c5486295192100b0730a05a00fada39a91cf48b2a0b52c14587ff8fcc80b40192e0ccd88c0873080fff03a0a39a91cf48b2a0b5585a94178c304c088fa265d1cdc9fd2116b8e6f8200a23ed2b2a08f2422d022dc3fb08dae46bb01ae80d9c0410448ba25fc0a426e9a853810d617d3a64b91814199119968652065501a240ca80d470c9d08c09502d096d09c80a6a053310a01085c0fff073b221c81cd48741522b28d5919540ccb0350035ac21ac1884413b425c07352621213bc3ffc84ca1674073b21d05331c39ea1ffe05a021332435919968caa06a38b95c84ca1674073b21d051cf48e6e42f1022e8636e44d284c885965f030fff073b21d051cd48e7a42f10273c79b4842a1ffee60e1cec85962128221c82d4a167402f203ffc0e82c07a60bb18ce87ff908d5238286ba46bd235d81af60d9603740367c1c341051073521d052006073c4c42016801cf4c1e00737308dd21ac8ccb5168ae57a02610078a5c459d011f6862e47ff81d050bc405a0073d3043529c440d2045d101b0805e932818f4236591b2e8a2f0517035d80d7840d3031b2245d1b7e0dca06e3037c81bfc1e0a04ed414b858b81644163e417f42171069c84140e7644390e6a87dba21c83cc4261c83b01f5b474304a851cec91c142f101ae91aee8d7a435f235d80d780d7b06bf036580dd00e0a06e58367c1c3406e108288400c83c00e6e60f3226786a4c40734737a435919968caa032a406f8735a8d5919540ccb06850435a0eec22e82e888a5f63d10e6e5ae20ea91203c0a36830904e604e5818b91ffe12a1473b21d051d0c07364735a47050bc44070435d235e90ab2055806bb035ec0db80dce037401be01c140e1e06cf8386820a2100320d4906d114be0519031b22fc82e7e17fa11f6862e45372291c148c06365acd2245d17ce1aa445cd1274845d014598d54139014d40530053307d6d09d404e904e7839d91d0c086f08e0a1ae91aee8d7a435f235d80d780d7b06bf036280da20dcb06cf81b8411160e6a4950a39ad46ac8caa066584358830888ba31d504ec1744a9df511b40c4714150fff0b52859d082da074160baa13a80f3041660f23416e2dd512a14735239d91d0c05e60b752c5e108b8c19a130e0e8605b3905951ffe0741473b21788989d054c82700e7a47ff85aac310807414801839d90bc4410d439e222e863d085160d781034c293a1cda1ffe0741473d3053873b422e98bac178a06950108828c3eea0b600c2a04f9213e117365fbe15b6fc8a178c1fd804cba26590f4c88da821d060a0304016f918cea36402fb014794fcc385d264c430619540d474605040042510295c21ac86644665a33390ca40caa065781a180d120d360358019501a8e0d6e1181018a50c54afdb51b3016f90c2c0ba70633a2a9d0c1004140a83060a0304034f90ca48d920bc87f620d60afde0d650c170d92ad7f8b361fd282a901d002dde40d22067853885fe21af00c42410287b9a2b687bb41ce00e7c40d40743a1cf11cee8e6703a1039cc1cdc8e6a439b239fc0e2207310735a3268142e051204ab8538d09440a4e086b2199119948ccb466721948194e0caa06578337c0d700d4706b702d1828d80c67592f8262d46488bee0322225c8189496b62ce840d062f114db09923178898b1708a066102220654326a041c154029b644d20bc440bb43172297c0a324095482b100bd0c6c88d606cb22d781aec06c606d32e43847da18b98132890b046b102811514045c2045223d91aec06cc46cd21b181b4c0e07070b835ec1afc0896080181c181bbc1095055ba18d9153e4e0608028410435d235e91aec0d7b0d4b15d88200b01f42d564092082108fb428c04ca048bc23ed1514408a46bb01b38122e8442025b16e286ed012d9acf47d6d8104855002f1059d089a4fcd8743c3a180e800fff03a0a1788b69422d808b88dc608b82bee80f085e26b8d167402f1132d9f9b073097ac8e69dd58c17886b8835c6805505e2804d067106a3851b0fa842ca882b423e90af0048e192f82d2915b416da1a8f00660d688d6b4329032a80d600d478031060a0575901611954069a1422400f847d2332c1ae42d984485228f80c888beb0565016f9160caf7d1a8d0ada11bca52e12044a80a182c0609030c030b8e8ac3ffc805a1f6a337500f680783f3247ff9003072bd00e873b41c581d16fcca0e2300de0d60994f0d6507317e65322846f706294358219480d3006b40ca50584859504ca1f99cfcd83ee41864185ec89a804e91c151b98e6ba00f8e7b82cc34df8ccd88de532928629469f2431591441658fe5434f90d408652065501a880d64146c0c5306b446b5a1948195406b006a39003d28d88bba1a8e2f4b46f70ada1c8d3f361cbf31f20c5304014fee8468858a41186055d21571132c8a873f1506241fea8ff887ff8ff4e29fac3727feabff6039a07e700e24073240573fd7080307341f9b2128409440a57052d0fe711cec8731038881ce011f48e67039f039fc0e840e731fd3890a9cd3a077839a0ff497f9a3fdc1fcfa1cc9fca415d07ef03f9a039901c4930d414e814ece5ce0ad83fd1039a04a25f9b411c47f2e3fc842a93fcc839a37c0980221cd00e7405a07b5307341f9b2295c14b43f9c4c70839d90e2207420739839ed0e6208fa5fdc01ce01674435a0cc88cca4665a1948194e0caa066f81a240d22065406a38399c734e3f8c5159a17a40bd4e6ae0cc88ccb4329032a819be0689032a0351dfc64da6516340b1e1fad073203893f9887cba2c687c741ce9f81cfde00e6407341f9b2251814ae0a5a073322cb80e24073a7f1539a70d0aa0ff9f9b81ce01cce0711039881cf81ce60e76473d24359163c0ccb4655019507ef20e6a45e5bdae9cd3a2ca82ca01cd07e6c84a0025081288128c0a57052d01cc80e243f69073321ce84f1239aa130e0e665fa3a15481ce6071103988fd150cc88ccb4329032a819be065406a38fd44624c0e67073f81d087e803f4207372fcfc735c10050a740a7703bd03e7c1f4c3f401fa101ea17e601e720e743f371ced08fa439f01ce048541950734e89da734e96a20a2cdc3209d04002139c9b627526e6520b540548161706ba036734dd85e3aff1832801ce9f8f414f02b8c5abc47dca798734eeb8a184c0516045d02bed0df08df246f9a35d80d780d7f06df81ba40e1006e44f013ab05cd3a19455f5e19520e80fc7273283ece784e855205e5039f9f8bc7f7847543a187a2c0731038881cf80e700e677e1f0adf7e053e861f76839fc7df23f08073901c49f82c3a290e9088727a390e6642cd0f6b8735416686f1c3efe08e0bd88835d243c01aec0e0a070791f887390f6a90e243ef303990fba1f774139009d2245643a1039cdc704d78c733411c431103ea343a10fb9d0b40c0121cfe07120399039cc7db8850c08ce039a972829fdd08c33e0e8d9c06308319a0e7b500107fed5b3686604330a19890ca40ca7065501990199e0cdb035101ad01ade065c034a0faf423380e6a51be839dd3fba2e5208c3039ad7cd8e536080088fa47ff8168015bcbe7942d081688159605660633a2429147c29f9461b0bde9111e0446030e016f915d4081644bd825783606aaaa08830e7b43a1039fc0e640e721f4d213a80e2429151cf52c7407352fa481ce628741f47a15b06520c01209c804e90739bc7c87398fa211c948b2f100801c6909cce2ea6fe2261a1cf5042e1ed8215b07b708471038901cc87cf637f1073d2f474c424b9787cf039ee7bce23ea0e788ada02d50f97109c805261f36039cc1cd49f2c5efea2b2df3347cbc3108ac521729039ad1394f8c611f48ca6432a2329c19540668066581688121488c72ae508fa4c42239fc1ce607421f28a53f57bfa8ca6432a22b2def64100511f4919c073527f745ca40e6b5f070b148223e89975f158f8cd08fc08c71f1ca19480cc03e124475220fc1156041044b30e6e8332057bd7b48051c039b212f8737cf8c07bca26d80e6d08fa48cba35b9195e0cce44bf040042100f86c7c1a8a4f02950465d2bd606b446b7220590ca40caf041301980199cf5ee0800840144638223c7c2487364329025f80ca27e420800865a03300f4b821a42859ca1410017bfc86644665a19481954065a0330033e81a0e0cf7021a2209c75361fdc1cdd225f11f508fa4a7ea14300ca28ca6432a21948194e0caa033001a64199605a204852231c11d48576160f0ca70655019a019960d6b02d1068a90f9c100111f485a102d10f74c121491b446652147817dc0ca71149219b80cf0061c061b026e9084425ea080088c7051d812710cd08669433523359194e0caa032b032bc1a340d6a066f033cc1a4c0d73055d8319d5eea8bee042302a6813748644430e097a8739039990b341f84439901c4831088a6a7b0f0e7303a13dad827539f39ecbaf6940b403d1a039901c481cf4b4f51ccd05a07b4308fa4485228ed14b439fc311029e60a7e846700e640712073d239a9165ec9f260080e721e922f61114d4119c4389039ed0e640e7f073ba1630734c14fd0733216683eea1fce0d663d1f873f8e56508e205901cd307cb13e5e071203993d79847d214b1ea8439fc58d239a6073ba100111f4ae520735a39ed1ccc873c42d50b1887a5a2d9842db232a81a7c8d3f4350a33dc0cfc069a03290329c195e0cba067381a300d200d57033b0342c15763d4f452b027287a663d21040b220980b44c8ae0800bd455ea3815a90ad08bea02fb02119e9bc23e9111e897e0800899a1e9e210807a668816429401048104e13420ad485685e9082fa815340bff51a507fd8753639ba08008420022422059118e082611d50400464b8293c0a58119746b52329c0cd0286623690e77473d22cbdcbc41001108ceb162054104c17f711ee23f7074842753d1982cd35c883a423a290b34e7b215fe0b2b07390f151130e3cd94272029a809d209cf09478f3fd7a00842e039c01cc40e220e67073981d081cfe073e78f912913109071203990d6dc0e700e67073981d080e2207310735a39fc0e7c0e665c6d253f50ca28654439e2194819540d3e0665835ac40c0b3f7073ba399c1ce60742039b239ad1cfe0e665c6d210b8643292934ab8873c8733bcd686a72ae2c6a7c39cc78500712039881d080e7c3ccd03990bfc4733411c40a180732039c039fc1cee87110c420f2f9085c32194fc22164072f8ae684cdb18ce42ba0422c210abc1908ac897f11c1e87084384a4ccc4f48073c46bb01af01af60da6036f036fc1b9406f6037d01c401b1606c806e3037c81bfc0702070f81ba81bd63c751e3ba293c0a5411974ad981ad11ad48d6b435b21948194e0caa032b033e80cf00cf706a3833a878f8899e02660f1f41cdca83204eb839bd2fce34c202df21cd90bec04ba136d0c2678f738e01cd705161e2b82cfc78aacbda6598899e668f040143172149813961af0439b29c690a620a671e2e039b978ae0c2602082f1810c68163a1943217f92ba884d43373062e597b218d92c1ccb2e13b634c20737af088168ccbca117c096a5cdf332a08030e671e28a13a9e26c3a3c1e5e079007953c419e140f11c1ce6073178850754549c88ea839703afc0fc4a91502d007ee839f3c3f878f01e59e1ec39fc0e700711786f0d2e4697a1948194e0d3f5c673c33439901c480b40e392785484e40274813a8251e0f1b43c92e64d085c4a46785039de319acdbe15be80aa759a3bb8458b8f0540e64f086168ed3121ce40e86073f37a88200a11f111ee845c02360410870ba35d81c1e05e1210b0400447d2139014d405300533013a409d409cf1df7210240814089702260226c1c4e0e9b03ac03ad80ebc0ebe03a8a3aad1d1e8749458d0164876020eae43a22c4986e180e9742890142812ae04f1515ea884867d41d080bc2073e073b22c680b240e7e039c01cc87796071108ce2ec041cfe3bcf1ddea39cc756e8e2e077fa1e05210ab1260707adc301aec0eea46df837280a1404ec7787077807b703b2d6f8e3cde1cb6078a07c381f481fec079843d02ec05c7041e051dce8eea43b929e482b781dda0ecc076c03b103b1d1d94e32e763e3b734217046701d0c073107390ee610b380726072781d681e0c07be07cd03fac1fde07d843f623cad17963a9c1dcf0ea4c1dae85992c0506545d6c832a85b6c0d6b1d2e07f08ad201d08363231531dbe01c441cd4bb8a42388ee30508a0e4a5f133b220ead0d6b74b90738073d239d91cfe29f1473383999752686545d6c832a85d300d6b1d2e0e7b8200214e014e40e3b07b581f380b7005ba1d2207c6873b2100111f4bb2d444b811301134089b04830241c1c4e0e9b03ac03ad80ebc0ebe047f03aad1d1e8bcb02750685452220744423a219810cc2866243290329c195406b4069b81a80232e05b65d9703ab90b2810854999898694dc60e0f438421c250e148d76035e035ec1afc06fa070b81c401b8c0702070f81ba81bd60db203aa2a7254d502be505a523a5d0c70063a050b214e82d5075483a101c441cfc1a151cca0b8f41ce40e6a45e583a180e64ec860b32e7b20e242f891ccd0e7f039c0ec310b38072603ac03c181f340fef03ec2ec4c75603f2e734eba9c0328a19510ca40caa17d68fcb87338c54c0e640e76447d2ebe909c804e91d808ebf909048636085c08671d680e7a873981d080e22073e75713ae81d73a219c1ce60742039881c44734e8651432a2194819540d3e0665835ac3632209d02f0a1099d6f01cc475c88e5a431b07110739bab191b42826c14b6200f5f4f0e7303a101cc40e2239a74328a19510ca40caa069f0332c1ad61b19494d0adb1eef0e6642cc81784ad543a18755e8bcb039c01d080e620711073fbabd821082b59161685d232bb06520655034f8199684761cd4baba458f0e768d8c8ead873b4399c71c0915a1ce60e671d58ae69d342ae69a0e788adb40ef3a9f4275039d9163c0738039881d080e22073e073f86855d51c142913a4e6981cce0e731cd42e3c9d08a2c5c1cfcea5e15b63f2e0a240a1604558a7e052f439d9342a0e7203993a9295b1840083890ea100e220e7f0d8c839cc0e620e6703a1039a9750cba1b734f0738431921231ccd3a2a572581cf874c28b7a06030301c0c600632072d01d7816e60c5f07f321fa111f48fff02d50152042a08699434d2329c19540cca068d01a481ab405a0055d8168821e2856844852223c5f7ce8f41cfe0738038881681d2dc465d6cc423e91cf68e73039e215200b542c621cf3a34f90ca4068c034801a600d680abb0878a15a10b4405a104852319d125e0641161707c847ff8bf80154e8bbe46a72bf786a7c100111f4889a0227024181d6c0eae5d1987548278a57c827f415200b540b07434c21a650ca40ca7069f035a9355c6c640e843a1a438881cc47444399a1a54afaf1a570432042f839cc08008e67040b239fc0e70e69a1ccc8400447d2e8490898089a048303ad9cff41c456dcc6c6462a607421cfaa11c40b200731073f81c440e7039a602002e7fd1cec8432042f839cc1cce205a5c4239da08e88660433121948195406b403500465c4d541d520e6239f2736727ac73b739e94399039f80e240e7213d60e66847da12200912e7621cfc0e7273b92d7f50302325c1ad486b64653819580d220699035601a39ce04e761ce8cbfec223eb9cc132f0e8a499fabfec1b36899746bf83859363439995ff6111f44cba1c480802a6c64707a38591aec0d7f035d01b381b361051023e2e5dc47bc23e91ffe054802d501680157611b44878a15a1125e088f0585a17485f7ce671085c39a40388839cc0e700e76473fb9aa82a410f19cd30399c1cd4a36708010654504cad77858f0163050bc8f7203a901c800fb0284e1f5d3997458f03dc80ea407d86f830711039c0ae7473b4164971ac154872f6b98c47ff8568c0f3285e61ff7073a039a03ffc730ea28c0e830e875cc123ffc1cd484ea0e831f5b456f81cc81cd48712148a98d19bdf92938743a568c72ec7d6e23dc46660858448a0ca005c1039d39688317215691bb486ee46ef235d81af60d7e070b81c180e147e260e800e86047dae53472c4891672a9119c07390e5711cfc395944390e6683a403cac5cac3b1e72aa7e1235e4918644390e8a82cd0e66847da12281c54871942cd013a810e47e1272808a16039901c4823380e6a548a839e97282b6a308c308c207374168073bce4b51c9e075a0795a13a8727085900c66b937972a07ec8c610e4cd1656391f0fe11f9c08c30e47c0fe0b8f21c6c8f5783990e39c1ce438e603890467072460e6a4fc227e708c342cac6fe298c2073da100111f48fff10010b66d3fe61ffb42d0019810cc2866243290329c19540664066781a600d4406b406a5834280d280ade42d5016840b440c6744852231c44bc21f3452f262180acc0acb040b26bd5160e8c36057582ba80b7c895f0d442267cd81c1448668c08ab11a129f3908ec8660432901990199e225e58b738e142c801c481cd48e7a4275291588ce36a284c38df1c1ce438db51461f5b8743a39f9c68ce3505d140fcb47df22b699b7c37791afc070a3ecf07321c038e2e93eb68b7f03a00e2ec0e6818ee0c69039d91ccc859002c701ce81cf48712073dacfdc1cee873c45b332cc85e51902873321430684438664527814a8232ea4da0c668a1d02b6615eb035a235a91ad686b646b721948194e0caa032b032bc0cc00ceb1139a33fc19ee0d4706750333808ec88eb45d90275808a204611b5481d0071103890073b2e22cfadc1005095004aa0775a8e6c3c04e1cc7056387e1cf7062e46050302c0c0c23e547b5218b114be0e0f4b460a0a9b51214c014cc0e7a4737a39b95cde862104ab0843d0970aaaa15be1fa14f7ca3098650e8708435e01c08170e05440d7727f4512ac5fe66852071203a003ffc0e828e861851839d91794381c1c1581cd01cdc8e7a4613045e4650e91ee130d2383d0e108a661085235d80d7806f606e3037c82254b83f457f82b9c70860e774c4232908200a150835ac176c15f70e7b5c1501cf1706486a046550198808ec845118c58c0280ab48a861cef04014a5c02cfc1cee98ed02a106b58208492007cb439b91cf48e7b48bc8ca1d23dc11a64707a1c211aec06bc03780379c701262126fe00bca073721ce80e68381519b7873c873da4a3c3ece8e0f4384235d80d7806ba03780379c3108ae8a455f017c4b21c2c5c7000178207332d0886ffe34c86ff309db6ff318cd143a0dfec61481f5a16560b2f1fad0e6642860d0881cec8b2b1bf8a63346fe039ee165e39ea11f48fff0d9c08058400405a016cda7fed0cc086624329032a80cc80ccf066d819e819fc06b4034a0275815bcb7d24465816880b4221f344852319d0934061c3fef0400447d216881214a25e04638621858f8081642560a0cd5554da2c0e680e87474307d6d0ca0def2162edea20e740740039901c49a7c4de950ad837b842a936d982e00ded41ce4deba1eae87d8505f22c78162e07ec42f0b69e9bd381d006f4cb79745fd01cc84f2c39da162e20be1ced0e7202f08de440e74379c473f039b90e6407124067378f5bcba3d5d6d3c36dc0fb10e765bc2a2c780e64071213738e7a858b81668698e39da14d4311520a3062e435d235e91aec0d7b0705038697bfcc41044ec8caa0665834280d38069e0350035ac1ffe37665bb481d050ca007d407f901cc00f5c8f8b03fe01d841ffc375a1bb2a3f7d163408ba188a07f487ff81e210ca03c6a6ec6dd6246d0376150c30fff1bad87418d0a823e94226206002db2321d0d2c1784743c2c78342a84721d0eb6e207372dd496d3c36dc475f08fa43172dcd5146c0a5f0298014c414bcb71d028a028a812148c6745ad8dcfd0c0c23af498302c787ef410056e6e3739425504c186e701e021ffedc66163cd9520802b73111f70401447dadb846e5c889e044f8da5023d418b96e2c370a5b8e8dc6d181423af462da2c68163c0e1647f3a3f791afe08d6045d0366c23d418b91ffedbe21ffe073403a0a17004f2c8ebe14cc0e86038901cd00e7423af5b4a02c7831c28e7a4613022e98a8c23ed0c5cb70046050397818b68e0f53dca35d8145c8b920802b6f14254012a81c5e0f0e02070dab1b6bc2f5817ae07fa51d7a17f9163c36910e0d04015b71829b9145c36e6440f8205c103623af458f09e40725423ed122ea02f0d9d1fb30dd515876cb70a67053501cc81cfc0e726db70b1e0fd9071213dc9f678fada1cd1b52c18b96d8486ce46cf21b411aec06bc06bf836580dd00e0f036501c3814dc8c5a462da59e80c6c84f6061f011c023d423ed122e8a2e047da18b9122e845a04f721b891b8c8d76035e01b241c2e0d970384059e808f48c5a462da11c10c205726145e061013dc8c5b8fab8794c361c899a4013073a1b500e87856f9fdd8527814a972e419401cfcda761174921e0e240e721b4b8e768233049c83eb216307d742f280b3407326d1d0d9b46bf83858fb3c35ec1fb68709650f368c10198e6e97fe300487ff8276c0a14051204ab8d97517641dea4264232a819be86704673256cd0ce80cee034e035ac0ca40ca706578293c0ca206a203570345c6cd40ffb5b3682f1c3ed43ffc6ca6b1766ccf365e5b29a68546cc88b1e1b31228191b40b5c9140cd92817b60bda060d95d182f10e76873f039c9b2cc3de9163c8ebe1ffe074143a001ce80e68d93a342a16da41a6900d44cd213604adc89566c64856c07430d920743c56f01474d7320ca007321b1b21548417c8b1e058b89e5914d4053004e7863851cf487121744ac4980c4208da62753604073b22b7c0e24d7021d0c073203890d835342a2e9402002d83914d6210a473b23a1d2b78059a17f8289a96c28098a4cee825cc361c8816460d011584b5a85a10ae2232a80a3c0d6b18cf0cdf4ad9a57450ca4051e030616539b028e76839e2d7c90aa436041b02a29ac6bc4859a1d0f35e31d0f0a4f08cba56cc0d688d6b435b2677409908652065501958361c8ceb067d033dc19d417e74fb109d79af5039d940ee8b17058f03a1d1cf486504c350a6b073b23a1d5c708b17058f096a873d4194172b4d729133c051204ab8d725139e210a5744a3a1d2b782ff05009815d01cf6b5b616cc232a80ce21dea52d6a677417146c3a133429f718cf2456172b0e87876fa2cbc3b4c14d83598400e0ad80adf0399039996b528a6b02748273c0e8030a3458b8c28d6b64d6da3166b8da5d1292a1473d2804da7b4c01148aca10a4289056f06b5634f51d0f35764959202983a001cf16008b0a3458b8d3e90c480b1b058f84a856b2639ee0d800d96037c01bf8b6cc18b90d748d7a46bb035ec1c140e1a2dc9358e4801a53891c34906f2383356a1a6e2d3686aec0e6b5abc247050d748d7746bd21af91aec06bc06bd835f81b2c06e806e58367c1c3406e10828b5268a6d8d401a78423e90a2409570ef521321195415b34ae8a332c1ad606090b740c678a36217700bb40626062581a891a8c8d474352235290ca40ca7065501958195e0cdf067d0341c0d52066e033c033fc0d700ccb033a035ac0cf80cae1aa4a144812ae34e04bf50a5e8200239ad0998352444ab0256c102c883f1a9e8536c2e1015710e6d11c1435d235dd1af486be46bb01af01af60d7e06cb01ba01bd4070107050372c1b3e0e1a0370841446a4c0e6f587285b7439b418b911b4d3d21314b50448e0a15640d748d7a46bb035ec1b2c0e0a06cf841446a2409d70737a279d11b4045108f508fa47ff825c80e6c8b47048522d680a380b460633a2f780c8898aa05f505fe8a6d8d3fd12e40736498b16d28737ad3c109b016d2441f897b8743a19405fe0aff102c60e7b83281f338a70011e90c6c8519624b062e4a6d853882648159c482b036590d988d7606bd836fc1b940e07037501c1829c07b020a2445b246e611c162ef199511f70e6f439e29fad19be86724329019580d4406b406b783598699805be460b0313d185e450e6502861902d6066ec627c1d09a63468550afcccf869567d6e0d68919f665108fb43108148069588e0f438421c251aec06bc06bd81b381b7e0dca070b837c80dd404ec11728282911bc061102a226ed8308862c9a12a29ac0a6009cf02748d26d0ad834a242c92e29873b22b7c1cee8e6b439e22d18168ecab20802b42a42a90d0e46912347b429d029d80fa8879c47a32cfa52b780b1702c701ec10ab4b3301f2f08fa45d902f281e9687a14efa29f9c0a2409570ef5256cd19540a3b0665b0de83172d1c068bc8bd703fe23cf91e8e95bc1a14a2c5c0b1c8f820c5c8c0a0605818180b840ffe43d023d2918ac95bc1a14a383d1ed4858e06bb03f9d1b560dca4f0d345b09420d0a43d0cd1646852915a162e059002c701c481cf487320200a23ed0c5ca5aa428801e891e6e8f7b4ade03d790c420c5a4707a1c291aec0d7e035d036ac1b940dde13c32141126268a9f021489e042ad41005095204aa078d23b990ee88bca0ade0d0a51ddc8b1702c7056280a0898ff18b534271ced19db0fa5b41882c906855714c39c80e800e8668430592475d0e7e11460d0716000341a1ced0e87439a33f982c9068557104144812ae19dd11a12d0440990b392361d08fa54192a00c0a38090a44530cff413148cdf4338219c50ce486520653832a80cac067a067d83428198c615613ec09fa0278a613c473c1c480e64cfda15beba2e0802b3b3429d029d814ee081a040f0cf901f1ea5b719f381f2515b495160a2409576797059003e4a2b699b8cced515be33bb03ce2144812ae33cb458b816400b1c055a47cb23e5d1bb48ddb4377235d80d780d7b0364037c80e0c160545ffa307d5cb4884433b61f4b0cf088d09345284c845c50c29d19ce86744329032a80cc006540faaa5ad8d4621c191af60d870377021cd1b7c3e3966aa1cf266f233a359ab2154815be33ac458baea499d4839e9165e80b2115604764330a329c19f627c51cd7338642a90ce28442219db185187d2c67220f3a59bea144812ae19e1027d08d09099085be45c5338082d00621033fe254302db28e005ca846a20b200e774c420cdc439e495b41f568faa456d0c33d66decdc64b5ab0a746550674847d21ec91e74b0da4fd7099e19a88cd590e78b3734597a48199b68cdbc73d42d18168ecd2e0b2018c25aff1884447d223ed622a05f40d4624a4c1cf49aec0705a22ac157c06bc023b2379c0cc08652033202cfc0b440ac644852221cc724cd5039e42b6d9a94c5481cec85925ae730a3458b816480b20058e19a5129382d8b33d839e239ed60088b46665906b446b5a35b90ca40caa0657819800ca89346164cc86a65d432ac02db22c5c0e683290439904a4d0e240e87439d039ad665accb20c420dde49840c5a85e50e76859f82d1d98bc10412c745772080088fa46b5235ad1adc8ca70655032bc0cd00654066702429118c08e74ab921150088c205a11f488fb4842a986926660e0f4384235d80d780e17070f8cbc91ad486b646b72329c0cac0caf033c033a8199c04cc0485224b8122e8518197b2577117d40bf2039b24ac8111e13720c5cb27b431b22fd9975c18b918ce8640193da18d917ec06114d1d061118ff0400447d234f90d4086520655019440cc80ccf066d833bc0d200d5e035a035bc0cc4067104852319d147c1886040b2115012b608e74b2882629118c092f0ac1897b99638e6b85f386b451114896a4f7f0b46047da18b9167e0b471956039b9184c32874707a1c2126660d76035e0385c1be40e1f1957018d90c80114a44970245d08bc054415fd0a2f02f80c7f82890255c65408652066f833ac1a0e1aee44c52297917b412b231fd08fa43288199019b6067a035101ad012148c67451f056d92b6623ad140e8621833ba25ee0e220e67073da16385070194954f3034f92d10c372184c316e11f6862e43670385c0e209c2e168c0c6745f5830dc147419124d4c7d660c5c908b02ff2421517ce1a971c1f0fff64d90e7f039f0a77c0e8407310388b269831422e28314c2fbc0a9c15a60ca46b7a64b812840743a39dd0e788ada1022852e153a6c10e174e153a11f48b5a02d611478942023e91d0e8e774c420826c3336073c4a5c234f91a7e86a043290329c19540664033d01ad01ade0cfb0357032d864648b47048522d6864720629431422e280c1205be4633a2e78147c1912463211434643030bc310c09d70b4584349917a2d18170e8d92168ca6d6185c450e0d442ae864551a2a11d50d2a02b8902686170186018ce8c0f0b7d30b743512351d1a9486520655032bc0cc00ccb065730dc9108b0db82002217808620711039881d0853ce39de63f829ba0e84073c473ba81145f62199b0a5c2aaa429fa0d3e469fa1a810ca40ca706550336c0d680cbe03360198863ec11da0c5c89f344f72185035cc276a176489ce28d82379572cac310314c44b02db4400d1c2e8d7606d71fd887ff83b6d164c3fee0ec08b260e890fff18db8c7811af48d7b070d0c6e120061d06080288fb4317247042650047c482b036591b2e8d76035e036fc0df406d206e3037c86370854418df018d919160c8a18dda162108d808d6046d01041122e89da04f7213e1106e0af350bf062e463b031dc57f418b919160c8a162d31aa3eb731b308e0811f139d6c62e0d7496ab46bb02abc1b2c06f8023d2161818542bee0802b1840b55811f129b6105602f1036591b2e86cc455ba35d80d780d7b0545036fc0df40dff06e301ba808208a6e4236023ed0c5c85b018c3818d90c28226d08618b168200a154008208c2a2733062e43248323858b447050d7486be46bb035f81b2c06e20370811e911b409da061504f88a6d998e8a6d912a856d8fcf82500251c0948105143672367d1aec0d7b06cb01b881af406e018ac023d9085c11c10c6f8c54c0e220738073f81cc40e840e73073383a1d1cd48e7642c8a0be82360236846e289da04b709ee839e22b6c73b4100508f4847c42360c5211aec0d86037108a6443b410050d740dbf0208220d84f3c8dc6437221af01afe070806f98315d161c2bee08f488b61118a35d81b0c0e0f0200a23680c42159c423d2315d08b80af6043b210a80852058a428328df06fbc17853d94100511f688b6022e0245d0a420a6e437421ba91aec0d7b035d05a550d980410421491ba8f1606ce8200a14d00a6c10034a712385d1c34993746bb035ec08d80d960371035e80dc0279e082104004527814a8232e95b30af581ad11ad686b64329032a80cac0cd703448351c44ec25a8100781321131ea28a45b50c3a9105c095e107d8aaa8200220590960842602e40aaa847d228dc20168972052f2289834fa5a464482242a163e76520b1ca1a228d8c33a0a2419e104ab88d090b7c898a428e027d850060b8a10a9090a8cdd25458ce6088440c52862a460b018240b7c85d4030b066bc633c272c618005be42ea19cf820022db8181e0b8f0633a5eed131c8c2f0201097b9188818a90c5286180617016f9181e0c67435a235ad1adc86520655032bc0cc0065450d305c61004aa10c4c5416507d7415b05faa3009455f8a79833362aa9184c215485c6a073a600b0e76439a0399c0e74073c4a5c234f90d4086520655019901a54069803310c1095cb20e6a42750179860860e6644390168008028e7a42b88166029b63066422e022d860d68d7606d7044dc2dd4041051b8a39ed2cd885aa0230811a80b08861a1cdf08fa447da1b38122e892e204f040158250265d132c9137182ba35d80d740dab136c07f4808208986420f0176055bc36580df006fe023e241450948094706cfa8dc51af60dee262b08ba0fec236b91b648d7606bf01b381b34105108f918c255030e87432802f28606a98c2023b2c0d11cf48451027508429165e300a1cd530031ccd29d94c610a1a008ec88eb473d239ed08a204610597845e4184c1f6749998383d0e1087094385235d80d780d7b06bf036fc1c2e071006e301ba81b641fef07352c0280e6ca70953818299c5cde84f844ab0276913148621025c210f85a3a4a2839d0c0110aa42e3517f78e6692168e76873ba1cd05ffe8bca1d0f0e874328016680b40bfc21b5c86d846d9235d81af60d7e070b81c180e14104c22f518b3509d1f331cf52fc4455f8399c5faa0e76571e882f81cd4afd8518101cf15fc019c117eda8d882df41a250d148652065501a817be467040aac854a5c852fc5039a08a317ea4bec439e4bf190e788e8756bfabea95c960d3e4350239ed0ca40caa02a401a305b3a45e25f123a1e17963a1e0800af90073b2bee11296094e077d2be205552174745e30b9117c7c39dd41362fa7518102ec80e682f885f1f06a246a3a194819540d3e0665835ad030443905aee2d7d5ae5209b14f3082c40b6c997b432901a25055c100111f48fff0633a30b80c50860a05dfa2a68173c0b0b456b26bd5108e092f028f0448971e8e76873b2399c417e0e87473521680522239ea0b6010034c6b0e17851b88bf114bca026460507d645950fae831b22f985fdc329c34cc2b6d719c30b8633c231c3de48b57033024494583c2fb856bc139014d6053002750273c09d212890d7281c440e7c0e73073383a1d0e6407380733239fc0e620742073f039c81cd4af4a064d039e95eb214fd46ed0651432a232b90ca40caa065781ac01ad60d4a0a36018a90c52860a03042304830505be82ba02c9c1cce0e730743a32685e0a07380733239fc0e6207420735a84291cd4af260a7e88d5919540ccb0685035ac5d680e7742a1047ed1bb48ddb46bb01af00de00e1706f382af85d7e0b3f0ac30651432a232b90ca40caa06578337c1a0e06b00665835ac1a94146c0315230385e0e8abf02a1047ed46c40dda46eda16f91aec06bc025d0385c0e04098b575f825582e7439dd3108a79a085c07380200a39991cfe073103a1039ad42148e6a51ab232a819960d0a06b58bad01cee8542175a8bafc5dd41ad6176ea45ad0d748d7a420c1adb8200a37691bb68d76035e01bc01b160de7055f015850ac485a6020c04448200a18b90ab49ad6054f81041083404181760a35d81b5606f0070381304157c164246f3a1bd10d780d7b07058381817f685ce45f9a30a80c8c19e05d130de6059f8564847d218b917cc063643200319d14540a5e451d81690485417c4b9748df955308652032881a8828d82a9946078319d440c851e3b830b8b0b7d0e8a45930761871522c98398410055d2a8817040d838a95cd4858e08f70392d23f6ae98174b8719827520c084c38b9d8439cba2c99d41945195695eb43290195819be0cfa0d77219f0bf64ba0d0154b9b4200c1cd91cd68e7f0737a56f0737417c4b9dc100514cc04ea173404a3c2526857402a106b5823f6ae760439a103173ac47b4362410050820841a020c8b9bc4b5439ba3ece8c265725055c455d215408d2c38a90b20392a0d748d7a48bc835d81af610e65cc317510ac32e5e03b4a16387eb416400b181daa3eba20063f97059823f70a1a5085146c3b29146c4649202b42cd1f9c8597a61a82a120258d4621c191af606d835a709560fe9012e0aff42cb9427c12c40a2c1aa146bb01ae80d9c6abe33123bea112c24fe0800881642df28c09030c2f2d488c39fc3eb684ea039c039cc1cce20be1cd50b2e508d047117189f5b833201ad10304b8a45c588ef3078703c5d710439c81d0c07405b7504e4027501cf81ce60e67073f81ce0428e39aa1ce4040143172b6e9129604a80254812a81de40ef6078381e100f0c2dfa42ba0b1f95b528a1602840143014360bb20775a3bb90ee28f1a4265219401b5c8db246bb035f81b940e1706fd81c28599023075639050483c02b799192c0c9a0527814b014b61197543a093685a7c8f1a435a21e091dd68bb20329016500cc01ad747372dd345d90b6585b240771478d213290ca00dae46d9235d81afc0e1703850b7540f04a8821dfd062e42ca104596d98b6e01e34adc50cff8806134a286520331219900d680caa03500818077f428580a10050c0775a56280ee28c261183a2f2c0e1491b70995073e073f2d8f850d88ce0d5fc3fc90ca00bcb4fa5040056c88b661155c8556465502a58152e065406a3a04782002b1f958d2052c08720b5dc155c8556453f0205910960aef08e90b9e055dab8c82db216840b448a5e199606a04229050c1007a851d14b66b1a1436b5d60d12a8360d15040056c0214e014e40f6b03e7015510d12868a4329032a80cc806b40350081803e441cc96b9c16d90b58b1f60d448d474329032a81a7c0d6b4d55065448022122864d06b1918141ce16b5c1001155c8556453f014f8102c854c0b7d2d4a464b0194053be0e7f0cff86b181cce29b016a1869454030866246632331d0ca40caa032b032bc0cc80d5e035a01a801a2c0d6702db281800aac87ea4314a8b8c174e064218772d230733839fc5a84a9df0a6406b1846043a1e5a808a165a750e8751a2ad3a864b819300a540a5b572114c80743a286c1cce0e7f14e9867fc0c54ac804314a69450ae806624663232a80cac06a0068b016d9155c8638032102e38efd4189058a2073a15cea18b90b600bcb073f81c4831a28e7a47338b2010a580a4b050b0142021c80e6e4737ab26459ae852202900b3b459e684c0167a818d91c2e870c46bb01af01b5c06fc07078372c099489965183a316913d60966059ba282d11bea6c60c200be659dd062e42f88b3740c6c861016728c568317218800be22cdd031b2184059c62cc84707ab38438441bf11bf48d76035e01b381c3e8ca61c2e870c46bb01af01c140704265305b016672385d1aec06fc07078b3250c420b373ecf2cc146bb01bf01c1e2cc8030923078317216c0187c0621031b22cdc0c20316e0c5c86ba039e2b2ad18560c3e0310818d91cf68c6e02d501520170e2c6202db2155942320d3e42df21948173c06b4546508fb43090259c460e87084384a1c290d780d7b06bf01b201b8c06ea06d9027cd14dc918b42482c738317228bc145c2c8f031b230f858e286ce46bb0383d3e84385d1c348d7606bd8363c1b5c06e20707835e82316ac7303090259c460e977d09950e7a47338b1a563cc2d688da423e90cc810202bdf18cd023b2439011540aef42bd050c1cd51ad00803061035cd08fb4317228bc145c0636448ba1900125c46d20cc086624329032a80d6806a008cb9a718332233390ca40caf069f035b8232e16da11f4866043290199112fc18b9148e09be031b217c02ff4468436c415d00e242b9c15cea261c1cfe0e67039d0af445846852c050b014201cdc8e6f46130a51512fe04be16188ade90e78a882073da16504dc610854fe901c210be20a8b035e1088828b012c4513c099754d8a22f813e686e246e3a35d81af606da06dd813392f9cb061583e0e7b543a29b0857f816504dc61085438421af01be4ae9257f8a874126d0ae191cf68e6e50602165026661f6753718383d0e1087094385235d80d780d7b06bf01be81c2e071006e301c081c3e06ea06f5836c95f2ca6c056f28e7b42ca042151c1e870846bb01af00de00d8b06f3837c80e040abe059f817c40c220a8b0add22bf9158e84b445db0401447da18b9184c1fd8518c018d90c3c2bd315ea222f808bc0410448ba10a808500b5e162d096713e70a67052fa7be8200a23ed14b60a56073f8a6c01cf685940845898694dc610854707a1c210e12870a46bb01af01af60d7e036301b680dbc0dbf03780385c1b160dc606e78379c1be40e1f0375037ac1b642ba415bca39ad13940736536c29b514f828418024a04448b00210050c220b3f0c76810410852a4ce431a39aa17640bcb07352399c0a181a2234cf062e437d0385c2cca18da0e10930113e70c674af581ad10ca480620a9044120ca40caa033201ad00d4081821cd48bcb0733816c01cfe2874126d039ed1cdc85940fb3a636130d41d080800aad6452b0292c0a502b604287038dc1d36077807b703df80f800f7243dd23b2d1e6e856e02860826c53cc2b6142190217c40b4ac6c7bbc1005567e894b0254012a40e2c0e8b077903bd81e0e078603be23b191dcc8efb450b014200a182aac02b703bad0ee2a09b14f30309817962b1b02652abec1b64958a06bf01c29183cab7055ba0e76447d2ace1120c090753930e66450b014200a182b28471301d180e9c075003ac81d700e948ea7504d8a79856363aaa0e22073e039d0ac691c5c071c071f01ca80e348722504d8a7981c8eaa4608010e6a45e5839cc0e700e774733839fc1cd68e6e4737a826c53cc0c261494a25fc56100e7b55712afb8200a16500c420c57499d8456412ce07085471a10410d781a7c12d590888ca4a654441628d3e469fa1a810ca40ca7065501a301a540d1f02af015c455ce843e053d8a8100aa885d00b7d0400440b28535152e0b9f22f104005441052e11e768781548b1a154f9f0731073b295ac36320711039c29f18200223e95592844c044d02418120e0eb603a223a990ea288ea42b72a00839f01001556c8b7702de017a00bd205ea063301ca01f64876c43cf23efd0adc2a6442190217c53e6205a0e220e77439c0aab9555c2d1c168c090a54fa8c679556064014f8c15b94f8c399d553c13984c54337d550c19c61ccc8400554fa14e014e407c642b7068202aa439ad0e788ada104d839d94b6ca8ba435476620cc00cdf06ad81ac008ec88eb5545251b10bb82211112d829791454060e46fd04c8431522e3c09e06d1a0ca40caa033201ad00d408276080094b8469f234fd0d4086520653832a8197e0664068781a400d680cbe035701988338a0476543405eed08041a810d4302d1818cea9b5430b019040a9c2b5a33fe07e642002a9550ca406600cf8a23ad19948ca703488a958102c9a78407b0a7b41a30400465f819900d202a4b040b229ec087c203950691a8a847d215280ad28acf449b10278a5c234f91a7e86a05058a1948194e0caa035a019d8546c8b6e05ed0171822f0aa30134f05be45cf82e78168c0c6742d61af582a5010f840b423e933fe29b00a5c234f91a7e86a043290329c19540cbf0332035780d680d6f065f0347c0cc4068a023b223ad54128b6e08bc269e10a94043e022906a185408890a456702d18093008c60633a30e8322416f90a920554453da1f78cf405be853d02f682b0430580c128d920cc086624329032a80ea886b4035026a782d606448c2888ea85ed828a8268c1904125e2b5a1f7ea0450fcd0e664739810011cce0e7f03a1039d91cee8432042f820590ca286544329032a81a7c0ccb06b5a09d850d8e87875b01d780ec08ea654e40751869f21a810ca40caa033201988f7c41ac10d648d674329032a8195e066403500331c22c6a6da0ebca50a19346626148c044933c70400447d2337d0ce286724329032a80cac0664035003318363229b6423b211308b1c53202db418a50c509a6d05c5060e8d3d0401941c2890847d212081d6c19881d4d29a8470ba8c3470d418b9530698df435d235dd1af486be46bb01af01af60d7e06d701ba00df00e0a06e581c101b3e06e106f78132920a2298f429001488f60429b9531488fb45170406d1a2413b0140e8b9a05cd811e011b408ee2b7b040144cb236b91b5e86d846d9235d80d780d7b06bf01ae80d9c06f6036081b481be406ea06f581c181b3410510ace2166016540ae714b28a54512ce04b409af16958200a23ed0c5c85b0052f814880a420636448ba2d38116c2216424b2235c08208886020e015f90c78057045cd0a6e54a708d2cb4ac100511f6846a046b823bc122e8410424a02a3841f4184451da073e52530400447d2113011340eb603a223a990ea884744330219890ca40caa035a01a81354412c80be404ca46d7a1b610d780d7b0381037ac0e0c9e2e0e220e73073381cc41cfe074207332a45d1c2e933b4f17035d80b280e7646d7039ed0994896752130611148922cbc2fd011794d0329101ced059950910e665482826590994a8ff04b3839ed1cdca874141c02859448436c91afc070a062b2188451a439ee0802859408612188422b20e0f4385235d81afc0dbf06e5036c80994841a04b38104109d8042814170b17062da1c291afc0db204cb25fa01cec8592058d26dd8200a18b9132e8dae46d7a36c91aec06bc06bf01ae80e04070a020823159151c0c3e080705ce82002a281085c0432042f820590ca28ca6432a232ad0ca40ca70655019581a7c06990665835ac0d2c11971253015c43e5e211342b702b6c154c28ab4383235ec0db0070904cb2a2a80c220c56461582c2911963d9a23363eea0802897f0fe901041132e8a8e06d7a1af00e0428601f7528740d0aa8918200a36b91b5e8db246bb01af01afc06ba06e301c2808208c56445f177d9441073c8200267fc349c08eb423b2a1a111940664440b21948082c0d3e02aa216042db416a80a9005b6469f21a810ca40caa069501a600d14117842b888541173e155a149e052a02960296c232e95eb035a235b90ca40caf03300333811d6a83c08ed08c70ab9223a9088c0826102d233a14bd05f134d1045e092d0b1e02c80ece873b22c7816340591142621940200687f447efa386929c48d7b06bd18df93d609ec84f669ea250920fd653638fdf8743a9eb0ad545a9480049ec93d441664ad541860cc9c26c84cd451b02f5ca37b4314a263d171e8ad2080088fa4f79077ec485419810cc4865206550199108dc59444bdc10014f3095b30af58a0750ca40660067d0341c50148a5e422a0465d102c8d6a44bb0329c131498f4467f82778fabc100119fc06b408cb88d0914bc868446852329c19540cfb03310a02908a80472040b225d8131489de09fd04004473a1190102c895b04c5213f0278c10010cc88cca4665a1948194e0caa03300337c19f40cff032a033dc4fd697ec0d8726bb90ba20b9f04ad8205908c808e744ef050082642263d3ea084ae4f0b08fa451b825c82b78279844c7a2898144e0cdf43290199019ce0cef067f01ad0121484cc0633a2318136c86410a0305944c350c7b0c6d061218ad19001f5527c602db2168434d691c00329046d11a0e456a149e632a12ae05120d812306827a416c02e2c15c2117c27ce0b60270145fb015c112ce56ea1c1e870946bb035ec0d9c06ea3271133320a30d9646cda35d81afe0e17070b10c28c6fa1ae91aec0e0a31691297047ba11b02182430a0db88dba46bb01af01c2e070821850401420c8106808f489ee446d09da8ad9857acfa842c780b240b1a03892788831082368505442152b54870a46bf01b1043b417391516578217969afa4dba05e14ef90621469f0cae44bb832bc1a9416fa106c1042184c08ba11368c57846d2215873da4ccc1ccc9051106389ccc4e7e10c24707a1c210e128e16494ba35d80d780d7b06bf836fc0de006fa0703836a81b8c0de7038101ba81bd60d9b055f09d754dd839ea0b600e7a530d215c14ea805f10add21005083425be0c5c85f402ff29d3414dc864805bf0bf3847da18b90a320518031b2245d0c3c0c8f0add2235813540b9b02c4a5c6023d4385d0e188d76035e0383c0e080c5b462d27e49187e061e0820932993972385d1aec0e0f08428e7a88612383d0e10870946bb01af01af606f00388036a81bce0702070f81ba81bd60e7a42d8098694e3426fc0ae108fb431729c4114be0a470523018d9122e8c1f05f39274847da18b914dc8518028c8245d30b618da0c5c8c261381829b94e028a2f2cc908fb452f9784847da18b914dc8a2e051799d48200a18b94ddc8bf6030885c5917e406364545828bc169605ce4b8ca20dc4b7c17c42ff4584c48bc30982e8888ba10bd8297cb3ac283c0a140e6f50bd8e6e835d235e922b20d7606bd843987eb42f2c4d80a6c703b4a9af530d41005132c899744bf11988200a9b340bfc98b202fa05e3d323410420c5c8bf605f9018d915160b4b2e3326bb4d8b0b9a18b7133310638414417fe90f04d670fd643b52456535649aec4d5c1da6266620c7082889acd0d7490f006bb041042ff4637c2cc6929706cb24271060c45641ccc98df2b55119702db216848684465c331416da085c0711020029a340e700e7f039f01d081ce60e67073b256a81ccc8592042f810c8102c8651432a2194819540d3e0665835ad25341464a7f42b7c0e700e7f039f01d081ce60e670739039dd22b2266f0735299f1210a870a46bf036c88904100523dc1085438421c290d780d7e02a2018440e040db202e7244dc8cc4261c2b540e664286053f50ca286544329032a819d60d3e0665819d01ad624a642c7023981cf6933608f704ccc210a8e0f438421c251aec06bc06bd836ac1b7e0dca07038385c0e200dc606f9037f80e040deb131ba14a435e089cb026201cd90be4062e42ff2184417e40636463702e1c2bc0896b0ae40e6e8200a986d09b0099a1315818440a8816584af0215400820883a2e91062e42f602fd82c920e6b5069839b9184c261f445f02a28172e5fe633de99f4452f81480bbfc4f3039b445644bd08738038881cc41cfe073e03a1039cc1cce0e7e0739096a81cdca02c089e830983f6a8e77462da383d1aec06ce12fca11c4128c050c12fe210b83f0893824b6e0e7652f89f848200a39992b549051045d096acb8dc10050830679a4bc688fb448783dc93ddc8e0e46bf01b501bac460e1cfc25c047352637c1ce404014317280b0266c060045ffa42151c1e87084384a35d80d780d7b0367036981b7e0dca037b01be81c0e0e170364037181be40dfe038101ba81bd606110808096a81cdca5ab0208258e8f60439c8266c060045ffa42151c1e8d76070b89524735416480adc2368504d8296c401e1a0b1058816f914f469d619ee067e2b971901080309db073f25a382002803c31a804c84e10898f9240845640e64254112b4a261c0a140738038881cc41cfe073e03a1039cc1cce0e764735a6bc00a24095712c424359251295aa4665a10b8195489da49f885920c70a3999211615aa4217089d9195406740677034281ad61197052f295d5139e210a495922558300284250bd809a75069a21f8444a266a10fc88960b24218d456d815b87dd41d080e7007110398839a91cfe073e07398399c1cec87120735a13a840581336030022ffd1cee908542b70383d1aec0e17080801cd90e7889ca12a4a10b831be128912a40e6685cb964c850b0164849b414b85022834f9467c1a82494a847104a3028584a1007420388894dc1cd487123eb30987039c039fc35e02530039881cf927e4163811f6862e439f01c481cd68e7b48458948047028bff448587b290c680bf20f1da2188200a29a80a600a6604e7884292b780e6f4310831691c1e870a46bb035f81b5619e0436203778260084290cf2a21cd153e0a8a0ab5042e0fc22139009d40738038881cc41cd48e7f039f01d08262608fa526e210b849c0a4a54fc22842948ac8e7307338144812ae14fd4af5a19450ca88cab451b828ec0ca40caa032b033e81996067c04852275c114c13c61cec871204338569473349340475e39da149e052a08cba57ac0d688d6e4329032bc0cc00cce338b24a54733810014972a10a522b239cc0a2409570cf08884433b61f4b04c5213210b7c897305c508025136415c44af58115040b44cd80c008bff4842a383d1aec0e17080801cd911f6862e4389039ad3ddc95bc0485839bd3d9486343c77056c42fb0712073324704ad2c100111f4a39f11dc2154848f0090a4332233291996866643290329c1954065603300337c0cf0065406a3833a811d6a27351db8895d10562298131508fb431722cec0b3c0f574613210e8274a0108200a14e814ec07a842ad230981bbc930818b70400447d228ec48aa84540ced88d09144e051204ef8262912e608164328a32990ca899ff43290329c1954056c0330034d80cf006740475a1330125e0b4a426e22b6817d4169251ec213a4735c914c489a7d6e11f6862e450f014401e9c8c26260904005223a194844ae882b05c39aee8200223e90ca2066406678339c19de06900351035780d680d6f11dea10441056082a11eba11840932092f04638907c16fe242c45f50900915be39de137484dc51f5812e809988a5e4ad9816f90d0884c842e20329c0cec269e480e0a5e4ad981a111a1684c84b288329c195e05be433b01a840b8809a702db213300ad804dc45f508f8047fe87a047ada14591f2c144447ca23eb45f50900447c08ffe0ad815830e790e7e0200a8f610a60073a038901cc81cdc8e7b4737a4cec22b2167a4310810410e14a10f42a8035f8085247e6137484dc425d0133118740a2a35f3062e460503d6d35c6930218b7062e45eb01fc51ece8bfb431081c1942a2316a266c2ffe11d68661433123319194e0caa032b019d80d020d37068501a800ce40a5e44c5213212ca205be42e208efd413a863a11b626bb4515c8ce80c7428ae08008458440b232f908c48552475c39da08008454040b225cc108e098a4c7a2255d1cec68550c6c68550a3c14482b6ca3a64ad9812e83be88b8a0b7d15bc04ab8144813ae0a5e427926138342425c8146e8e6209980b9e136f0c26062da4c084f94100147188652032f0198019be0d07023b2262914bc89df04158458847d219900cf40cfe04852231829be89d64ced88c5d09dc262a266c7bba0b6c8b4623812379456d073c86bf86e686a381ac91bbc666c325c146c0c551d9442ed01770d8c435e9319e66360802907211f70401429d029d855b423e90b640b470959229382b720d482181ac283050303c5a541a880d688c120ca286544329032a81a0e0d360358035ac0c5486294607818290f74351c28d877aa0bb81b4b44b10fff0693834f8ce8410050a088a0a421604c1845d22168200219501a8e081644af85be864d23388265227a8503c29792bd60d0746852194819540664033119c58515014505a548c5933980bb30314a18a94648061603048319d0d688d6b4329032a80cc00654338b08fb452f8148418fe8b4f122f06644665a33390ca40caa065781ac01a8e0d6e0314a18a90c128c1617cc8a2e146e8bae442219cc1181016f9182c18aa1acea30e46578cc78f791e0786bb035ec1b5c0d7a0c6f899685e31fdc832802f2c62b4305818ce86160b7d0bb705d985be835928bd9195404a223850a37116ba8b400d6490d6065511c2847d21ac10d6486520655019901a1410d620f706180c5308fb42490444852f257ac1a14926e3eab0bb745af0bc60c01226f0c5d06ce122f06604663a1948195e06b406b3818a90c528c2f030c8319d181e691e0c548629460b01824185e06193a2b0caa1a8f06644665a1948195406b006a3a2c1820021ce00e220731073f81cf80e840e730733a2aa8315218a5182c06190b7d0400447d2113011360749474ba255c099095ac09e305d40b7d040043f4039180fcc0fca03e401df80ea80f76086b21991199686664329032a80cac0cdf0344819501a8e200f02642263d450a05be50ff1b2e820d09f3825d1811914708fa847d21990199e049c12150cca465381ae00c8846d216ac0b57228f06501d0f0a2f352b1dea114208a140b7ca1fe09611bd1080104004c71a256cd97489f01694a225063982669069c23e90b48091e0633a13410a3c266a1a8e200f3bd5051214bd0660066f8263d431c1322193c0c9b0c6d0a6e427c214084ed423e90a241dea44ab832a809908ccb0334835ac2b66a25e02d1090a847d21260093487ce11f484980247090a90ee1e0b832f01980bb6c23e91ffe09570289056f0444a847e1120a2ee8401e86a24352219480cac0cfa0354888ad0cf805ee463795cb847d277a93be8a20646550337d0ce095d1467701948194e0c6f04d3a19e819f6091a339b08fb4367036fc1b94091742761aa2866f833ac1a0e098a5069a26c852f423e9443e200f0ef5277d11954882211f486a246a3a194819540d070665907b839b256f0737c414447941b581b9619e5140f19ce401f06a246a3a35290ca40caa06578198019960cae338b0ccb083d15b3847d277a93c540caa0633a332c1a14051e39f10400433903458131e84c845d5020b8555c23e908ec99c50c5d9a69847d216c80b4405a10b1e090a90e608fa820022eec3b2821c650e4087700990898f45c7825780c5486b046b3219480cac0651068b1bcf847d2337d0ce08671433921948194e0caa032b01ad01a6e0d0a06b3018a90c528c0f0633a321814bc891f169505c805c71b4990d50263d436221be425e086450b7c99ce0d0d040050d2020590ca28cae4329032bc0d0c06b006a5015040c529b2d0b7d0689468b219480cac06a206b306c682df419c936a486560dd9a3598edcc24dc2d748674099086724da9219580ba80d660c53040044ad820b815568baa02df21a890ca40d5b0358018a90c70183a08008402021319bd9010040083988100142f88538053901f300f9c07d102aa21a250d1486520655019900d6806a01030073c8733a15f8200a23ed0b320c26045d0456418b68e0f4384238591aec06bc06bf81b380dec0dc606f90366c20a2047a42350236811ae0917457381041145c167d15f70742417f1a780aa9040045dd818a936a4098f46b3210980cac0d160aad0ca7033088eb8453214e86bd870982a4016a858347e7423b410010ca20698040b22328152e2c2a0a1820e21083084b40b6c9172109da83e90ca40cdf107fa6b1ccf8c1001410c08164cf8a458d0ca40661466321a88194e06561007834380ce4825e149e052a08cba56cc0d688d6b4329032a80d120d4741ff0b2e1cf70651432a2194819540d3e06b5882602db41ad00d40844e0d448d474329032a81a7c0d6b02db223e916ac0b572273115834910c5b457d21c210d7837ca139e1cda1cf48e77501a0e668328a32b90ca40caf066f81a241a94200f100e0263d0aac8baa0b7d0400447d219900d4406b410078465c0b6ca0ec048521690123e0c674643a0e68200223e908fc09370cada18e814bc95b30685280f0264410011a7c86a04329032a80ca206a2033881a28401e0aae506601321105c205a363282f612ae60d22aea347e08008660068f011d9105415820800867103450263d084c155a1c14870646bb035ec1c2e0709059710c282ca202c873f881dc39e4826c401e20b1105ba19914168821a413aa0a8435a229ec0ca40689155d0d3e435021948195406510345067a0155c8a7a0b7d0400504ea1ad11ad6865206550337c0d0c0689032a0825c40b423e9232e649a1a8e992e4655164d886d08fa8200223e9155c855642a601098131e84c64296017200b6c85be46a3a64b81954054146b590da8200219911996865206550337c0d12065406a382059401e0aae42ab21530084c80da0800a0540d8c8819440de20604332281b0665c10010d688d6b4329032a80d12065406a382059401e6eae40bc2060435a281706b5c29fc5574465c22bc16da0cc88ccb4329032a80d120d47100782ab933820a7f0b7d0400469f21a810ca40caa032881a880d14200f0557215593382054a02df229fc40b423e90ca286544329032a81a7c0ccb0abb05b6842385698417032a80d142aba35021a86247109e6096105be42e404c682cca02c82cd07dd1238286ba46bb0383cfb3c15c458344cd88cdc166900a478b5011c326828d88a5e4ae506a282cc0470455d42cac21849588373108eb423b221281056205a19be0689026421720557419800d1269421a7ca00d0d4111c13f090621062d262ccb2dc4cd880542ee8176c16fa0ca40caa032881988ffdc2568099085c409a30e874595816680e847fba11f48651432a219481954066006659fe18200211d911d688aa233d08cb13ff070646bd81b60ff7c35390d508652032b1b3388c31fd8847d257ac232e86b446b721948195e0660066706b811dfe876243c0a11d911d688c70453890a8f1606ba88cda1c191af606d804b3899784cba1005150c04b40fc50ab68ac6040185c38173912ac6bba0e0c8d7b037712908fe48e878b3a132d8fcc27e700e241fb1444b838980e8c074e03ae03afc2bd61197435a235b90ca40caf03300333835c08732238306004383235ec0e127d9e23821186039c07e800e22073103a1039fc2bd61197435a235b90ca40caf033003338d70462ec73d43c280f1215b32ee9184f13cd06ba4dcaa35d81c1e40aa3f000c5b4fbb21bb91af6070602e50600845b89ee840b2104420841005223e899744b30216c20842ffd0c008c5b462d218f081647d991aec0e170fbd21c250e148d7b06bf01c181bbc447a18b6904c0fbb257545ffc173055d47db8200c10053ecc8d760367041443ece870a470b244051afc0d7f06ef0366c879c184862dc37681c1e0aba42e60c5b84ab856f035dc899a02e2183482ba07d681ffe1d061ce67d622fd07c520e707d46173e05d113fd0400423b223ad08a867921cfe7d120800898f4264225d812b6205a19d6867643290329c0ca20664033099c58200223e93e6488970226022681c4e075803af01d81232e8b2f035a219480cc008ea03a227c4cad547cad085c1f2d1d0f06ba46bb112485979f148a7e8e6a8200a23ed3e2a889e022801224090c07614597818b90b6013360300242150e1086bc06f9037f823360611057d218f82d441d08f8947bf4842c45e48e0c465d2b6615eb035a235a91ad686b646b721948194e0caa032b032bc0cf0069906958351c19d40cce02b881c48f7d41c291afc0dde225507113def0e664ce28e6e8f69224b81cfc7bce12fe265a3de25322118e23ae165e133608ac823ed0c5c8bff4300242151c1e87084384a1c291aec06bc06bd835f80d9c0e1706f90369c0dd40dde08952470423060611048ba7b4d0c900b962c27100e0c5d08fa4485212301cfc1ebf0743a2cbc1ce4062e499b02ffd0c0090854707a35d81c0e0e17080804f1c31b418b918d406340f58a3a1d165e13360bf401801210a870a46bf03778172c2aea080288fb42d805dd01cd49e89453385321165e133605ffa180117e410854707a1c210e148d76035e035f80d9c0dbf0364037181be40dfe06ef0245d20a206110dcc078ec0b500b9605cb8276815fc8aba44f78106445fc79d809980e87447da2cbc266c0bff45f502fc8210a8e0f46bb01b38122e900a0f1d81e691e6c8972136d08fb4317226783bd48e874597845e4266c0bff4324042153cd00e0f48a689178f2603a1d165e1e3b0842a383d0e10870946bb01af01af60dbf06e30373c0dd409da0308829b9170e051a4ee51aee84b9056f0131489d602e3027f9173e16fa17e41dcf45ffa12e01c14870644c5235d81af605c60ef2a1c240b7c9e1f4ef082e7c33261faa187c0c5a4707a1c251aec0d7b06d5837280df407100383077c823364d76165e4cee1c2e8d760705119b835a235ad0ca40caa066f8351c3bd4898f4264238d909744a9a1c14870646bb035ec1b4c0dab06e501be80e2007090ef081fd116bc0b27062302378212a94dd4325226fcd2442568264436ac0df407103be50400447d21ac11ace86520657819440cc80cc70485211d911d68452233d0c67435a219481ab606b00307062a826422568ef842d7811bc5376080084c844c7a12b0097409733b85065403388351c0990895a3b31062e470b877803b9e18da165e421611f6862e4367036ac0db406de070b81c40122e899b031b22fc82ba809c6426121278175e192a17e41b9746bb038280bc42ffe0800840144ab012b013e48816445f020fc20846cec2df423e909021db84515029791a148caa0359018e0315476b014bc868446852329c195406ae033881ac80990862a44ab9da482890768d0ca40cdf06ad81ac00990862a44ad060e832881a880d680c674ecba35990cac06720264225681ce61b470b7d0629430b039ccc08c10011ffe1cba4da58730c3ae284a604a7838ac08081774466fa19c10ce2867243290329c19540656035a019700cec06aa0685035980c52862a43040319d190c0a5e428a016800bdc044009a50400447d273e5081408970226012081c4e0e8b074d83a7c0eb008070203023f809001cfb0e900752d0ca40d06035101ad01ade05be4ddd8263d0ba8097705d3012e80c5286b246550342839cc864442d6075483300337c1a0e06890358011d80990898f452f218a50c54874444ab0255c097005110515030ac0ba80c0e074ba16f91a8c8d4742d002bb8194e0caa075321a201ad60c674617030bc0c840eae474d216d911b4056c0e9086ea83a8c73dc47dc29283a228652066f81ac0131e8629431521750190c060802df2319d1a8e8caa1ad70fff0673834180d4405be4ddd8263d0ba80977025d018a513340a3f4358a3178194e065c033b01aa80b4005ee022009a6869f26cb0350439cce74c4ac048546e8d0b2c05300298814c80a4273c21ffe73aa37500917422d027cd08f494631b8d088f15bd1ce34ddd81c44ddb4319d147e0a2a14bd0400447d26d480b7c84c844c7a1a891a8c8d4744ab81948194e0caa033001ac00cdc067806b5818a50c54860802bc0319d08ec0c860320830bc3722843c043d0202c09b825ee16f40b7b072d01d7816e61b520d8c0132112ae6e46383a07420200223e9391c840a02260226c089c08070e22a1ac10d628d6643290329c0cac06a2035a035bc0cd80cfb0687034bc0ce40d1602642263d388c0af242e4016840b4005be42582319d0a808baa02ea02e9813cc85564525016c83224100111f49c434204010f010f608060405823fc388a86b04358a1ac91acc86520653832a80cac0cdb033d01a401a5406a2035a035bc0cd80cfb0340834381a5e0d0a034a01a800ce40d1602642263d388c05a102d00319d38988b6e05d50175012ee0ba602582275c38a885b2064382d580aac0a5e48d50150013be2bca1ffe05b6432222b5c14940ade44f322bbc555c16f9095c0a2b052f21478147425ee0c1462d60c54860a37dd1c0b0e1da194819be06b004c7a18a50ba86f320ca20664035101ad0080088fa42d10168412148c67451f0707d0d6286b246b32329c195406560340834280ce40a5e42642263d145684ae04ad86cb82df418a50c2c6f320f121774466fa19c10ce2867243290329c19540656035a01a041a140d660314a18a90c100c1737ab0400447d214e014e607d10405016e037dc86b04358a1ac91acc86520653832a80cac0664035a019b01a5e0d0a03390132109608c1705792123813be05a1377b0629431521820182e1bde02580132119be86704338a1948194e0caa035a01a041a146f5619ae866c466d21948194e0caa035a01a100d040c674643029790b4428ae0b90095e0555a109840b4400cdcc423e90c54860a03040305c0b4405be43512351d0ca40caa03400341c19960d6b3021090a4c068c67833926ecd0cac060806b3062a84c7a6d1d0ba8651219be86724329019580d680d660633a1858314c15282ab42b6c153c2aae0d9c9105373108fb43670406cd24423680b2c1a484283235d81b968d96035e035dc1b3c11c12ced05e2233706da036f1709835d235d81c1405e20c010400447d26d480990898f425606dbd0ca40d070358069b40c52862a42df218201a8c8d4746a52329c19540caf03340332c1ad60cae0633a2059190c064204250109014bc849c048f890a820023ffc0ca2068c034801a881aae081642df210980848097303010301c18be1a6d45f781ac5194e0cbe0687034bc36a885a0055d81501203e1fa215e485a2115d0cdf4339219480cac06a206b3069b42df4182812b4062a4d6084c88d98840082002198019be19b74d8e023ad08ec84c842df2212810560d4a440b232bc6574337d0ce48652032b019440cc80cc6317704c844c7a12b00978205a174e2aae0ca40caa0351019c40d6405be4d8d098f8d6206a08305018a90d608d674329032bc0ca2066435f106b00cdba1750314c2ce847d46c2d0ca406600358069b40b7c8d4746a5232a8195e6c361ffe616619960cae31770651033201a88317685be4663a69b5195e359e1154582235dc86520328819900d4418bb42df233193560594635ee23ea198e62ee0cc8107a035a035bc0c88319e0ee2074823890e6b42730e6a87ff986a84d984d2837821bc91aec0d7e07050386cac5c148831b45dc8337e1e660c5c8c0a030304f8873d262ec733434a80d3005710b090d7606bd837980de26b4a08a211da080291fb4215055a88c31000855f056284b589af820c846087eda5c8c0b305c4a1c348d7b06bd0470421ec444e2008351e0d4499fd1a8f0caa0359062a843308168862067282c88e768cff869450cc28cc64663a329c0cac0caf0357034581ace0aae4315218e0171c183a0cac19ca20a218df0af2a265d1b5e86d84d49a1af01af60dba03750135909bc29ba08d4282a1b5c06dc07050265d09ac9a700c6fa13391af48d7b1b6d109c0c6d0db6099d0b4b256916a5132f0dae46d7a35d80d7806da06dd0133826b417d015be18020bd005ea0ac10fff02f01a82847d216a816b419e922cd05c90b7d08fa423b223ad08a4092f12150401441b010e922d01042080099ff0d1188eb82db2652432f6865232291a6b0b6d0dae036e05b9826541808180c18a20b4405a132b7048e08b106110b9d1a60473f81d08232e8d6b46550351cc08c39fc0e841a5c4d0a99ff8d0a869450cc086624329032a80cc806b40350016d922bc1cf2349c05564d138aae8344a1a290ca40caa033201a80cce437282834100111f485be4351235191a8e8d4a43290329c19540caf033001a180d1206880665832b808ec88eb4c5d867c50adc0adb0ce182aad10960816454f21148118e242a1f3e0fa60b7d0400423b223ad082c084b102d0b7205b9816e816ec0b6e0398868683416685a232e86b4432901a24d064685115b61cf233f486520332068310d148d16465501958d00c670439e415b833fe19e84344a1a291a2c86520655019580cc806a00663199c8328a19510ca40caa066599f1833001a180d120476455722bbcce1c23ed0d9c16f033df0660069f199c8200a1ae80db406de02082266caea41148485410010adc64fa083426ae3378100608c8205a0db406de2cb319db33bb0dbf06e5013b02824139812ae594619be86724329019580ca20664066319c5848ba18d90c3c0b5e0c950ade0b6d19b2080106520d4509d709e306b046b3a1948195e065103320331c08ec97ba11d70400420b0541856d815242ab4286c14343b1e0a822aae085213060c12319e0adc6402145c045e13e7040043300335c19be047644c7a263910566676080086b446b5a35b90ca40caa06578198019ae0cdf032a0333808ec88eb44c7a2639105617ba027304b088b185b68358265fc359418a50c54861603040c67847ba4d8880dc16a815342c1a0c5c8bd605eb8bfe82f111a6835d235d81c14402a168c43420e2207310200264b832f285380539015510d12868a4329032a80d4005b645a382d18cadc399c32c805b642d002d1c168c195b432901a241ab606b00c9d016f917660aae42ab229ec174e194846272285c307410011a7c86a04329032a80ca2068a32830fff03208bef847d219900d6843622d1a1aea0d448d474329032a81a7c0d6b32970689434521948195406b40350016d9168c408e229816da0800854c05d3820590c528651432906b08c9d016f91766055645572153014f6205a14f40bb7155d105114dd0e174387235d81afe0d9603680414423d41eb914361d9211f486a246a3a194819540d3e0665835ac0b6c8b4705a310d8869f21a810ca40caa035101ac80b7c8bb3030c86298200a1068083204ca425f02768810c10010cc00689069f023ad0aa894b802db2212c22c68a9e46652329c344464110b2405911dbf07dc45930ece8c770e76841b17fd856d0fab8c438dca8200260d1201a899a443f010f80ce8984d4655025d88fd43ffc19be0d4e04c52263d095c177a0b24399a08028419041b0afe847d223ed167e0b47024b02429125c245e0d6898dd1ad70e76458d0e7b8200a21b8b8bc194819540cdf06a3863502df41c251af6634e1aec0dea0ae10bba2fdb0deb0ae1050c1ccd18ce1cef0d7a4b05900382d00e7a8527814a814b611974af581ad11adc8652065781980199c62ee1a7c86a04329032a80ca2066403310100111f484764475a229c11545eda182e12c21c1e45ee21d447060802862e42148213c2c8c84e2452385b8c4cdc5dac080292890c47a14c8193e100342fd0385d0e188e1a470da35d80d780d7b06bf01be00dfc0d8e06df035e81b6e164608c3045ad083205f22ef917e4431205fa0301818810c4125ef47354163873dc35d8707c111808c457be0e788ada1cef187e1cef17820763a28583c741ce00e788e66473381c441cfe0e73039f01cc40e840e6a4737260bc3084985c05a382e1c1ffe186643290337c1a9c165102ef04c8847d219640cc806a20485216f9088c0462054d812f04274255cbde42d7817e4471a0b7c85de4351219486a742898114c0a5e4473a13c513ee275e0cc28ca719f70cb70675833e810fe85120268a5f9d133489d7433a232a867bc1001102c8651432a2194819540cb70675819d0133418264c19060cc10fe851209a3091e11f508fa44ab8247843fc10010804095b022a060910ce08ca7033b06094201a5ef2087c5ef21ffe165104c521321302486520330033e81a9c08e742ef22e2813ce84fc04eba25ed19ec8ca70cdd06a205c385be84852319d14560a3e14bd040143172309818b68e0f46bb01b781c2e10100bfe845ad0852084f0b23240f8bfd41005083404192ff30a470c6d05b006130316d0e1086bc06e3037c81bfc09f3484702bf9145c16a2095c1322095c17e744c5227d84ebc45e48c3412b809e48b8a099114c8039f01ce00e788e66473381c441cfe0e730398839dd0e840e87456d02c9829708a1b069f234fd0d4086520653832a80ca20664067381a88197c066c033b019880ce2099a023b223ad08a217a5073525ed109cc05f21cd70b4708b10400447d21150114c08164231090a8200223e92f5c882b040b25e44bd6c5a1c2644100111f48816422c221281236091a04d31770821b046190d748d7746bd235d80d780d7b037c01bf81b1c0dbe06db038682020169c0bc3017c0bbe41c51164c397e08c408a6121508fb44cd85e18138c844a449d0242c14dc85f00a35062e4523900e829002918bc0414280a181d92122e89da022f04f8850309f2847da16c0133609c642e50112915fc890b0b51040044a71747850d0143076fc263d131485c60961045808ed04190821062e42d8047050d748d7a435f235d81af60d7e06cb037380dd006f8037f0367c1c340def08288400c2e9a0ae70ba8018d9148e17514b0705a882e50af78317218f80c782bde0c5c85f0031b2291c2e885cfe167e2bfa080084a604c50770847da22e814dc847a451710cf8537217280be416130a35172e0801818011c148e0b4383235d80d780d7b035d01bc01bce06ee2e490e17470d2386d1aec0d7b06bf037681bcc0d7a037902af8b21418b917ae0fb3456f8470517fc8e0a46bb06ba823d210a020842af8563c15e8563c21a8208418b90be205fe45f91287831722f5817ae0fdb43f0247ed15be06ee4a178bfe84cd84e18200a53882d9a0401447da18b90d7406ce070b8104120a211ba454501170219c0d97436621af01af60df2037505a1917e410810c6d0a46122f167423f70dda46bb0385c2006468a080291372d590a3e204f0bc60f2305fe44dd84d682ff22f9c31b420f90d848d7b06dd817c84d7c18b92d3885f20b5815e0822e02a28107c88f3455ba11080b0c44ba080294db0a7104cb52d828d7606cb01be00dfc11ba483ca367d09480d7b06bd037b8262a10420802862e435d01b381c2e04104828846e9151410ce06cba1af00e0404b602f9017390bfc8c272cc9047c447ba22d8867c10410d748d7a46bb035ec1b2c0d9f23750dae46d9246551aec0d7e025201ae80d9c0d9a2cc706ba46bd235d81af60e0a070d0400c9b1c36fc1b9404ec140f0fff1f9f0a4a051381405185e319e1aec36ba1aec372a08008827041309e7832906648b28968482ff217c0837417702df41e31164c1d8a0ff08b261dad0fa7459307668200a20ec083c27ce0c5c8c5b462d2184082144cfcb36c276827c437691bbc8d7606bf01ae80d9c0d9a08289663835d235e91aec0d7b06cb0367c20a223de2c9e18ba17e418da080288fb447ba11f111ac046c048ba11642084383d210e4a5e133613822ca40ab7473322c98251e3a1e0d68319e0a884a4e099085d1131506460647858886b5919784cba4131261036ca17ce0636432011438200a213c0852271e150c040142ad215890aa004180821109c2007049c451f0c678200a23ed0c5c85b0031a0323c0c8c06480b140584c2c4c891742d40276915ee88db0573a407058b42e5817365782080288fb42d80584c122e85a8057ba2bf915ce88bf423702c590aa0085702b8024fd0c008a6705cb89ef847da583815fc892602480a6e847da1244125629ba1af6386a0e6c89ca1cd7082f423b255d432c423ed15f6933715ef0e72073f15a58385235f8af841808180c060403d221ed11eb48f3f451b828380a2409fe4279233f90ca433ea1b64400211f486640667855c8485419450ca8865206550341c1ad656b60be805fe4383235ec0db040020b60060042e7215102b8418440be40c5b4ac405fe86c501b70111456e2233a1c1a080289c6442b04e1866fa19c10ca40ca7033d033ec13ae13ca0ca4341e187c18da19f40d5b060d84f488628d3e827a233e919f68652065381ad00d0856b615ce2bee12e40a372b6d0611054585ce84d5a2e5c4d74144812ae098a466fa19c50ca40caa035a03428232e297a19f68ca70ce10fff03a0a19401ce4071209a8108585e58e6a87ff8567c1e5c8bca0f230fff05e582f383ed423ed11ee847c446b811a8116c1156122f040146cb236691aec0d7e035d036c8223e899744bf9198880186008777218843c1450bc384c23ed0c5c8a1e02881307847d22d18168e12b208af0319d12148bee0322255c915ac89ba42c1157485ad10278653866184fd82ea861d42d6824e4261c1ce414e34274829a814d60530053305509111c088f0398839ad2ac48c97229515580a63a4c4c251e11a64a5c217f01a7c8652035a11d38200223e9268e13130743a52e114340d3e469fa1a810ca40ca70655019440cc806a2033b019c4102c890a421f0145096fc1cc42a5e84710a6d8469920ac13470989817f0299014b8469f239ad1d0e8652050d019900d68115e259d14fa464b832680a5811974743a1ad11ad68e664329032a80cc006540a7e8100111f6862e498984ccc251e108548d3211d911d68e0f4384217f017ee045106bb01af01c2e071006c581b481c3e14ff031b218780c948b5e048ba2cfc2294849642310222d0822205a183e0b3f18ff0400442f010c440b423e9262614b8469f21a850ca40caf07332531d1cd686640667833bc0d680d0b028604215168e0e0f4485235d816b40dca2489073129a90536082b1003846d14d984b9028dc27f431180a444f4e1bb4908723ef0c4602910282914dc851609d914c4435d235e91aec0d7b06cb0367c1c3411ba080184564298e8c9a1d0f0e87473322868a4f452d9192c0650029b0400d1c2e905606bb037681d0e8e66450d146282db22d68a0fc52841d0e908b0842a4ccc251e0e0f4384244a91aec06bc06d5836fc1b940e07070b81c401b8c0df206ff01c089e54189019340a1a293b0b262929146b46ed2377927ba0d7606bf01b381b3413cd4a30051dd16b40a3b02db234f90d4086a14329032a8195e0ccf06778343c0d200d5e035a035bc0d640d0b024e24b9414bc88c60633a31c80c54862842ed0c3b8a172507d12e6085e069f21a810ca40caa0351019c4131e85dc25ad112a4a3103999264813280a2f246e91be486bc1b2f0b260a2ca2238111e50ba286c14540a0f03999164c0401498b010411514144c156f070646bd81b3023740e66459304c5826da8a8f05c3850f116b4142e4a0fa25cc10bc0d3e435021948195406a20338816f90bb4263e0b6c938a469f22fb80ca4069015ad088e0447850b81ccc91ba4a0f21b311af61c1a080088fa45930507d1a7c86a04329032a80ca20cbf033201988102c890a421891ad88ad85b68992046e920ac0d9646cba35d80d7806c606d3036ac1b9406f60703837f8262c04004200a23e90c5c8410444b010441514045c055ba2a3c153e04c105c384e040c6c864009f02123027f2888e044790078200223e927148b5a04852332919968ca70655019e00d4c065406a3820590b7c897302fb01768202409ba45d5a39bd146c0c2b046d0506847da245d226642561bb48dde46bb035f80d9c0d9a09e781cc0237412831dbf11ac058b214190aa01306164c071208dd0e66839e239c82786888f09e322df89c0c18b90c6c86402295062e49cc2332919968cce4653832a8195e067806af81ae01a8e0d6e08cb8478d0b5205ac0633a31b80c6c861e0200a2df8170e05440308816f9156e84ba02fb01540202409ba4208213041cde8a36028224df909d888bb0517025b84f9c10050c5c9316020822a28156e8a8f054f82e1c0c221381031b2190027121374228708fa447da16a416b4090a42460245d0a484dfa0c5c863402f813298200a18b90b60063642d40187815fc864a441d02fd82e7435a91ad68ca7065501a441a8e11e515ad0401470521c191aec0d7b035d01bb8209a10420fe88b1f1fad05f20bfd0401423e223dd08b208d7082105b002a20184418b68e0f4384235d80d7806f606f9037f815ce05a815ef04014707a38591aec0d7f035d01b381b36105123df1159089e842151c1e8d76036704cfc20a24752080288fb444f0227c47b444fc70bc39ed0b1c399a119c1272124e22fe0e0c8d7b03849085836721b411aec0d7f070781c3886142ae90ab88550088e111d85f985fe8367245591aec046c20a504014828a12900d9c8d9f46bb035ec1b2c06f8037f035e81bdc131502082154089a41170226623da09c809cf0274813a814d40a6b053301c481cfc0e6a4739130086bf070a87a72309811740c5b427c21c210d78371a24288aff091b04a5508e21297085684a94254291f7082b046990bf80711073f81d080e6c8e6b439e23a1d0e620738039f039dd19340a1a05b392d585f70191113748ad6430b025cc2a741001111c0816425601341134e89b305ed0262d0bb416fa11f492cf444784b310ca40664204f05b1096621948959c23ed0c5c8d07059f84ac814bc85120737222e808f88d9646cba35d80d7806ce06c581b481be40e1f095a018d90c80114a449712ab830a0c7f833212af851d814788a54145052f432fc199e0cef035a1206848ba125911168a8a06150afe84ad05be8200a23ed15be129f25230e87458f8e7a884d837691bbc8d7606bf01ae80d9c0d9a21550e16484b90b6894484a201ccc85901cf50adf05430aba86ed237791aec0d7e070b81c288614251873344a08942418d9184e0b4b18ff0e6645930e8788f704215234c91fb0707a1c210bf80d76035e01b381b1606d2039f049cc39e42d3863fc39990e700711028601cc4936c32a83314399c1cfe0742073981cd91cd68e7742d88474d0d688d6a46b5a35b90ca40ca70655032bc1a0e0668032a0333816cc0400447d223ed167e0b470485224b8111e0a3b048ba2979093885120231039b9102c845e02088222c24b428ec14bc849c451501184118c0c674737a2fb80c420506425c09ba82f4817a82b54100511f6889e022801218244a0e8a4593016400ec2875648f7047ec210a8708435e015108db411f11b2e8d9a46cda1af01afc0d7f06f9037f81bbc0e16085681d85163e075648fd815108974100511f69208444f03abd0b18058e058d81d591d148761489e847c88f222c6c73dc23e9168c0b470633a24290a3c0bee04dd2127120240973119f0adf23330654102d0dde0ab9102a17f7040146ed237791aec0d7e035d01b381b341129229f0dde46bf01c28842c1a300d2006b4055d8319d17dc15aa0bec16fa23b639ee168c0c6745f7014781374901203222175061d416300b1c0e664743a39e922b2113d08e284018317242151c1e870846bb01af01c2e0e1f059f82d1818ce864008498636830f064a88a1114f88c304704763c342852f44228200c23e909320b5b0475a319d218a198220a2112920f311b3234d0d7e1b650df206ff112e88d208fa83772377d1af60d7f0383036cc890c11488b3418880bf0192a08008a730ae507e448ad8fbb8593912a8543841082d0816888a3c1bb91af60706233706520cc108ca102d0d7b0ddd04ea1cd505f10c010b2702a10aba825a0410864b81930633c23ed1b5c8db246bb035f80d9c0d9a08288245d11ac23de0802911f44cba25fc12cc104208028438021b0410847da18b90b600a1e050f82438121e094a14dd10f0081505fe8597915987ff81a281a9e055642aa22e2c5df41a251a2c8652032b01990198c458e12ae13ca080284104439a1ae91aec361a08e8847642840468847d211d911d6848e024c890a847d22d680b5844e60b58452a190e297a227e1aea1aec0e0f18b5040143672367d1aec0d7b06cb035e808f8845c08210d760d9d0b5705ab023e9168e0b4604852319d199c8caf1add0b4618cf113d0894a1b391aec0e0f210b0d9b46bf83858842c1ad0121485a418cf0401488fa216c0a882ade15be0a8a055ba44b90b0c2b9e0c5c85b02109063803210c6782a20aba847da23dd08f88469205f06520d310dae07051121841d0410830022e5c4cbc13a84cb42ae9172c180208028e0a4383235d81af606ba036701b300ddc442208028e17470d21c391aec0d7b06bf836581bb40d7a036802ae90820905121ef0d761c1505aa0878a40682db410051c1e870a470b235d81afc0d7f035d037781b364062107611f2080286cc0377023dd10b415720b542b3e0d748d7a46bb035ec1c1e0e1a209906ba46bd235d81af60e0f070d10c2847d21a250d1486520655019900d6806a0086b016d90b4405a1048522d6c633c23e9094204a212150690035a02b3d0b58319e11ac245e080288fb470521c191aec0d7b035d01b380d9842aa0ca41ad20cac359a127c2d7e212418ba080288fb470ba38690e1c8d7606bd835fc1b2c0d7a036810aa8200a23ed1c1e8e1646bb035fc0d7406ce06cd90aa862da31690c3c429a11ee847c420822358827418b90b980c1e031b2385d1aec0d9606ed023dd161e2ade1aec385e08d80550047ba40542ae435fc08d8404e0a480b5e127f0c1f18ff0c5b462d21878183c18da0c5c8c1f031f0afe8825862e8435821bc20841c082e7435d80d9c41460c22316e0af88afb463d05a8861382bf9169c0c7e048ba2918537429791476242a080288fb447ba11f111ac08b6022e0245d08208d9f46bd8d7a8200a23ed0b600d9646cba1b311aec06bc06bd81ae80d820df206ff01c1808208bff422e02a2815be05ca05cb82bf9107c892a0b510e17481b235d811ac0d9611ef08fb44a38129048bc116448bc2a2855bc40b8317438290e0c8d7606bd8385c0e120c5b462d2307c0c3c18da0b600dea02f88570860f82f9c18b68e0f46bb01b680dbc099b09c508fb470ba1c391aec0d7f06cb01b40814c22d848bc3169205606460c6d0c1e18b705ca18b70917445b047c85a3890a834c01ad0160c8b5618cf06521a7d05ca13e5088f12150adb0ad3060048080bff842d850682350917869f219483484104108f8883b15750d9a46bf0dde86cd88f7851b825c84dd418b917e405f00c6d051204ab89a784e5900982f90600851b825c826d420591214865446550ccb831721938193e18da0964265e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16199 20294 == pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| neg 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| neg 114) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16199 20294 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 23, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 15 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| neg 114)) (b8 : f 8 = false) (b32 : f 32 = true) (b46 : f 46 = true) (b48 : f 48 = true) (b49 : f 49 = true) (b61 : f 61 = true) (b72 : f 72 = false) (b92 : f 92 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b113 : f 113 = true) (b114 : f 114 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 93, 97, 99, 123, 144, 184, 193, 206, 227, 229] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| neg 114).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 184/2=92 by decide, show 184%2=0 by decide] at ek; simp [b92] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 229/2=114 by decide, show 229%2=1 by decide] at ek; simp [b114] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b61 b72 b92 b96 b103 b113 b114

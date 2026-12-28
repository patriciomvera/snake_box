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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 91818818592899) (leaf 109411004637315)))) (.fork (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 92919001325703) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716))) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136398098442)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 120295719893919480815894662) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436))))) (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 84023517546404981246148614))))) (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 48929945346069) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))))) (.fork (.fork (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615247) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 125736550106432867944038544) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126943852662114104741478532))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 100616656707719)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104984289417)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59927477723149)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130303739125925) (.fork (leaf 103915460010125) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 25841409253391))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384971431))) (.fork (leaf 131404458746027) (.fork (leaf 131404458746023) (leaf 131403384938639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 106114751783081) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 132504104607917)) (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 33538661834789) (.fork (leaf 29140480991253) (leaf 33538661720085)))))) (.fork (.fork (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702322573477))) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 1531963) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125908377247941))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 1630279))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 44535120453641) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 110514274869385))))) (.fork (.fork (.fork (leaf 114912455614601) (leaf 114912455598217)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 139035177109791426989342916)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028331806791) (leaf 44535523106831))) (.fork (leaf 61028331806735) (.fork (leaf 61028197556295) (leaf 100949364644900102929465414))))) (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (.fork (leaf 53331750412365) (leaf 53331750412361))) (.fork (leaf 53331750395977) (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)))))) (.fork (.fork (.fork (.fork (leaf 140243660158007591654981776) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 64327672045651))) (.fork (leaf 51132995624981) (.fork (leaf 64327672045637) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 64327672045589) (.fork (leaf 102762974708232082422267924) (leaf 134705007206611))) (.fork (leaf 121510330785941) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 118211661586583) (.fork (leaf 135804116164759) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 53332287348821) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 53332287332425) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 142662397308512430458568904) (leaf 142661511833270045606740120)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 138003542139035))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))) (.fork (.fork (leaf 68725987057693) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (.fork (leaf 70925010313305) (leaf 53332555800609)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 70925010280529) (leaf 53332287299617))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 6913040483) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15772442819) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 64328209031205))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807751488355205487820840) (leaf 108807456308923179341512744))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136904835899593)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630630956) (leaf 110016824881924623630434348)))))) (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 1957999) (leaf 69826438291535))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670))))) (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 149311710744885116767158446))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507191877809)))) (.fork (.fork (leaf 132507057660081) (.fork (leaf 132506789224625) (leaf 149916247450678124873580752))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149915694034844014924660912) (leaf 149916247450678124604948656))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 69826975162455) (leaf 69826975162423)))) (.fork (.fork (leaf 69826975031351) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833459)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816699) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727731888189) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537))) (.fork (leaf 141304358904001) (.fork (leaf 141304224751809) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141303956250817) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4325663) (.fork (leaf 4342047) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4309295))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4276533) (.fork (leaf 4210999) (leaf 4260151))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4227409)))) (.fork (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))) (.fork (leaf 4292959) (.fork (leaf 4227425) (leaf 4260193))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292961) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4260199) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489633)))) (.fork (.fork (leaf 4522401) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4407751)))) (.fork (.fork (leaf 4456903) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4424145) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4538839)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4456921) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152)))) (.fork (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976))) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 9664552976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851))))) (.fork (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459)))))) (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))))) (.fork (.fork (.fork (leaf 16107462768) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376))) (.fork (leaf 98967321215016) (.fork (leaf 11274772520) (leaf 12550733864)))))) (.fork (.fork (.fork (.fork (leaf 11274838056) (leaf 109962437656616)) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 116559507521576)))) (.fork (.fork (leaf 117659019165736) (.fork (leaf 11275034664) (leaf 14698217512))) (.fork (leaf 11275165736) (.fork (leaf 131952670539816) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 12550766636)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196))) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 15772074038)))) (.fork (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362828886))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362894422)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (.fork (leaf 113263388508236) (leaf 116561923440716))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 13691084876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 136353133035596)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686))))) (.fork (.fork (.fork (leaf 13825368142) (leaf 16309141582)) (.fork (leaf 136353267253326) (.fork (leaf 117661971955796) (leaf 14227824724)))) (.fork (.fork (leaf 14698578004) (.fork (leaf 14227955796) (leaf 15772319828))) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 15772336214)) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 16107044955) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16107069552) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8705438a182645316290b33488a6505224289e14c2d8c3c861d2d0ff1490a62cce38298b268785a50532ef11a108b2c477e21f070443827f42dd609eb05cd8746c14b60be71ce48279a4b93172d0ff14e7262cce08e706238261418ce36c89764c554c146536c98f3387f9c142e1ce705b38759c3dce0c6d1cb8825ac2ad61d6b0bb58294c3ca615530fa98782c116609530b99859b4100215f10ef887f343c5a15090ba487c443b8a1e890bd282724148a0a310bb385a0417a20c410e8882d2248931dc50bd2827242a8a0c310b188798c3ece177d061182c1411d215d891c4c32f4157a0ab496c4c30043be21791042882c24691215170b2682134186e0b5717788efc46842088704f5824545b61348984f887a6c2b361d9b04f585fac3fd614fb0bfd85eec2d0e36a1061b87e3416ae3bf1048a8ba424a130c010ef8888242f221f5704c682e343b1a0b570a8b830dc6f2209f09104c93c478131d8d0ef34b0262be2162d0f168798c2a120bc50bbe85764139229010e7487cc277e31fb519984afc612a6168099f8c5eec13a923f19540877f27be30c010add85eec2dd617eb057582e6c2b363ef199488f9425de317bb1b78c5fac150e34209d78c262c1096096b0eea8798c2efa0ab49a78c2df417d924f19db88779a71e3162d0f3185df4178a15d914808244c12ba15c29db8c2634171a16670f0b8579c66a2379112b8cd1c41801397185d18d0843e0e08870b75827ac3d0e1f870fe6858b43cc608131c9082d8a58e30bc305494d1c650a23e509238cb0c460e21e369438c542c2f49307195108300240e315f10664876b43ae21e631a30820ca5763314119488cf02476339b116584f6c62fd614da96d8c53ec2ff62e9092d8c92c42be139b185dd87eec3bd61feb05838736c612136b185288b3424d630a23047e82a4a556308010e72829d24563093f1da88777a59631e4d15484d2c63c2a08409258c30b4145a3c509458c2eec61631deb05838ecc27e630a5304194bcc62a6216809b98c77ac17752731855c8559a76630c7d04014acc63c9a3331850a857524663096904204f4c63d2609930f314d4c63be2175b0a6d85bac2fd60b9b0acd8c5043d1216b10f784e8c618023f110f4c87fa42cd208409618c300411c20b6104204e0c63be20ba3043685e143f0a17090f84854a42ec93bd190f08af4655020bfc99e8c7d3466a123d18fff82a2c3e560b5504aa874742fb929d1864585a2c14a60b530499858cc71a126d18f54829e275a30c0104208738445a30aeb0b758586a59a3097105b882214116138d18af882dc43ae20b890664854225ea315f10ad6826b467213b5184d68a94256a31e130bd24cd467f220aea91a8c5bac3e0e15a296a8c300417361f9b0b75877ac2d3615eb1f28c27c413a208409b28c5bac173526518f5685ab454a315f10f16858b478a315090f3185ccc3ea6176a9c28c58b43cc528519bc88ca4417363f918b7587c1c684137918ecd87fac2d0e342095c8c25ac6723150904968798a7b230c011f88876844b2309150f6a4e6463f6a15150f6a8ba44161a1e749748c2e8c10da24209348c238c14261e629548c24542ba932918ef887bc413e20cb11f404d24614a608ca9248c5d6c2a0e30909448c5704108130918401882463d3a1e989f88c2ae42d312f118aea8dc462d3a08029388c30042a0e0b070b75877ac15d60b9b04cd82eec44213911860087a1c2b0e0b870b75877ac3fd6169b0add857ac10b622118aea8210462823de09a08c5bac2a0d241185568c78456020b6c9808c30043e0e0a870b4385bac2fd61feb057585eec3b3623009ef0c770413e12de186008266c177639e18f788568413a931e1855687cd243c30aeb0af585bac3bd61f070ac38990255c30aeb0af585bac3bd62ce18f838561c50c124e18af88322c15160a530aa9824cc12d6082b16b082db456c30a2d061688d862a121dad0f314b5862be20c2905148542272c3084b04b587cd442c309ad0f314f9862d621e889730c30043be21507058385bac3bd60aeb05cd8266c554134618529825aa48c30b530b354e1862f921fac9430ca484174530618600877c43d0e158705c385bac3bd61feb0b4d857ac10b62aa096d0c30043be21f070b4385bac3fd60aeb05cd8766c554136a18ed18568c17862ca09550c7bc413e208410b588b90259430ba304ce85e0c16c61e870b7585a6c2b761ef10f8687b524e4316eb0f434ec86136208550f788d40413a93d218ff5826c472013521849285eb43f9139218fc187f8a52431da30ad182f0c2f060b629710c2e8c3f060be30bfa4e88674820ba29510c75843ec208409110c281c17393c218b7582e6c6281342186218768a484309f50efa8578c115930218f2185fd42e5a17e30f44858942ec93bc18bd28af063b8a150899e0c30043be21ef104f885ac42da209d114e0c7a2410821f9b1f60c77ac2bd52ec18600877c410da169b0f4d8266c2dd609eb0ef582bac183614fb0bfd82c1c10821ffd04e8854543f6a0a9d0f4e85fd42f82154904564b5063d0e2d810b7585ac45283169b0f784c5063be21e29049487a225c830cd10f444d9062a2a1ed49320cba0417453a418a8382c1c2dd61deb0f438321c68831da30ad187e0c50830bc305b14c10610da157b063e821d25f031f830f3e8768c3e0e16eb056d82f6c3b320a3896c0c77c43d0e0b870b7587fac2d36085b19404fa062da21e889740c568c75022681858982d8a750317830ed14aa06153a1da29940c7a242da209f09e40c78b42a112c818465825ac2c1a38818b568798a51030a530be54c206153a14f89040c7c442a113f018eda832d25e030803108087ff24e031da105824ec0615621e889580c5f2c14a6084a9180c210413e21dc10aea4d4062b3617eb0bdd4e4063b361ef09480c7b1429d215d89080c2e8c29fa2e01843e82d8a6c030a450f548796274031d3919004a80614fa08029900c7b1429d20ad89e00c5a042a1209531200c554c3a65380185d182e4c3f260b629000c29a43d31) (ReplayFast.packedGroup 6 0x21591a10492d63a7a15669c5ac7ffc7e6a174f0a9e8313a7e6b1fff0e9e85cf415bd27358ef887bc413e21eb1055885b445aa21e889a9ac30042d36159b0b7585fac15d614db1f8887a644c6b1fe911984e8d670020802951ac5ddc18460a0e911acfa14190d3c358ef882e8c2f0a08451e0c4e0d62be2162d0f168a6a45ea21e630a8485df4122629d50b5a85764141a25d496eac56b4790135d58f29830ca4bab1df90aae8570a53ab15ad04e44c7563c3214e71c72832e42aca1d6504328599450aa17110f888319c3ace28d50f498a94251ab23551e328e4647c522cb111d2827f42f960a5304b58e5c246ab08010af88f16472321e1711d2856142f961fcb04158294c3ca615530629824cc14560b73063985a042a120be104a28fda250ab0c671f4a831c476ca2cb116a08f164723209fd113288e942f961d670f0b8294c2b0a093304b58bd445cd13e9595f287a4c2b2609a51e988785c12d61d6b0b338294c2aa6083304a98df9410021df105d18e46473323e291a108b2c416e21d710f838221c13fa1efd062885bac13d61e8704238746c14b61f871ff282d8c17860a930bd687a243f9a2a5105a4828c43a220c410b404ff963f062fe58fe687f8a6fcb08010bd0831842d012be58af88e464474a17cb06158294c3ea616671e328759c12661f330fb9825ac3a1609851a10878b43e0e15090b75856b42a7624489c72c319c4ac928e585b28b504700120e58ad88cd927ecb14e90f6282fe26ecb162305128e5e276cb15bb1e108f7c266cb16230512854142eca0b4504dc4959648ca0aeb0af585bac3bd6169b0fcd8561c5762380119a88f19444cb15930f0b4f1963c2e16670ac28bc9248cb2da50b498214c16ca38010f438b5042dd615bb0f0b8599c2b0a28c491d2c2db42b5a3f0496d2cc2943c2e3a211a108e6647c521f0704438aa442dd609eb0ead87f6c2a761e070f438211c2c7614fb0bfd8281c54f130a584918564c2b0a37249792c59344a4937259d62856ec2f7637790b7585fac1736159b1b3c89496418a3dc50ad68771416da17cb0415830ac14a615530fa987ccc3ee61f0b042585eac12d61f6b05358742c139234e90bd2858c43cc614e305518228c15ba1dc29ee2cba147e0a1ce90bd085f2c10560a530aa9828ac18e61f191362c27745ad13ac595488a3142cce2499114c8bd14576214fb1c62c27ac3d3528c58b268cd14418b17110f888ba125e8b2d8512a28bc142cce164d19a2c30045a3208410a8a899143da925458583877ac13362bb10b33859345a3236d91322c7c543c3a27850ad68ba147e0a1ce90bd085f2c10560a530aa9828ac18e60bed056e87c624f0b0b6d151c85f2c2efa0a53042585ad25b0b17110f888ba142cce2bb117828266c7d0b1deb05834ba16100215f10b268fc142f96082b05298554c18a61fd30499828cc2d02150906308dac27e0b3b5105b64bc1649322bb116a085a6c3d3616eb04f582c6c2cb61d5b0a9d82dec3c0e17fb168c82004180215f105d1821042d220c410a8a827443daa1f150fca830643c3a303905b18204c41f2098919fc85c443e223c0099fcc20042be22a390ad6854242a661d330f298554c11e60b2b04a9878ac2d020bed0e7482df415ba29010aec875743ece16c50ea1856c4160920f98ef887a24732235209bbcc56ec2f7616eb0bf582e6c2b363e7904338aec470521fb69cbcc9ac42d1a0b05042a830627cf3164d05238d9e657621666933cc279c29ce2a799c3c87c4458f23c798bf68c0e258f30ba305b18204c54a1387985d188ce42a661d330b998794c2aa61f53047987eac11d61e2b0bb58f4c471e20cad04d68798c2ec60b6305e1830042fda1e1d048a8310c17da1ed5057482df410aa29010aec8210418321f670b62824145fb209b90ee885d14667317690e7c48ce618020ba3168c821042a2a1ed50f8a87e543c3a0c43181c82d8c10263239151cc976470a132398af8877c4195a15ad0a84826243d12092517ec4c0e617460963043e8ca625fb30c0105d1821b416c608ad05e185fd4152615c10b7e82e724bb3156b0eb58794c2aa60c4b0f158d3c42d6936d986008541c160e16eb0ef582bac1776364104204d36612fe1f8d0b5f4e36614fa0bfc946cc300413e21ef106688bd663d6208409bacc21b4122a0c430ed187c1c110e16eb04f582dec29f617fb0f3a822b43de92159860087c1c2d0e16eb0ff582bac17361d9b18a08fbc278b333511bc88d0843e0e16eb05cd8fe64628225709fccc30043be217910fc885bc277333f910f434ae663bce0b8d0b3348e662e6209c89eccc79243fa12d998583877ac190e34209cccc2e6c10b616eb0ff587c1c170e28609b4cc575413aa085513888dc4265331cfd05fe48a6617362d51164cc5bac13622940924cc30046282092905cd87e6c2dd61deb0b4d823ec17f615eb0bbd8d46410822d19842a896426a3309d11cc885bc2723309390f9c832e4157215650eb285994148e17e70ab38539c403122198bf582a1a7833172f160cc590c2ba224198ed1823e450330887180cc27ac2c752019928487fd45b12352906388f4a46d4234a918548f7c45a822cb104fe8311c3fce0a1705b38759c13ce1e1706338239c17ce1ee70ac9856143cda35689a74c5df4122615d90b5a82d0c39d20b949fb4c20042e22168104d4821643cb21cd90ade874645ad30add05f64d5a62be23e690f88899a414a609331e404f9a618da2e6993348294c735126698ef882e8c3c161fcd14d485e94148a17670ae8827c42d361e9b0b75827ac17361d1b052d853ec3f0e25a905b18204c54a217491d54496a612861fe29cd4c24cc7d5129a98ee282f1454a121a984a285e927d531fd30f9987dcc12d62c089d54c7a2416921d110a8a8550c2fe92ca98ad482fb269530c010ef887ed47e5231289854c785c3f1a15e69f94cec842b7617bb0b7585fac15d60b9b0acd8aa827a5316871e908b6826a53322911148e4a62cce084d0af34c4a63f6a21298b0a857527c5315bb0bdd85bac2fd6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2b0a8482fb416220a310eca827a42e4127438f5489ef2768717ad0a7e8b1c266870bed05ee828ac14a6172a9aa1c59142ca217a50f388c50e18f21ef90f5c4f90e18662e438f29877ca6c871ed30eb9857cc3fc20a45062c8f3f42b321eb904b98554c3de52843840085a0418a6095305298554c3da61d7304b985664590629831cc187f844b070a45062c4e60e2f1215f094c1c57c43d5217890ff04fa0e10020a010ed482544490608730f2982dcc69062c839b0089ef269070be113de4920e3ffe314d0a8c8226452060a530419857cc2e561e7105ee854743cf209f90f5c877a42de61e5305d94a40e145631038f0e82fb2420715090f31875146c0717c50bd24980e18020ba30b218768c3e0e16eb05ed87a1c420237fd1d68832843e422c4d17c08aff26ffb0c0105608330467f92bfd8f1282d8a67fb086d0b218768c110e09eb0b1d853ec2ff61cf917108fbf62fea174504564dbf617520898937ec2ea479fa2afd8a8c85be43d7122fd99e88b0c279fb0ba9053c85474113124fd913282f9c11ce09e70b338799c188e1fe70e738319c3dce0a170f0b856d42c9a23a50ec285f2c3f96082b05298794c2aa60c530499879cc145617d304d982dcc14660c730acc82dc43ae20c511a5e8559c4b7a37bd859c89ef614fa1d669ddec78b411a12bbd8400857c412a2165116dec5a041462150892dec20042be22ebd0ea085a04627a36bc975ecf0b4113136bd8400857c42d0208d10a90876242b12165910ee4d2f616c22c31057587bac2bd616eb04f5877ac11f60bfb0b8d85f6c2db61587108089cb4587a087d13ee4e4f6128e164d0fd34c4f6146216510a844f8f63be21d99161e858e4152215c90e8485d9410fa0ac4961ec2e8c3c4a2e00921ec20942c4a203c941ec2a14130a0936901ec7a247fbb15b905e8823e26fbb16050a7c49f763be2086d0ecc858e4153a0a910bfa87424115925dd840085ca478b929dd8ac2826143f6d21dd8f8c85464163a08689b6ec234416e126dd86608210275bb0ba304368c1c415d615eb05f585bac3bd617eb0b4d85cec117608fb05fd87e6c2b0e1f7b18a08e0046cba1e7510ae82d8c3c4a315d1706822b262bb0a9d0f7a4857617460be304f187bd26cbb0ba3043e82d8c3c4a245d1fce489763f9a17f49e2ec200416521519043b491763be215d10bb282bc42e8a3e609fcec5d94153a0a7d1c8682b12773b2e9d1c008200c2a0e1d07058385bac13d61deb0575821ec3cf60bbb124e4ba763d0e15870ec385bac3bd617eb0add859ec2bd60a7b124ec5f545099389d85d187af439be1fb5183885ff42a0e16eb05754ec7615e208a104204cc762faa1e34918ec2bd43c693d1d8ab0821025a3b0ba3063e82ff429fa3c28948ec2e8c2d7a1ebd0edf820fc77e21fb505dd8fa142ff9321d8ecc830e2443b0c0114728d9b418021df105d182bac17361e8704208c5045762151504e88b9843d36099b04f5877ac29f60abb1616853f460420b6290f6c58943d113eed92e68efc25ddb15bb0b7587a1c700228b09576c30047b2226ac9176c5f1479013ced8b1e8313a59db0bfd0eec82d6249db0bfd1c76c79f416c528ed8be08286c3bd61ddb053e87d626edb0ba31396829f4435a20f499b6c27442a2a17c10e7887b5414220b0d17484a5b618023b6514728da6460da366d8b7585a6c11f60bfb15d88cf043f3609290ef5857ac2ef6351904204c1b618020ba3057582e6c3d0e084118a08aec42a2a2e610f4d827ac140e0b69053e82e7417fa21ad8f21893327d5b09f10f7885b447cc126ad84208eab615d615eb0b75877ac2d361f9b15d84d2b62eb614db1a9885bac2fd60929057582e6c2b3638cc9396c2bac2bd616eb0ef58541c2b0e38011c6c4d4b63fb6153b04dc87812525b1fff0f9f4c4b62a4a1e45060287d0c3cc5362d8b7585d6a4c5b16eb0a9d4e8b610021e410b20879e2445b0a5304994f0b6629a242c9616c2ff410fa2ec09216c277417d9382d84c785934146d302d847f859342d6d3fcd8f2f85934166d37cd86008770417821cf895e6c2e8c3b4615a304218a1025b9b3f991b664d7362b7208f892e6c56ec2f7616eb0bf582bac1736159b1b66cc504719926cd8575857ac2dd61deb0b4d87e6c62821ef09a66cf934174524cd8a7e82d8a719b0c010ef887bc413e216b104d887a2419a208409da6c7c1c78423d2899a6c76641071234d94a687b542cce164d1f148785a729b096b0f314a536122a392898a6c226418ba15189f26c2c4c3e26088c9b26c75ac7a61264d8f4c89904443214da9926c79f416c608131c284b13618021f210650878e2709b16151426c300415aa0a35042a823041081378d93908e0024f1b09c90be28798a571b0c010ef882e8c10da09630f8982c4c1126228d1c868b2343d1208ad0adc87bd43b621e75138085a32451b169d0ece883d2591b0c010ef8821b4721a1e89045687bd42fea1e750fe882ec42d1a08550f50821d43f9208030f3287a743ef1390d8ef88b8342fea1649042485d925c1b1df10624875242ec93a0d8ef58561a541b0b670a9c8759a441b1f4105b88d75411a5340d8ef8877d47b321ef49406c539c2fce34b49006c2a1c2fd621f497fac280c2c0609030497825bc2b5e1fcf0f6285c14148a17f9053c8a7d62fe60a530af9487d629b620009f7ac57c412661f3314ea8542275eb0c5304a98294c2aa61e0b0eb58dad269eb097d05fe82c1c3bd608db1000483d610da080305ce8245410e927758621829f43b46223505fe48dd62a3609db0a8888ed26aeb37310583495d6180216390b50830e262eb1fb304398294c3ca60af30ef98e9d63d720a78953ac294c3c1532758be182d8a44eb15f30ed58760c12f134759a3085f2a48eb09790af9877cc14a61e5304b58242c6d6937b58f3a877d24f6b14e90f628b6d2576b0c430e8a82e72476b1d590f4e85d625b6b0a450f5485464736b1fb306398294c2aa6096b0a858dad67a6217a4935ac77cc3ca60872955ac7ffc182e08530a738291c696b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21ab18a64cfae7bd615f091f5c78cc77453deb84998af046bd7096b0fb58244c3cc529eb863b8225c48e121eb8eb382ce42acd2eeb8fff8ab0a6dd71cd9052c49bae10f60a7b0b7585fac2a0e1d871d1a4b3ae144a0b629a75ca7747f660cce9c75c2e8c2a060b03047c483ae2bce3ba30b334bdae2a9608cb063a8243276d716eb0ef5859ec18f6296a9eb5c314416e12d6b86008efc415420ad49cb5cb0c44001296b8bea828d262d71d690fac485ae198208309f35c76fc713a08cd148e499ae2b0e1deb0af58c1c45bc239109e35c90043c552c6b85158dfcc3c55246b8aa9829ac1545286b8b3085a0260d724610539481ae189a16e69fd5cffcc62960c330b19878cc3ca60b530fa982eac2d161e6b0baa82a8c11c6171d05c1486ae16a60a729f55cc5047ec634f50f4c87d6c11b6392b04f5877ac2bb60abb1255c2d6417b217649455c2ac42a0930ab8bad8276c2a0e1e9905ac8872c7ec60b990af5877ac2db53d2b939082d8a5a5716db05cc4d4ae3a5a25a89295cd2b43d31392b8bad87d6c2dd609eb056d8576c17320b589315c25f43f6a08029515c22f4157a08349115c7ffc107a282a9615c57c4155a15ad19798b34250570c9d05f64c0ae2be20b710eb8829446f971f490a8449f2e180216c115e5c2b8445a2084091e5c20047fe6388b0eb84d72e16da32531de98294c4a2531cb9d6582db24397175b04ed8b3b4153136cb85018580c11453acb8516830b476a532cb85c48234245970c4305ce4f32e41961fe7050b8f4c43ad615530f158c40a41971fe7050b89d2c6a163ff293a5cd42c6296083305198294c2aa6093304b5820ac16da2f5104f34c52e5c96214b85aa8f22c2ea92e4b864582a2c14a615530499820ac4e65224b8a9d82c12789708010af882fb41456162b0f15854ac14a61e530aa987d4c10660b0b06458222c3a66175305b8875c4774631f305da876d470e61d550e9085a042f2a0a511545c78c42a11328b8fcf8597c17d93c8b840082dc43ae20b411c45c74842d01288b8a76873b415da16ed0bb68319c56163a0b16854ac2e7a62096b05298322c4c152d0b92858d42e3b6a09e69285cafcc14a60933130582a2c2d16155305a98c02a4c17307304f34e82e176a3ff311798882e19160a8b0b458294c2aa60b5304998c02e1056163313994ffce18a609531bf9c294c2aa61d3318f94afce10660b0b064582dc42eaa1f751c39497ce3be20b9b10f68fbca63e708330be589cca7de70c01057582b6c17b608410ecc895d265e70a510a8448bce10020bb517c94b3ce15821d589a79c9ecc180124f3849885a0271e70adb05ed8cd3261e73b731bb9483ce3fb6153b04dc824126ee70b390f548c53276e71fb305398294c16a60c530499858cc68e525738f4482d8c178617ad0549485ce2f6a0b6c9f39ca6cc10012e738529828aa6ce71eb9063c499ce10d61e6b052987d4c18a609330f198d1ce16e22bbd0eb84e1ce10020b41060a4c1ce3b6a0c9505aa4fece3b0a15850f1b4dece182a1d5493d9c328418313bb386418798a57670bb510094cece2e8a0bd10e7c4f6ce100208330f5987ecc16e229b38f8c85c643a8237329f59c200412d61d6b0bb58294c2aa61f53041987acc3f6609530b9982dc43ae21f190b8c87504577a3733859c821a24e6738d105b64ecce10d63fd305354ccce19460aa31e99c2d0c11061e629a99c7bc451b23b009c99c2ab42b2a160c9899c2e8c2d7a1ebd0bfe4b8ce147a2cb09b19c2bac2dd6150715004a8ce2c5a21609919c311c44670c6704008ba4c67a608e50a728255419160a8b1fe9c294c2aa6082b05b68ef4e3c5a162d1da94cf4e3cce24d305b6820b43c5a162d1da98294c19161dab04358ae4c17da1cdd0baa82d543bca1e5d112985c8c3d0a0b829269c20042f96082b05298554c18a60a8b18294dd4e3ffe0c130fbe4ed4e2be2093304b588d8246a7362d05754f54e14561e2b05298554c2f961d6b1d294c54e19160a8b1f29c294c2aa6096b04158e94e16da2a538b168e20264a7265105b64894e100209950f2e85a0448a70ca306298294c10d5305395c982fb439ba2f9385aa85d54132a1de50b404ae4e2bca1edd0baa48e4e628217649ec9c7a1c170e16eb0ff585a6c10b6314105784864e175e1d85049b4ba4e2be20a2b0f158294c2aa617cb0e99875ac59270b6d0f16858b446c138938be5820ac14a615530515829ac17da1cdd06618328a56270c0105608330415320be90adc8c2024a27080104198322c2f961d7104aa88e9416da1d211c6885e542a661e5304454f04e48260a4d062687eda482709df0b2685cda50272ee30b734c04e2d8237fc9009c56d43abd3fe39e11854ea5fc7080112c18d8042b3217e105f0825cc6c8615530b748afc24bc71fff0fd985cac2a321f1905d482f725dc70a4d0b334db8e18020cc10b6085fd255c715f10ef887f343c5a0b490a848938e2e921e889c71c25ac6ec61d6a9871c5b9c2b1a1de69fb1c30042ec23d1c9bb1c294c2aa61fb30f158958c17d923638643877ac72c52d638b75855ec10e925638aee8dbf272c71d7b043a4a58e130a166698b1cb98c3dcd21638af58f98e741a38009731c20b42bcd36638f9282a943b4a2a639e988ebd412d6176b052987d4c106617331dd14a18e2f96082b05298554c18a6093305198ee8e100215f105b8875c43ca2155116de4d68e3d06086892d1c7c1c77a139a395708c1c253470c0105d1832843e422c4d051c8789471da1d989551ceb74180232291f11829943f263801057e87a1c130e15870ec385bac13d61deb0bf5823ec17f6171b0bed857ac3db62c4d16188eb4419820a7d13ee4f88e49fa0923117e8980c604628231bde8559a44470b8d0ef34f08e2dd61f069611c2c4414623ef49211c279c2b6a1ee69411cbf0c3dcd3023941e878dc2d0a0b8e97e1c239c13ce16670f338311c3fce1ce705f38319c142e15670bb38fa0c508627430f16878743ffe2cc305298ab0e3f66172b18a682f7411312cc38af88334c1266) (ReplayFast.packedGroup 6 0xc870b75877ac3ab6153b057d8211c160e29f71d988dd625d1f1f4d1dcc4da3e3d0e268f8b758541c76612a8f84b5875ac14a615530fd9878ac55ee1f19044c85b1c15d22ca89f87c541c160e16eb0ef58596c3ab6153b057d8211c190e30f704bf85eb43c9a16230bd88d4846eca0a930fec8892a741f15a9044c4a83e3ab60afb04238a7da781f08010af8821ac3cd60a530fa98314c12661e330a8482dc43ae23bf785288bcc257ef1e6304b58294c3b56086b05c182a8a4bef08990ad4887da53ef17ad0bd88dd9243ef0801044c87c6413520ae90e748a1da55ef09530639878ac113215a9119b4d3de17461e87107b8f9dc16c530f78fa68d08241ef1df105d182e6c3ab60adb05ed87a1c108e1e890ecc82d8c29fa25750b1c8286417921f5d05494f9de29fa3d3b0b758541c147a1ffc953bc2004180216a904d4853e42d0217d10fe08210250ef3b9b05f64c1de2be20c0911db855142f4a150b0aa9829ac676f08e3055148ede4d6e17a504858542c3ca6155305d5831cc14d60899055187aa4496d26b785228e2dc14a61fb30ed5821ac11320aa3125bc56a4170538b78629828ac12d61e631e9b859ac16a60a73044c856a439ce23379e2d82fb27a6f0ca305a18739c62052537840087ffc574e3a5b1c338c75c16521f290ea3824044bba1fb30439831cc14e60a530f298554c16a6096b04e982dcc1556150b0b358328c154608830f318584c2f4a0945041682ef410220a5898ebc20042be233e7054087a4413220a090f238745c3b2e1f97046b87804160217f104048ef9c412e3a5705298582c1456096b0fb582fb477761f1904ae87ba42cba0ae90651829ac2aa6150b16738244c135a09569d2bc20cc3f661e0b0645821ac16e208990f8c85e9419460aa3048b85aa43d5208e90622855143a86095d0b8187a5c17da162b0f15820b42eea1e530aa98595c11161d6b0f3185d0c3e860a130bab8565c16da15b104da8c25c55760c56984bcf79c3be120978a928c45c14a61fb3043587c6419460aa304ae8584c1106351785f68798c3c5615530eb54c45e3ffe1e730b05828ac17da3bbb0f8c825743dd20ae90651856643f8a0c6b0bd18794c13a60b730555820b4177a08110b2c4ef9e2f96269b04154cf9e39ce32e691f3c86a42a113de79c5d82d3410ca0c6505328309443cd31e78fff8ab9a43cf22bb0f4482b4439f20af11d73ce3142c752ae78f8885ed265cf38e71ddd8311c5b752ce78f3187f142a8a17a49c73c20042be2295b05f6822643e320a2b0b15878ac3d520a530f298554c1066086b05d9823cc3ad60ca305518220c11ea1e6305b88584c18261f43189d827842bc21d0104ec877a270cf15ed0ef68569c17ae1ced14ad88c6c11321ea9189d4ae9e6e0e0a170400857c45c4e0a8104c88764417221e011a23821ac18d6166b05298794c16a60a2b04b587dac13661df30b8587d2c14e6168b044c87c64588e14f5044e830b4105a0bed04348798c102a155d04ae859742cf20b550a92829b412252e278400857c4708e088104f0877842c021d010ff88d11c10d60c6b0535859ac14a61e530aa982d4c3b660af304258552c1456096b0fb5826cc3be60c0b0b8587d2c2a16094b0415829cc2d1608990f8c8b11c185a082d0f318991c2eda155d04ae87ba42cba08690f5c8951c14da1e130b5682d542f4a2ab1040a87ee429e925478fff82db412261eb50a9285ed42cf21f750eaa4991e17da0ba90ea285e94178a15c50ef44b11e150635a29a23c2a8c15062efa9c23ce81c770e0a530fd9821ac3e320ca304ae899ea770f0c530499828ac12d608010af8828b4185a15090f3185f147e0e0c6b0535859ac3ca6155305a98302c2a160a730bd2822643e321d4505d48c21e3b522e9b05f64fc1e19460b43133d4dc1e191e25dd0fd9821cc18e60a7305298794c2aa60b5304b58302c2a16166b065182a8c11061e831abd4e81e100215f104728739418be150104768bbec10d60c6b0535859ac14a61e530aa982d4c1266096b04d987d2c2a160a73044c821a43d0614f505c487ee4185a37ba977dc328c154608830f418bdec10d208990fd9821cc18e60a530f298554c12d60c0b0a858d5ea5ef71eb304d9856cc14a61e530aa9825ac12160a0b1abdc798c2c2617a505168751262f7089d0bd48f9ee3aaa0b210b404d9ee7002233a933dc57c415460a83044187a0c145a0bed0515878ac14a6155304058782c3a661d6b10814deee2a1236030f314eeee14e639bb05a98220c2cd60aa296ddc7c6478b6095d12294e6ee3f660a73052982d4c12d6166b0f3182d0c19453abb854a82d5255771db50bca8755245770b9b1a0888cea59771df105cd8ec04449538bb8ad882d3444960b050b75874ec2d3609eb0f7585e6c60e22dcc919dc28f476613d3b856d82f6c6439353b857585bac2a0e0a3d04014c4ee100215f114ad822643e3209a91f6d8294c3c16086b1b658328c15460bed0441858ac3c56152b0f298554c3ea608b30e99875ac2ea61e630b408584c14261521049085e9413921f890a844fb6e10021fff06298262c10960a2b0f5585a0417da0b210490873a414061e030fd18db2c3efa0c6b0f2985f4c2e161f4b12ad820b43baa08151f80822fa4ab714f5051685d4252b71fb305398294c16a60a2b0b358db2c17d93a5b8541856a464b70aa318358226278b7319b04004b16e100208330fd98f6cc4e361d7105b88226417da15210ea08ee6e2a5616810fa985d4a47371fb305398294c16a60c531ccdc24cc2c663ba298cdc22643e3209a9174dc27a42d01369b8f2e875524d370a530aa9828ac18e60a6b05f68ac6c3e31349b9235820aa49370a8305518a26e10d61e6b052987d4c18a6093311f549c6e10d63db3158dc25741945331b8ae6857c246373a1b0529820cc10d636cb05f6878ac2a5615530fa98d86a5c371fff19a14d86e3a6617531dd14e86e18a6093305158ee8c17da1e331b6587d4c3cd5381b8aa88883250372eeb05298314c12660a2b1dd182fb42c66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa530aa985f2c94431d6b3910c2db42be216ad0f568ce42f84323511125570863b4615f50443827ac29f554218f9c82d9ac84315e70f7392c042ccd5821862985d4c14a61f530fd98322c2a567fc1be00938043e320b553be0c557417d957c18400857c412660a2b04b59f0047a620b6d26e085424125a1f890f318784cb3814dc18400857c417e21ec91da982b8cb38317a51cda8542c9e020898a8e0c20042f96082b05298554c18a60a2b063982a2cf80217552660822642e821680a560ccc6cde8172c18f548960aa58335d50fc558b06100208330bc582dc42a820834a660c200418e60a8b0f8c82c8416a978c18a8382c1c2dd61deb0f438321cc183174d143050306129a4d00bfa0c7f9cbe837b8104f35bd06ec827c0131a09ed0412664b412c205ed06dc82454104b592d063bca0a53064585d52c68317cb04158294c2aa60c5305459d50645e617550af282fb28a8308013720825ac3ad60a530aa987ecc16160c8b04a99e9042d016e418af88f4c4592576418f158ba4ccc8315531b265190656c215f0bd20c20042be2175505aa8265416421f19058c82694113a0b6d05f6878ac5d261553060a875ac56c158418400824cc3a660a530aa987ecc191609530f1585a04f802175505aa8265416425b00bdc0c20049502331b34c09f6048302093326c0874cafb03080104b5875ac9b030a530aa98322c12a61e2b0b409f00475756981af409060412d64e810eb5586063fca1754a0c0cf4c45ea20b6caf40c24cc3a664e8185298554c19161e2b3e0085d5460e61fe505f652a06100217cb04158294c2aa60c53051582a2cf802175505aa8c1cc152a788185f687f942d0168818af88314c12a60a530aa985f2c3a662dd505b65bc063c420cb4a780c5d042aa60a8b0baa59c0660562c2b11c45ec062cf20868ad80c2fb4113a0b18a580c33349a01730185668977c60e20aeb3e80c5bac3e0e3cdeb680c31d42c194d0196cc8ecc2ea030acd2500554066d1e7100b280c564c4d8a17a52c80ca9d41455690184668c1c42ba971018ea68a184446a233aa080c75c416e215210ea085a029c031fb3064582264113a1754a300c20cc1916214aad00c5f2cd802082aa500cc1c4487d720186118568c73463b4ca100cb66454017c018aee85b7417d96c0185298554c18a60a331dff590062b520899048e83162b0031e170ea682b34142e2efea800c57c418a6095305298554c10661d33187f4effe10020b710eb8855445e613dff8e9887fe25bff0b070ef58236c7dfd39ff8b95822ac14a60b531ccd4fbfe5862237e977fc57c475ea3d3104b585dac14a61f53041985ccc41d61ff7051b8303c61ff0b710eb8878c45eff1e510a844ddfe4d1e0aea93bfcecc4160e1deb046d88dfe3cd21e989ebfc7a641802161504b48a8fc2da9297f931a8300262ff1e1d05ce85aa45dd52e7f8583877ac177621289d3fcc9fc3c2d2a7f92e68da6264ff233f139f8291c637e1e910b2382c5c172e09d70feb8ebd47a62096b0bb58294c3ea608330b99883ac14ce30709adfc200c160e39bf8ef58321c79bd31bf98388b0c411ce20bf06238319c142e1fe71d7a8f4c412d6176b052987d4c1066173310754c2fe774615e6905fc543c191e39b512ee4dcfe7c861678939fc2bac6a7616eb0f838aa02467f203f0ed18b77c17761deb05838a4fe153a0802989fc7b442ef1213f8b408310410812e3f86008fc443d321669151fc76841081323f8ffe8200c3b4615a304f189a02487f2cdf0b7587a1c57be203f864382a1c3bd617eb058385eec5e212bdf8ed1899045bbe35750ffe4b77e133a15d49aefcbb7c180125df86008b37c2dd60b9b18a08f37c5dbf0a870b438c0442fd61feb0bdd8766c73c13cdf85218768a59bf15bb0f8385754133a1da2946fc7aa44f6a2eeb0acc824744b05375f84ba8ad7c76bf1fff060b4ad7e39ce235e99afc8bf44a3d235f84738c57a7abf1f9d062e85fe26abf080105b8875c412a224f298afc7f9c48bd215f840087c64113216e90ed485a0274bf1d7305b98294c3ca60c530499830cc68e5245f8400857c4533e1e9104c8856443c8e08d705eb820dc7a621f4d04b58294c10661571048b8e67e723e2ab494cfcea7c1742369f0f0b4fa7e15d616eb12484da7e3e9a251e934fcdf942acd3a9f8600877c46a3e179104288322416120c370fa682e8c10da2d9904018d084110e09eb0a7d85fec76620c430afa82f8c1159351f850b8a47a4a3f37ef1a104e47e67a23070948fcf4c4736a3af504b5855ac3ad60b6b0bb58294c3ca6155305a987d4c11e60ccb0ea5878ac2ae61733063a8291c57dd37ef854385fac2f762a9095f7c311c7bdd33ef8b3388fbe68e617669ef7ca5bc2e9217e71cf7497be3fd216989cf7cc7bc44c929ef8f18875c263df1f4d16cc8cd445ddf1df105d187ff4100634210f838221c190e0a870b75827ac3bd617eb05cd87a1c29f61e5b055d85eec552230711c188310c3d12396f044985a747219396f970082e8a52df15f10a84826242fce3faf0f0b87d3429ce2a6f85d18b6643ffa08031a1087c1c2dd61e070f438840440df3c7905b14febe1746156304b18c6bc3c2e1f4d16cc88bf410063421054385fac2f76169d0aea4c6be18021df10436897742ace322f0f32889943e9a2d990ffe8200c29fa34210f838221c150e16eb04f585fac17361fdb044d858ec29f617fb0bdd87a2462820c43119d8ee3c115a169d0f4e856e42fea15d50fbc833043fa1322f96e7826643c2e1df10fa68b6643ffa157d0a7e8d0843e0e16eb05cd87a2454023b8f056785b3c29d216d896e7c77c417461799157b8785c3e9a33d116cc87ff411263421116787c1c6ca21e889167c993c3c2e1f4d1dc78d0843e0e0887064385bac13d61deb0fed858ec3e760abb0adc8310c2eca1e1d05628a9dc5dd5394f8a7489ed42a3216b9058e85fe43f3a0bec9327c53f47cee1ffd04748541c160e15190b75877ac163a34f7064382fb47e1e30f70fce8e4cc157d3b8f8be18568c3e0e) (ReplayFast.packedGroup 6 0x69f185d18540c3b5e38eb140c8768a83e30ba30b5e831fc3cde1dfd061182c1cc54215a2a378cb6643ff97af18eb8830cc146616330f298554c16a60b73060587b2c2a16082b053985e942a32089918a682fb4123a7f71372082b8c9b6236eb0ea25fdc6ae620ae30ea25bdc6100208d10b4085f4c14624aa0a3b8d75c42dcd7b718400825442d021ce90f10854644bc61ea937385f5c66a166c60aeb8cd42cf1416d7185228b6d4b2e239b50574897dc2a3a0becacb8c9ed43d520a450f5c85e9414f22e4304855f9c629d21ec523385b9c61332179d0f6c5d9c62c861da3140c853e28ce3080126388294c17a608330fd98782c16e215190bd287ee43a8208d0a638c57c412660af30bf9854242c623f650b5c8edccf4620bb90a8c581c65b322eeea038c2db42c5a2070afd8d9ec4df6315b504f353ec63fd60b3abbd8c78ac14d67bb0b3d8ceccc5d267bb1936282a8ab7632537056e82774463573b18af58f98c6c6563b186008a7043be17db1860082b942dca16d4a6d8c57c414da1e2d14d49c9428b630bb525605e6c610c2286aacd8c2a0c3e06152ca4d8c28ac12d64830a8d8c314c12a60a530aa98782c2d96086b0eb582a8c19461f03054197782b5631e2b13628abda956309dd1d2d91a42a5631fff0f2585f2c42e57cb18600824142a0a09a1060c5d2c62ba25a10aa58c200412a61e2b0b4087ea417d968b18ac991cc291630a990abc87812a16317a51d7a8782c2a165f3185298554c12660a331a3955cc62a8a09450a9651cc6b46226730e6e8328c1546493105a18320c3cc6096b0eb58294c2aa6083304a98d1caca631df10fd2830943fc61f2d0f44524c612661d330b998294c2aa61f530435878ac2ed67631865182a8ccc630c833418518c62cfa7450bd18c7b14eba15a31b108899cca0620bed0b4182a8ac4631e6b2e1887d4c3c655c3194f78f03ad86316eb0ef585d6c2bd63f630b4c510c62c7a277ebc18c214c3a7a16a2b418c5a0c90631e6305a182fb2a0631edd0e6e82fb280630a6b2de88554c14522870a7e8c7b14f5a242d105358b5842aa62870ade8c57c410d60a6b05298554c1266150b16b08ef02bba308c306515b7463be20a4904885d7462f4a3af50a858bb246abd79d18f6e9eb42b3a3163d04015a746fb220ba2a4e8c2e6c3d1171d18419878cc14a61f5304b5879ac15460ca30fa18330c3cc61f031e255eb4615460ca30b418320c3e860cc31a8b58b462aa61e2aa168c24cc3a660a530aa9821ac3c5660d0aa68c200411ce0c47063387f9c17ce0a170e738799caaa160d185518328c2d060cc305f65bd46100215f104c887644192e1e970f54822644d6a0c78a5a8c257417d973518400822fc2c4e0b3f0a9f8227c17ee09570b77955465ac209330e9982ccc14a6155305a987ecc191609530f159f00411321f19342882fb4bfc22e9ab328c2b0439f1465185748c40af4a35c510af8569462be209330f999c94613921508a928c54cc3ca608eb0489896c2b8a316ad0f568f14298a308530f0b5d1463e8a352aaa28cabdc90a2685105f697f8410d1685198bd8200290a308011c71876a45d356051a7c8854b4d2221ce30acc9cb029f2315f1049685e243cc6085905e285662b7231e2b3e008abda97230a450bd25ce4610661fb30f8c9718411317d918bc98764c16c56d918bb2823e4140a15b8aac8c57c4148a2af70f548554c11321d330659875ac736a5e913f48c28b42a115e918af882324159273e0bb48c57c411920b890a8451a469dc23a0ebd48c2f4c106636dcb548c57c43ffe1ea9052289ed4d2220bf1304885774f8020a2b04958294c16a615f306559d44413e60bbd0fb18e9d2c12315f1157b897dcb02215530fd9821cc62ea177305298794c3ec61e590579877cc2b123672b188c77c417361fdb0a9d87a24137228aaba88c7ecc3ae61e0b0a8c9cb0429b217a4b488c57c4fc227c01157b897dc2aa64410bf08c57c414561e2b05298554c3c161d331de05184616ce27b50fb356846628214f0b508c2d6c3a7634f30f02548465ce67c00b108c28ac3c56152b05298554c3ea608330e9985d4c68e544118e998af04736958118af88abdc551e15530f31874cc2a160bc511f357f8610020a730b4587c641132155d0ba087552f7c315f105b88d1cc774632cab9f0c57c414da0a2d061689e342a115de1a670857c2dbc308010eee894dcb1c244e12770822643e321f1d0bd482a8c10d6166b052982d4c18a6168b1f3d53b862be21fb30439831cc14e60a530f298554c16a6096b0f658542c2cd60aa3065187c0c99c31e630b0985e943f12152ca270c22742e3a325aac70d55843e3263612fb0827a4c4c20bed173982c2abec3080124b085a0418a61753052987d4c1616086b0a95830541946369b05f658d861916168b052982d4c1456166b158d82fb2aac30a7314ad82d4c7376166b19db5a5863d920baca4b0db98411320a7314ad82d4c12ba166b06515b98610021da90ba0875542aba0bed05158294c3b56086b05519498611c60b82b130c200414020b211bd95718682020800b630c319c98c3080127d08239429ca099f05cf8317c12aa0c8b05458294c2aa6093304b5820acdf43418104f353e863cce7ea0bbd0c30043be20ccd0b218574466a21da30f838221c2d0e16eb04f587fac17360b7b0b1d853ec3b363141057882ac42b621eb10f44879d4108217451be6877d2fd430a173fa057a8647960954b750c20043bba0aa314ad87c642cd60b2105a985a2c16a94aa18f29830cc3ae152a18b2897282c5431deb064350a86112a0aad0b06572866e7e0b70b650c200418a608cb0b40854c43d2a150cbc50c2614a3825821369082db453a277212be08294c3f667fc11e358c7caee4308012c2085a0463e638d10529830cc2c660a2b0f2982d4cf802170b05399e902da431f2505528f4c4736a096b0eb58294c2aa60c8b0f159ff02e243174d0ef35448618a6095305298554c2f966e218eb5938868c820b6cbb10c25ac10567220b310c28ac3c56)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34210af3574e650c21f0704438321c2dd609eb0ef5821ec108e155b0f3d8281c3f0e0abb0ebd8579c10da56192b1c93f6410e956398ef882e8c84721fa50f128589416c61e890fc1879f44b9142398ef882e8c2eca08c506629d0e63d123b4305b1590e617461643381c85d94c0721f4512665c0e63be21fa5121e580e63be20ba30bb285d143e8a2572a7ecc300417465dd90b7e8310c5a3a14fd05b1874543e8a1d2d05ce8cc743d821f68aeecc31f417f96dd99c8687a229bb31643122e85744ef421fa51ae65e7663e0a0a850fb39de842ecd71d98575857ac66a216eb0ef58b3842d7d6ed98e9e90364f1b20cb737ac958628db30c010b4c87a642fd22330a56cc3004d9b20bfd14d1825f47c7a2b1304205b366174616fd0a7e82d8c3a2a1d2d198e5e366eeb268d8ac6cc56743b4568d99ccc9e30462821ffd10f09cd6281b316bf055b97d6666a24d58b7acddd64bab20cb6bbacce664f182314139ac82bac43c216eb182082ff2e6b33f631c668f4a42d36272130605756666a2166726accfd8c556975599e989556616da0c2d10b0515667a627959951982db2b2b30ba1062382004d8b208e70ff382f9c142e1ce70f3385b9c556a1667052687e8414c2168106298254c14a615530be5874cc3ad65948ae2cc33145fc96c598fda8239c3fce0be7050b8739c3cce14e70f738cd44fb321567302cd3e6468420a870bf58536c41214f9986008bbc4684208870543827ac2fd6091506218281c29b60b9d1ec888cc2fb331e19155a9b6662cce09851bf28314c12a60a530aa9875cc2f961d3304b9875acb2920b8d0b388779c5b322ef11ccc8d0843e0e0887064385bac13d61deb0ead87f6c2a761e070f438211c2c7614fb0bfd8281c3af67b190652887ac3a72091905b3829f417460bfd0621853f416c617630f0e883d43ad222750bb35ec6618027619046c85664ea320c43048a88d3441ea085504208570444b9751985d1826f42dfa324d0eb39cb042ece16433f0c85f442a2a1e9d19fe5f8667de625f30fd2820947fb97619933c82d9aac33335122f48239c188e0c670ff382f9c142e1ce70f3385f9c29ce55690bb3934046f2216431adf87b9c3b461f070b7582e6ccfd20c710b14826149fd20ba1121f907229fd37b690b7398fa4487d67e986008599c556a31410ae89d5a4763973e986008230459e563e9b8f4877c43e1214ef177785c1c2fd6095b0b5d8e0c28bd317e720748559c7ec614e738f4c300417464d0116cc8200c3ffa34210f838221c190e16eb04f5877ac1736165b0fed854ec16f60afb0f0387a1c1136163b0a7d85fec140e0abb0ebd8310c420255690bb39d5a410822b8d1037503a629ce2d99040187ff468421f070b7587a1cc9521566bdb4c2934b6d30bb522d89d9043b4a7c011d0598d0417da15e51ae55b5a63de60bf31d3a5d5a660260c00aab4c76e42fce7168a2b4c2004f8022563044c8c21c3e317169b0248cd4414ce60a932d487864150a08e706238319c3fce0be7050b8739c3cce16e70eb3887ac148a1ea922348b58464522ab50e9982e842aa65b90a234d3f24149a30e30b338e884556a0ba12dc88554c12e617730a85875ac7a6217a535d487ce4a84229a935485aea61006642104de87964e58217e1348885662bb5317e134885b6a6149a6c613ad4c76d4176a15deb2d4c285c11ce0c4706338559c3fce0be70e738799c2dce0a470eb382ae49a022d99040187ff43dce342105da87c1c2dd61e87108082d9c13ce1539325482e847ec6322922548599ac9531e9d1326512a62d0a0a4d2b649a2a6474a68813854c5f2cbe62082ab054da52418e216290b42910a4142e0c473d948559c148e335ebd94c786411ce1fe710f590ca418ce0be727e450ca6171a1df105d182f9c148e1d670ef38e884825260710ffe8742454de09630a7e8ee3c8c21412986008559410ca16650f9c950844f6a1f6706118568c3e0e0a870b7585fac3ab620f3048d85eec40320ca11a79873843f2a1515056a510a61742243f049c82ae411ce0c4706338559c3fce0be7050b8e4649f9315f1276482e8483926949121f95084b5121ce70f33829143d5237e51d7a8314c12a61d530f628771414a6155305a9857cc3a6609f30a8487ae42ca20c78a0e4c5b9c148e1e611a5a8599a9d9342c93eb885b9aad931f2505528f4c475ea096b0bb58294c3ea608333164c5ccc68e542c9b4a48799c100267492a1096a2439ce0a450f548c3ccc4223b731d2f8546411320bed0e7485474c80214d9123a8ebd412a21680b3a4cb66410061ffd1a1087c1c2dd61e87108082d9c3be20ba305238759c5dde27b50e8487d9c54de09631dc756526136a6fa0b4a4c291c2cce30711a5a54526100215f13f3891dc414aa47890a84824cc2a661d3305998294c3ca6155305a9820cc3f6608f304a9878ac2ae61d7139c89edc4f5221d41232885462f0931df105d187734179a1eaf0b2197082c0930cb921005012618020ae50b72822bc15aa16430bdd888643b4547898400857c43b8a6a8904a88edcca1621e45052287ee42a321ce90b408314c2ca609531ff98294c3ca6155304da820cc2d9608f304b9875c413321f490a96827642b6a157d149691bc4b5130cb90eb35aa26e5126c891daf5ca263be20ba30bc2821142e5e1643120c5b2261002788905299ea443a821e1d17755e226100215f10629824cc3e661e730fb98212c145617ab04b587dacdee20c410ea085504f5e20c31066487d243c627e090ff6934242afa50093684c7ed43dcd4d098aec82764ebe20ae904cc85e94736a0bed048582264123a1e5305b987962fc1378090bd28e6d412161d0b044c8c5343ca61f5305f682dcc1856091d0f2c82db4133209b504ec855f483e27ff10417876bc168a69f0bc04c3114d3e275f10abe98024a01341f13ff858026136a383504f35ffc62fce0c0123788219415ce0a47053385d9c3bce1f671dcc8cd44579a0c23042082a1cf84208550bf58328467e175f18aec8276415d209990ae18551467d5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96b05b996c542eda15bd058e88f44862a1e58ad8ac2fb43f3a179d0b1694c563cc609ad1af550c56152a0be10b40574562be23ff321b288e942f961fcb04158294c3ca615530fe9824cc2f56096b0fb585f4c3f160a33054582dc43ae264150bb688f4447960a9505f082944585648150a8485cd42c5a08c90b188798c2b860912b20ac2fb4192a09550ef29ef82d02b22f305f6520562bca15bd041a540562d060c8324d85005610660a3305298554c12ae096b04159e562cfcb09ad048951f9662861570bdf2c76f42a8a0c58b5f2c304c3e9216b4b9f2c7f7cd1020b3eb1f2c599c39ce08010f3387f9c142e16e70f73829843f4279e58b409679618a6095305298554c2f961d330eb59b902fdcb1d850f0b57b962dae0bd7041b8595c89ca0c56b372c5f2c10560a530aa9824cc146623eeb972c21ac14d61e6b05298554c3ea609330415878cc71a25b64b272c2f5ca14944e58ac98c8caf1cb162506488e3cad1cb08010af887ecc18e60a7305298554c16a609330415858cc66365b6505b88264471a15b65913282db2d6cb0ca304518db2c2a3a0b82b1b2caf2c18014365a38290912facb15f1050485b5c44661656bab2d15943d0e6c310ac351596174670651fb182bac3dd615eb05f585bac13d61deb0bf585d6c117608fb0a83874ec120e1f9b061d87dec153231413e3282094144a206ebe32c5d94a8ca1df10ba28ec049161546584dc878142b3a1d9d0478856c42ee237b4b832c30042d32175b0fad8236c29b616eb04f5877ac2fd60aeb05cd82dec18360a5b0a7d82aec3af60b070acd8c5044e6a08cd0aa6879d4d34a62a50f34825a45eb2352cb4d2c30043be20ba3043687e94144a0c2505b187a242e5a16d12d0882d243d6208410b088270417ea09e3043a96742c54b17652e529d2c46a595ca58600877c415621eb10fb887a24108209490b8a85f02d14b0c4336e282f9cca4950a58400857c4132215910b6b8245c2cae095704b899c9610660a3305298554c12d6082b22ac5cc9614d20a7d054c87d6c11b609eb0ef58281c3af60b073a3c59496188e1ce70f338319c3fce0a170b339e8943d0e3b99174785bac129a16e70bad8779c15321e6932125e896188652253512c7d3445fa33d1302c54896844a16e6b112c3334890942258b339a0942d320a993fe2879a43bce64258bb392e148e0a168521225a09629b617eb054385a8c184652c50ef35ff161802094d14308308c66a21f07054385bac2fd61fdb0a9d8536c15320ac10f3482104137208a10e825b7163d1a1da3054385fac29b61699117e85b9c149a158d376c5c71618020ba30f4c85d6c3eb614db0b75827ac2fd60aeb050382a1c108216a30b8a85f0c5c020b9ca962c2004828a0ba1053087e842d020c530b298254c3aa60a530f298554c16a617cb0665874cc3ad60b4b1e989652418ea3e9f391082ed43b6a16553aa282c1c3bd608db064385a64aa8a0c430b518750c2a1a1d310b375d516766215deaaa2c30043fd2297f042087a642e2a1f5b04f58281c830a15dea0a2d2e146a166244af22c30042eb61f5b0a6d85bac13d617eb0575858ec150e08410b5185f446fb96245a8228279a848b08011ff98b92c3ae20b7122c2854c412661681052982d042f960955060682db2a08b0aad044a82db42f96082b05298554c2a9608cb054588f4418ea42a10fce82d52970b1f250552826943b4a3d311d7a825ac2ed60a530fa9820cccb0b173322c2c75c49e0a0b70acc2c78c453aa15710588859042d016185ab9885e92830b0c7d11655fa1617a20b48af42c5e34109a1736a742c5b9c2f1a158d06269321410a6380104bf87efc2b0e28e50ef5857ac7ec57c85a6bc97216a6f2737922bc53216c90a16bf3c6c87efac90b1e172242d35e4556978859a5688002b10b537922bc5a216199a2ab4a442c230c726570858a6c85662a10b26c5175e9dec419461f190f8e92d429e0b08010af88a7bc77ee1508a382c20cc14665b0585298554c12667620b982cc5343bd153058400919e4736a3af537028294c106615f30f05950142f4a09511e9885a042ad616e90f29854644bc61ff30bdc8f57adc0b08010bf9825ac7a6250b10bd28242c2a161e530aa9877cc1466540504a8829c42d0216e90a8c85ee417f154058400879c4126216810ed48546413f20c78b802c2004126615330e998294c3ca61553041987ecc2be61ff304a987bccebf226fd170d8bbac18ba1f9d0ed485a0412621e710bdc82012ebf308990f8c8857c17526878bcfcc57c43d8a14e913da919e43e3216450f2287ecc14a609330f3987dcc2fe6096b0a84826643cc616310b6c8304c180952f984a695862c5f31de305b150be6148616a2be7cc804c2abd5cf9ac7c82db4185a3acb10388294c4b621e0b15a8563e63e4a2a62b47cc7aa4148a281b0ac1825e2c1f3086d168e821d2fef317d10e7c57de610da60390b7e821d43cd22bb4b3bcc7c1c190e16eb0ef582e6c15762392b9bcce664628153798b4d8766c2dd61feb0f4385a1c50c14d799fb182bac2dd6150712d1515e67a521ef104d88c18450c1497984ed8576c2dd609eb0f438221c50c15e7986008330415820af10bbc856c42b7146799cda8ebd442bd5a798bc6829342b1a0a47223c549e6184615b10a82509e668422ab5054385fac123616e0ba3cc2e743a2a20f4b23cc74f4beb14479b76c830f49f71587986119f2c2d0f317530f7487d4c2a560becb03cc5b04108140798b2185744db221ea2b7dcc56c4d4214fb98ef38e6642cce31413c609cce4fe7228610f838221c190e16871e9485bac13d61deb0ff587f6c10f60afb0f038556c2c761e7b050382aec3af61d9b0bea9bae49bb215e6b75cc21b42bce5619043a92ae418fa2bb5060082b043ed14ab985d1825f417fa6cb90bb28224c2fda1cfcb65cc77c417460cc5046282d8c3d120bc30f898aed42d6215590ece83234463a0af0bf9cc7a1c130e16eb04f587c1c120e1da30ad18a4fc3f860bc318208ca62e6735d390f4385bac3e0e) (ReplayFast.packedGroup 6 0xb6d04d69be32df5b0a2b0f158294c2aa617cb0eb595562f75b0953120094482d75b15931635940c2e75b08e73ad654eb61002175505aa85f9417ca168104ca82fb2eb5b54ad0b498214cfdca1fe71ff98b1ac3cce436538568c52c8c020a330b19878cc14a6155305a987d4c126617ab04b5820ac2d161e6b05b69060416aa0abf06519c7443cba0a130ee1552b6e25a1e670ff3942b4fdca226516359c2b6a0621e16a856d02b42d0a572ca056c785cd162572caf96c7a4c13260aa50ed2909d2ae5b22650f0b876143cce1fe739728ffcc1546404d06518c52c12ea0a330b198554c16a6082b0b4582db42eaa08e3050985c7457ed712d849198a3415ce6e7505d1821b43a7a1fe705238c58c2bce1e672026826943a4a16850442893842ece1f6733269eb34144a082536e69cf3410326bcd05b187a1c130e16eb04f585d6c13f61f070e9d82a642d3278310ad1875e42cd21ecd0e8287ec4c6c96bcd8421859f4bb9973cd85d1831f4dd9a0b63042197736d39a16a2b6e6c2e8c10460c7d376682d8c108671cd22669a7363e0e61cd04435c73613f615fb30e6c5bac13d60b9b0fc3994c2dd9b1e8704c385bac13d6150704838ca62f59b086d2e6687a1c2dd609fb0f839933418461ecd1e6f57336c19a16eb04fd87c1c899a64cd85219e0c2899b0ba3043685f0c18460b630f668210c3b4560cd85d182bac13ce754d0ea185f0c18460b630ef385d8c155a08950f0e9463416da0b55331085f2c17da0a530bce825aca629754d8ef88290c3cd2783104438321c150e09eb0ef585fac1136163b055d8536c39f217651d1882124e719664d85d187d142e8a7c4d05b185f0cc71a0b9b0b7587c1c85f17c4d8f438561c2dd61deb0f8d85d6c14761f070af58e8c4e71a0a430f349e0c46fba0a98a026c579c3cce5f8db2c699e32df1b15ad12d853e362be2093310408fbd2cf1b366305b8893842aa21f752f5052e36130a1566b9c6c85ac1801538d84218b3aac71b1df105d187d142e8a0b630f448204c2e9225b0b2c6c20cc14660a530aa9825ac10563d3118e55463612661733052987d4c2f96176b1e9882db2ed1b15f104198294c12667e90bd46c2e8c3c4a17d905b1821f417f9528d98588236ac51b09750523939d4dcea1e190ff38799c15ce62f53886826942d0a08850bb387d9c2c8668a50ff482fa4c61a57b504f3941143bce094d38ec8d08452fe0887063e8745413d62220b186c2d1418d25e450f4c98d942fa21cf9051d878ec2dd61deb056d8776c173273e8b886d1834fc1a1de725c290d92fc1b1ff504a69c7646842088704f5853ec92e9460da7fa92e14ad9258750ef385d9c8182094d1ccc8f37ce3b21f0704438321c150e16eb04f5877ac2fd60afb0f438211c2c760a070fc382aec3af614db34fa53fd686ca67b50ef38253468421f07044385bac13d6087b0e8d879ec29f60a070bea87f3418fa0c430e8a8aed42fea1e3504b49b742d3eb0c010ef882e8c2c86237f231882d8c178672f5257a85f4417a208410f4482a84114217ad0b4652bd63cd21cf8b97ac79943f4a5f78b17ac30043be21da50b5287f9c86ca1de704a68e884ac3271d91a1087c1c110e0c87054385bac13d61deb0bf582c6c15b60bdb0fed821ec3d0e1d1b0b1d87cec3cf614fb0fc382aec3af614db24ba99ed43ace153905b391b6495b260f90460825241221497590068300418861fcd1b718210419427324b73adb1842acd4e758a6e874f42ace1e6704c28a22c79955a7585d182bec3d0e34cd05b1549d6110e30190e7c509d63cc63af504b58294c8c014c75844a89042e8eb0a530aa9824cc12d6082b20c0561d62ace1d3d0f33821b43fce4b852b648779c2ece094d1e6f88d8cac3157b5850b99ed610025ad50b5287494114a41b505c287b1c3b2e08f70bb785fbc103e14ef0577874dc3d9e0bb504c29d904b3ca61b538dac29843f421680b0dadd8d43ddd41b586009fcd43a5208a9065482d1c3a2e14f70b7b8783c161e09f70b1b859dc3bee16850442826149aaa0bb50ebb831dcec8259e50b21874f4ec6a0a993bea8536c546a17eb05439e0c2fe6b4ed5376a85b9c2be247350b0487824c9c947358b3385a14110a0985229a8591c162e0b97042b8335c13ae0a970f2b9d904b3ca76350aab514d6188e0be70573958d42e8e09c70be382a9c158e0a273b20967943c4e7635ac4a82002ac6b15670e9e8739c11ce1ee70f3387f9c3ace17670fb39d904b3ca1643329287fa4886a1de728ea9df52886b0c0104a68308c3d463b9919a8879a4110e71c50420827ac4f96756911105df5664a6315331a085f2c3f96082b05298794c2aa6098b0aa587e2c17aa0c753cea82f843bca481504aa9175610ba0becbceac20042d026ca10f4a87e7447a151d5840094114474a1dcf06079a252ddab350b3e7c53b5618ce16e73ad48cc6c188e08e731f256b56100215f1326a826442b2216090f0485b5c122e1657062b855c4176a4014b26ac2f9c10025b550f76827b4117a0cbd055e8598c114e14df04db82f3c3fbe0bb524ca829843f4273e50b4056d56188e1ee7047397554eaa953558f16858b42a126be50f31575569aaa201331f253556176a63e4baaac799cf2a95555859c85462caab1fb32c2a831caf2ab166704009f95411ca14e5058f82ed444160954bf2ac759c13ce15b53b2085b9cb6d25d14b32ad5584466d4655841987ecc3b56086b05b8875c4a8aa26c504ee98844ed2217a50aa282e0cbf615455844c82a8c3e3a0879162d5615614a615530499825ac10566e40b02ac2004474a17cb0fe5820ac14a61e530aa987f4c12661f0b0425825ac2fa60bab05198d1cc16e245851dde8280460562c2b0b168798cd6ca0b43060982e542d6949959ff982cfc10026a950529820cc63e61d710a998794c18965a950b4088f2cde015a958ef298b02d52b08010fe9824cc109674950b408779417c2670129608a8aae92b15f1054a832d43e6a16c91e4056256474a68958be587f2c1056634105298794c2aa6))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14e10416830042bce0c7504668ed94b30609d10b689d60c2dd6175b1ec88abb4108263b10ef389b34155a0c3105588243415861f66bac1c57c43be20b9b0f4485d247901598386009520c3d3216991ec89ea0c2dd60aeb0ead91b6452fe08410b0c82f0411ba1ed4bd41c5a6c11f60bfb04f88c50412521e290fcd98ec43bd6177b1a8c5320e2ba2237f2a41c5d6c29b616eb0bf582e6c2b36314104f85c20e50c66054a841c785c10a6153d35818a18c16e24b030af383144157254210fa69500c2acd6b03b8018599a960766e514319161416e21d710af38779c18a20c310fa68cf442c863cdf1ccc87c1c110e0c87054385bac13d61deb0bf587f6c3d0e08470b1d82aec29b63eff0ab39500c16ce6439381c87994fb3a08f90b54856e42a320c2304749f082a8071e2d28a45900e15ce4803052a9ac74d0077dfd0b335200eda1216e6b801c7b9c12ce7ffd2001c54f43c2d7ffd8f0b8214c159a4ffd841690ff2effb175b046d8536c2dd61deb0bf587a1c160e0a8713208af42c7fb39a32e4250ff6733e15e6befed23f43faa1e67357e85b9cde3a5f410ab391bf4a06209e720fe8c1ccedfa51b105f6507f619160a8b2f7ec294c2aa6082b27de5dbf660e60b55054a942728dfb68fd04b39314495f96afdb1be8279a95fb58fd04f38785cff5a557d3a4e85f2c10561de705298554c112a098b373688f42b1fb647d0f0b5a3f63a7a1e16a47ec200484fa16e723be874a42e5215f7223e9955478ba163d244e9f1f28efb1ee73b209e5f4a06214dd04b3911f4f8f9637d8515878acfafb0a530aa99b5f62f961d330eb590602aafb24e13dd69beb4a759797dbb2096794c6820b6d1de98294c19167540a0bec20042be21fff0f3185d0c11460a830fee856542f3a1d0d0b5a8d7ac3c421f4905e28224284fb6f1d0b735f1f62dce1e673fa08785c2ace082d323ed88942bcd447d84368e0045ac61e86b43ec7b149fa217a52c80940c2c0fb0b5f0aa685d7aff7b0b630b3e877f2df7b1e53066553ef63b6a731cbbdec5d0c3cc557bd8f188a7bc3d5a08331a4887832d77b177d0f5a52ef612721d65043282ae43e720cb919148d3ac188e0be70e738799c3c2e0a6704738599c3fce0c67050b85f9c29ce15672a5e8564c2bce66bd1bf296ec2cd7b0c5304a985d4c14a615530fa9821ac3ad6152b13629f2f615460ca305418220c906174bd854182fb2a97b09750f268799c39ce58bd8f0b8564cd07a08e70b3387f9c18ce0a170eb3950842ace593d1bf296ac42aa61d330a85875ac96ba1ee7050a8efc42b761dbb0b75827ac10f61e870f3d85f54feba1fcd061a564f618a609530ba98294c2aa61f530fd98782c10d61d330eb5854ac4d8a0aa30b819e0f43faa0a151df8946c42b761dbb05f685bac13d60ae90f438281c3a327f5d0b5482e72f07b1ee7121196792d07b0ba10473830042cce1fe706338285c3ace54210ab396ac42aa61d330a85875ac96ba1ee7050a9ad74feba55dd16b59bb7475a20aeb0af58230476d555dd8600856ec3b7616eb04f5821ec3a361e7b0bea830d4146a0b2d046082442ddbb0c0105d182b545ad61f95042082b04118260dd0b758756c10f61e07060c85f54509a1e7b04bd827ac3bd61d070b03877f4173a1cfd0aa182c4c41e6645cb06ec59ec3f9a0934bfaec57c41746167d05b18204c3cc615450bd287714125a1508b5aec31f45d394b5dafd89195414a60c53051589b14ccaa1f030f3196044178a3076b2aec747417d9455d8a8b85934186d595d8aa38593410cd495d86009a9743d021d810aa395674171a2ef10e938efc48cba7a5d066351976157240c0bd2ec7864b73a1ce0b52edd17457314a5d86298754c75ea0a5305a987ecc2be62eeb04f989bf2e8bb705d2a8055176db3a0c00b22ec2d9c3ace1fe70fb389ed42ecd485d863e8ee72e0bb0c010b3282ae48b3a3e291c94825d4142a2d6b1df896e7439c2098135ce56e766de2091ab5cec300410820ac106609f674aad21766bececf37c2c865274b6cec27542baa08551a58556762a8e084d0a935167615d615eb19e885bac3bd62ce130ce5467662ba0c34b0ced7a74196e0b8d0b5f57a76109a098d055b53a766ebe58011d3f55a76119a3bf0b34ec5614a109469d9362894daf53b26c5249856a76ea020acd139f52a763e9a5618b94ec2854d201529d931582c1c3bd608db1cb5572762d52297f04748bfd2e93b174d3e425527618d20b45185585bac15d60b9b1f5552276646615f6b84ec5a443f91509d840085a0417da503130c057c763a7a6224b78ec7f9c9e3b3b5f055c8239c39ce471d8f3397d042acd5b1d8ba696212d63b0c71318e8ed7ae63b093304b590602c63b651d268e873dc2e1e1e8f208e5347629ce1617040b95db2ca3b0939055c82f9c39ce1e670ff38239cf1421566b08ec539c823b0c0105d195db43a5208a9065482aa429ee16f70f078243c161e57ed04ba97e34cada16850442826143b0a14dd0ebb85ddc18ee158f054c8214c2eb614db0b7585fac2a761e870efd82a1c899a783129c682412afdb080f2cf685a4c2b261f2504d2876947a624b852b6497cb42b1e096b0507875dc29ba0a5304a6820cc7ad67670acf6dcbb429ba5a6d2936831dc2b1e0a99042985d6c29b616eb0bf587a1c150e6aed0507941142fed6aed85d182534688172edb9b691db42b1e68ed1ff99180462960a530519824cc12d615530415906042fed68ed8b4282214130a1d77151a831dc2c8678310e9e82a1c7b620a98abb6c2f9ccedb17e73e3651db63b0a47311fd556db629fe08530e9e94be2e6db08013136919b42eaa0b550aa985a543d2a09530f159e202cadb08012fc699634134a24e13dd685d5416aa17e50b40874843eea0970b736c5e743baa4c74bb36c2db4185a0a2d3d28519b63a66082b2510569b6130a7c013c508769458d5526d8ec29aeb2c4db0c8b2d8282a2af8db080120368239429ca1d6f05cf8255419160a8b05298554c1266096b041590604113d406d85339ceb2ff5b) (ReplayFast.packedGroup 6 0x3b7338a18e97cc4e615cf37d9829143d5230f3057c942c411320bed2939c547480e5627384168908c7fe670a905b6901c4953a22b0aa39c21343dce242331d98279ab0e76da90eaf8557c2b6a7cc33ed998eca80e76d693ca18554c12e56fb38af8829bc2b9e56c33afc59ece2f3262b32d598279ce7661f4d30245cecedb667db30af358ece2c5a1e2d3a595f6ce109a28633fd65b6ce484615f10ef89a88c12fa262b1c948579c4dd61d070ea885f5413d60b710f3d820cc14a609330fe6828b42c6a15090f088938ab5674ab304f35aace3b6a52b2a559d4a8c2dce52b385269ceb2c56771430f4682934109a0b8d2a598e4a2e9670c6d3799552ce13ce1de724019e2ce2c5a4d32ac59c25ac3ad6176b05298554c3ea6083304a998b22be67164d2b095bcceaba64d5305b687a3412ce425305338e4a4148e1e1705738759cda664d32a199c308c2f7622190ad15b4ce2a7a16e6a699c7f343c5a7a32aa99c2104571a2774a299c20042be2156b0eb585dac3ca615530fa9822cc12a617330a84858c43ce229d504a882c442d017a338af8877c4684256191ccc87c1c110e16eb04f587a1c3f0e53d30ab582dac2ed61e5305a987d4c11e615730b99826642a1217490f4482314b7a627750abe853f416ce29a90f8882762b7a70ba33bc982d8c2dfa75d2a9e9c2e8c3cc608133bc982d8c2dfa0c432e2c5d74e18861fe2aae9c20042be217cb04158294c2aa60c53049987ccc3b661f73042585eac12d61f6b0519831cc2a121e630be28b08c2d0209510ed4879c4629a15190b1887d24706a1de8a669de34c3acd74d38f3e8c5ac2a2215693fbc5e34e2c5a1df105d187f343c5a4d530bb38590cf0a61f0704438e6642dd609eb0f43853ec3f0e5d5305b18204c54a217490f4482f44122a17f4aea9c7d1410fa1fe2a6a9c29143d524153052987ecc3ae61e0b1775854642f4a15bd14d48bf8a82a715f10629824cc3b660af30515825ac2a121e630be28b6d4736a6d7137028b08c6ee61de8a129c311c3cce1de705c691c1464a659e50be5888b49d8578538b218768ab0a71df105d182e6c3d0e08473a1c5814e2c5a1e630ebe87b0c2b8a0912a7c9d656466bd779385d18e88417fa34210f3e8f4ac3e0d6b938fff9364a97271fe705f39fb94142e0c6706239964abb2708a30a8e8328a9b271f7d05ca832d2ab270a5317b55964e9d2624290f0b87b9c13ce15b5344088e94e5ca7082a0c9c797417297e938af8856b4135a3c50a749c90a42be21e170f738908cec823b3304f388e942f961fcb04158294c3ca61553049982bcc12d61f6b0ef982eac2da653130f16854242b5a671306518228c2a3a0c8305f68798c2f3a17c5048959c4ecc6238510b0987d0c58461eb91d1682582a6277d130b168787493617d138b169ad92ba2717431c285b44e145645d52a895d44e55161570aa89c552c18ea2c80a289c5d0c118659138f3187c0c17d94913bda1828ac3c56152b05298554c3ea608330e9985d4c9d855613b1089db0acc2708010bd083184188e0c67050b9e7943dcd5213a7f185d92c4270a1704f387b9cd102637d1d9988e94caaa37e50be587f2c10560a530f298554c3b66096b0be9826cc14665be305b853f8e17461cf90bbc8250c59d615b8bdf1c5374e7215be3936299ec4cd3a48c3065154f8e4d220b6cb1f1ce0043d0e16eb0bad88dfadbc71fff0edb859343bfd55e3841b85934122d45e38fff9ed8c83c615eb0ef58561c8ec63801060b5078e18021df105d18c1c4453209f116a085a6c3d3616eb04f587f6c15f60a5b0b1d853ec8ec609152fb182d8c3a2615133bb182234136216b10ad8821043d1215b90bbc823e43d821cf53f4257d8e174616e30f7185fd2eec70ba30e898544c2d194763aab18ed7af6c773631838827c475ce7462b9b1c2bac755a16eb0faa85a6c11f60af105868550c3be9556386009218c755a09f11db28b504147a169b0f4d8266c3daa16eb04f5877ac2a2a1fdb057d87fec2c760abb042085d9413621df105d1821b4f0c60b6304a19b64470c2168cba31c300410aa08410aa18cce2f0c70ba3064985c4c2d194863983882bac17d616eb0bf585a6c14760c3b0578856c42b721543047c51e8e76ca2e32bdd1ced9455215ba38eda87cfad74708290f14824a462820b9b0fcd85bac3bd6169b051d857ac107646a30b7882e8460e23f6339518311c11ce1fe706338285c39ce1e670f0b8559c2dce0c4d2fa051a8e136215b131d8856e42ed21778b951c279ca5471db50b7358a8e18020af104f8826c4894616eb0b0d828eccca216e0a251c300415d61fdb042085b04bcf2163b049d827ac3fd608870e7d87a8c2e1a1df4ab91c2bc42da263110b758586c3e0e0c010ad88308c4e6a0af10f51827442dea16e1055083284151a0b0527d887beab2470c3d29bc5a48e18021df10b68827443d120c250bb2822ec157616eb0ef582bac6a5a099b04208328457616a23934782e6a94470c0104b282d94700228e50f438561c7b2616eb0ef5826c42d360a3b0af5820ecbcf20840a411c20043e4a0aa51e988e6d475ea096b0eb582dac14a6155305a987acc19161e2b2dc8915a4f80208990f8c951442ada5dc3aae185d042f5277c10aaa5570e10021681043482c84113a1554b4e1c57c43d8a3a010a7485e942c8a37cb189657b0ec1221508b761c7e344a6d4ec385c691612ed8726c52e6155b0e148a30f30f54942c417da151904e285be4e00a151d295085422f9872bb334545730e4ce66211065182a8c2d060c8305f68257416863eb30f315230e3a7240c305f6825747ce540c3840085db43e061f1d0f318eef42e321f430500877a2f687623105518328c1186174305f687c0c3cc6096b0eb585dac14a615530fa9820cc12a66584bca1c2c74c80270850a8c5250e129a175eb8a1c26d4d5fa64030fea9679476666555232182954d63a0ae734015190e2dce09670f3382b9c13ce23a50be5820ac14a6155304998552c11960a33284199a742ace0ab9059e9c20c2cce)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b0f4387a6c110e2bcd05788568c3b46087104218c9d29ab71f45042199de43b45655b9eaf8e53c5c36159932005a56e15ce415b0f0b5c56e3f6a377ea8adc7c94154a4e9ca0adc214c2fce6e5aaf2dc5744f0916e5b85238539cf4b616e6ab2dc2cc41391665b85af826342ebd7a5b8a9e82b3414ce5c5aa52dc766c3fd616871e6f5896e3bd61dbf06439e14ab8b74c5b398085d9a98b74ffd24015d16e3ffe1db90542829143d526e9b0a6e8abdc113215530fd9821cc2ce639b504b985dcc13961d6b05298794c3ea61f250629828ac17561e8b2acd877fcdb361e3d056f5b66e3ffe729b2dd19e66aab375e9b394d8d42cf337499b0bc69466cc0a1499ba2d894eb4c0a1519baa4d876f42b7a1d8318ba57a6e147a16e6b74dc5f9c29ce669abb4dc57bc2f1a7d70b34dc7ffc182e081705738259cb9354a9b9a8582db2e53772c11b008566411b25da935485726ea63609b50b0b9126c3c2d549b93da8571499d5449b84298299cb6360a552fa085e343d1a5a790ab2821943e7230e30af38291cc8ba59230611856c4ae455b1ba40d85b9c3f6a0a47207554c6e2c2e0a6705239b06c6a164a5d04009706c3aca54210b738785c4f6a0acd21fe95644943615191bb9873a45c3616810ac182d44dad20c2d123a8554c178a1d6b0f315286e3f6639b518ba8294c178a09831ca65706ed03616e6b60dc279ca7d60a55240d9a06c3aca51eb05668785ad03771eb0f0b5206e3e4a3d311cda825ac3ad60b6b1bb98226414a6155305a98b86c3ae615f30f79855cc79fa28df0f5c54faeabd616e73dc087a342f1a1e170af38214cac3155eb8eb285b9c3c2e471d0f4685e34aad215e6b8f5c214cb53951ebaa7585e64148a1ea9327587ce4a842645d0f0b89ed487fa720104ba8779cb6d6466d0aa9831cc55ee6d691bb9854745c354ceb8acc9ef943cc554ebad44993aeb53a1e16a275c7edc3e9a0cb6ac75c2d944cd63800a475c26d43f6a0a670b33903aecad61d65065c87ce4102e71430f469c50ca6d65b6abdb5ce68cb6395b6bb22e8c2a42bce72012de554dae90065a892a10829144f6a756b35e58785aead75bab14d499402cad7081704f39200ce2861e8d2be58248c3b1a1f8d18549c9ac3bcd5e6b840d85a6c11f60bfb19b6559ae17460aeb0af585bac3bd615070ac3893b2e4d75c6b1c008a3942b0e3ec11838571aeab564ecb2b6596eac3ace47ab183882bac3dd615eb05f585bac13d61deb0bf585a6c11761d3b0fcd8561c187631412c9551eae76ca402b21e556eae2be20a450f548abdc113215531cda8c5d43a661d6b064188bb43cc555ab93628277415ba0b230e91828ac2c561e2b0495854ac14a61e530aa982d4c3ea61fb30af98782c19560bb3047987fcc11d61d3304b9875ac13e617533255829143d5241cb157e85e92c95708010eb382664925616a90ed485a043f826f2b1db28887463aa0b66b795cc1c415d61eeb0af582fac2dd609eb0ef585fac2d3608bb0abd8301c2a0e1d3b0fcd8561c187631412c9587d9cd386376d05b3564ae174615b125e5524ae2a32482b18388335415d615eb0b75877ac2d3615070fcd8c504a4561eb90fb3879e42b620c510578548ae2be21fff0a7482d9c3c5a15090ad6827142c5a1e630bde8244c5546157d05fe520ae76ca7fcb0a7482d9c80572d1914b65ff2e3ece43cb046c8a5b43f821de8abe5c785c10a647cba1fe98ff4b797098d0ef35af2e10a6399ea5e5c839415e20b6306629a48a87970ba31db28a3944932273516a085a6c133616eb0ef587f6c2a761e07055d82c1c41ca206ea0e5c29144da17ecbb9d88c1c4f7456ecb9a99877c29d971f6704f395b2eebf21fb305398294c16a60a2b04b587dac2cd64ccb05f685a0c3e461f431c285332ec0a60cc304d68eecc3e4544cb850b9632af197350b3f505632ebe66754b1daf5232e12d63f3122995432e3be20c2304129352c3e0e0887064385bac13d61deb05cd87f6c2a761e870a7d82aec137269d10a8285ec41886091536ec5352e188609a2baa5da42c3aca08650f9c832e4ec9609b528a582934ca39514b8b7387ed43dce1d6704f3858b43c5a4d52bb25c3004aa160a5533859912cef160ae50b728257c139e162f32f989ed43d1a0b8d043782b5486661e9eb225c57c429ba153d0e97830bc4bee79f9052287aa455ee39b50aa9877143a665ec2bbc5c2e8c87165e8b0f5e827fc2f9e1e2f13da9942c3d1a0b8d20f850e2e174615030e8182c0c143a17ff0417854bc2d4627b5328587c1c2ade0b8d0b75879fc3ab6153b2c3c57a2eed1624293285830baed17668b328596a22cd171e8d042682e34148e15e70533830043be20ba32ab482114145e1ecf0ef789ed42f5e0c230ad187c1c150e16eb0bf582bac3ab6153b0bdd961e4120a39190fca83284c0f20ad4b385c300419520aa90ac7859dc12ee153d13da9942c2eee1e8d05c68a8d4120a3fe30ad15542ef21616e6b285cedcc74be460abc85c29346a16651cb485c539c102e161730855442e149a5d70b085c5f9c98a24e0b20019582c2dcd4e0b8f0b8259ccfe5560b85268d42c8239460b852287aa46ee650b1310582264a4e62e1ab105c57c4a60a700504e2854242ca26ff30a8c87ecc10e60c7305398294c3ca6155305a982bcc3be6150b0b198d50adfe716f90afc831e47c861e70b3f9c291c14ce5bf2bdf9c7ed4e8b95bf386009cdcc15ca16e50f72856042f0249f30f8f9eda4f3e60c9f0ada9a2a2cbe70a450f549d3caf3e7084d064f856d4c76549f3b5b987ed4eee609cf052287aa4e9e61e8d042682e3415aa169f0f4f856ec3b760bbb0b75827ac3bd6089b0a7d82c1c681a1ffd0fc1969d2e9e762111db98e97c61e650b11945822642a3a79430f39825cc14a6155304198254c6abe6d68bbb9c98ac160e1deb0f0d82eec39c27db0b5b9c5c7cd56609e6b9b9d9ecce2e65ab3052a87ed49ae61e8d24ae535cecae615e70fa693402cae71d5105b8830cc3ca61df3347c8759ae2e75873052a951ccc422) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d9b18a0827c4f74e1ef0a073c57c43ffe08950556820b43baa25b118f0822d43e921f110e86829743ef97367a73382e8492ce0c470e738239c2dce1fe72ab35d59e112a31e0aab3d659c3cce45678ab39e59ef3620800acb3c254ccc827baca4b3c5e34131a5e850a778295c104e08df2e4285d7a9ccf7a670bc6853bc14ae08df307d5e99e188e08e7373a85b9a94cf0a4d358e5c99e14aa77a7263387ffc716a0ccf059e877fa98cf0ae704b387ffcf0ce4c51060b5e19e3c2e50673433c7ffc90cf15673833c2ae4182d50679daf87ed414ce156705239a89462c54fa7bfbd8e4a2ef4f1e171c5a96e9c76bd47a797788ccc2f74f09a1144856e9e10a60c1d05739169ae74f0ba3056a856ec177617bb0b75877ac2fd61e87058382a1c647d45a7840b8585c3be26ca728d385a24954d51a793988539c9d4e17e73353853842ccd4ea7844b8753cb53a1e36b353daa9c487d46a794f58b0c429c21516b553c2b342ccd4aa78ef882a242a8e0cc7056682ae429c2243eb653d029c2d0a0a67052389cc42ace6a250af39829ce2b62c312853d10c42ecd60a7841687b9a814f6d270f9382b5c3a9e0ab92393821346cc67b26a393d2a74137d7b2794319cc9c3a9a7e27043f5cc9e4e7e2c313f13821fca78e66c70f575b49e14ce79c70a739671c148e273138938559c487e273f16185c49e3a9a63fb14318779cfc4f08010af887ffca002766d1cff8effc105a08330619828cc14a61e530aa9824cc3e6608cb0515825ac3a56150b04a585ed4155a0c2d05168798c2a121e312f489cf842f4a2c23059a874d42d0235eb0f0685b0c3aea157505f687ea444561f991c0d54f1e148a58b30ea8942c4b9f20b7104198294c12661f332f489da32f38f61c72ce3c2134148e49c78ab38579c15726a24b0e3c9cc4a2b541c78f0c9e3ec29ce76c726288ed7aed8f1e172b63c5f9cc58d66c7a563951743a7e17df0ada9f6ca958f17bb0bf582a1c79bd62c785339e01cae8e3b5f0ff68205ce98f774704b38bb8c52c616e70b3382134171a0ae70af38291c3bce7bf30f738279c2cda4cd2bba3c54f4502557478b3382614a21659870f9282a947a6256c91b3192e14736a3af504b5855ac3ad60b6b0bb58294c3ca6155305a987d4c10661d7339c887fcc3de61e2b0ab985ccc16e21d710a6e85ae418a20c3132ad8205c888e42470b739d11c76bd42478600822a415521d773b388203ae88f73873a8397e1c3bcd444785d18540c3a060b0334f8855bc13461fa50f83898b42a095f87a8ad821942cca15e70fb385d9cfb3a0c230b549f08411d25554b9c3c7ed4617e33ef0b219e14c110e09eb050387874122a2eeb18bf85aa467f95987b2858291c102e1fff060b8585ce28616e70a9e9381cea0e09670bb38579c2c8633d13c298bbc4ac321f07044385994a84216eb04f582dec2c7614fb15489fc1c3fea1e75384387b9c48464252b843c3004142a2d6b136e877d2fe0f1de72a838279ca60e082b0aa9828cc16e20c513a319500c15aa16150f7354c1e180223a50fe687b9c6dc60a1516b582102ea0f40490b4f5541e2ece15e70ef38cf44f0a62ef1165887c1c110e16eb04f5821ec3cf6640712115381e87f6153d0bb382b9c12ce6a073ed98279ad40f1de71f148f37c3e0e08870b75827ac15d6087b0f3d8908ca8ba64078bea831f4709978078f469001c507a166728859ffec899667faa003c76e4cff57ffb9b3192e14eff6494305af5dfee3a9a1f4d0b5f59fee2cce0985288585b9c3a9a63fb1b3190fec3bcd63fb8fa68579a87f715f10fff88e6cb402500104169d9b477fe083305198294c2aa609330f99876cc15e617f304b58252c2d7217b5297d874c4145a0c2d39f0854243cc60ac904e18f7faa5f708010af8828b42a125e910f188b08c9f1a168104d49cc14aaa978fbba2d8259c3c2e16171daf8214c9ef560fb8f46915ea81f70ae73fbdc205c14ce0a4723e553deed2f609b523bd82954cdb5477b840e9adec29ce5d7ab5bdc7abc11be5f410bc687a34137e0c3d2f2d575eef2f608172cbd9e9ec2bfa0a6722bdd69e42dcd797b8f46965eebe8216e6b4bdc539c187a627b0573939ec2fce176705338291ce6014e7bbe3d9e9ec3d5e5e5b276d8237af4f716e7343d85e3414ce0a473cec8579ac4f71e8d05669f1eef19616e6ae3dc5594d4463140a63dc2e8c15d615eb0b75877ac2a0e15873fde5a1ee90465b910aa9874cc2a1609cb05e5820ac3ad61fff2cdd996ec182e085304af853fc10ce0baf0e8f827fc186e17ff2b5d9a6ec3f7e158d0ae89288c12fd65bb8fff8223c10a6158eacdddc6ec8d7569bba2d8986ecc30971bb8fff9daec182d61bb9a85906ee2be2722120c082db43c266960bb5dc30f43c2d56bb8bc68d42c9c4146bb8f0b9476c2ece52bb2f2d93b6cfae152bb8af882e8cd67616c50fd28219418ca17a5371d825142a8a15090f31876b4fe760b033eb88b0642f1a17bebf9dc3004f676673b05548b0648e76080eb39dc7ffccc75473b8bc692a6af6770c01319d877c2d6770c010ef89876cba76633b8bc887e4494b60af0ae9dc2e8cb476543b371d9d8ec2a067d710ed1856342f1a16870f3f85efc3fd616b10ae88766c15e16e3b85d187ffc8fb5763b8fff8259ccc770c17040e969e4fae15a3b8b328585c148e096705739f5c494b6178d18718579c987716430ae898a8aa8771df105d1900ec2a0617a70ed187c1ccef216eb0ba29274280770c0131ed822a415521f470b8782e049ab67adaa3edc5af43d7a0aff3eb882ff42f1a625b058358f6e180271db0bb285d14b3b61f810f4087604fae2178d213c8549ab3b71df10f449f404173571db9cdf82aeaa3b73c353b4d5876e3cca1565053385f9c29ce76daa76dc5e34137d76db852399de479bd66db9daf8259cd2b57adb85d19436c1736179b042d85bac13d61feb0b4d822ec3e0e0a9b05c385d942b461da315e682d8c16f217c3043882bc2a1b71df10f4485d143be20ba30f4482b442ef20a3b0b1d85bac13d6) (ReplayFast.packedGroup 6 0x1ce7050b82d9c3ace1fe70b3395b1c174266131c9495b3e63aa09e6b367c799cb59d46cf8b959d1d43e555acf8e739143c148e0c67050b82f9cd99e0a6731fe8599ad99f0c7104c28299c11ce1fe70f738311c48465f4f05d09984c487e084d27d391674db315f4f9731825d47442342133078cd449fd21f0704438321c7332497904f385bac13d61deb0b2d82f6c3fb6153b05bd82bec108e1d1b044d858ec29f617fb050387e1c15761d7b35c79ee3c3e4a0aa51e988e6d412d6156b0eb582dac14a61e530aa982d4c2be608f30f79878ac2ae64f8f0bcc82664df1e1767298287ae43ece3cfd286582fb416ce0b7d057485b62df1f16433bc753e3e838e1d66bbc7c2d14f51e1fcd354796f4af71f4cd30bcc9e2cad71f0c0105d182c943a7221eb05b3958e418ca1e65274785d9cf51e164304209063c12c62b8d2c2982ff44aea095919d95063e17465bd305b18b834e9a54e8f8edc9432c3ece510f0b1694f4af51f17d10ab49f672d51f5533060052a3e3cce628f055c9b23ac51f1f170fa78213c2a9e608eb647d143cf11e1ce706339423ac91f09573392855c2f11f0ba70feb828fcd44a082d05df5423e17ce7f0eb047c5e3c169e6f0ebf87c7f9c11ce6f0f86239ec3a9e1f174b0fa58294c3ca61fcb398e5ec3ee61e0a670523820b4938d730faa87824e419720ab91f148763c149e726705d08c4a2aa1f450f0f735943e6cc67db2a287c7ed4aa01790fb66b91ddc3d1a6a0f05339843aa21f1e2d24655843e29ce16170bf3915eabc1f0c0104f887bc413a209b104205983e3d0e16eb0f83830f468416a0f8400857c41272156504328599419720ab90f9c977dc19020a810f48826443b221e470ecb8235c2dae0bd70beb8315c3aae1f17064b85634149a60370bab8245cb2464c3b0f4b82914150a1ea9063c9bd44a42215f2aefbc285c187a0be70b7385634149a17e704738299ce9ee0c471398980dc3fce7cf737bb8739cf6ae17470ffb8303c684259230f83930ec2dd615770fed854ec150a09b9387b5f3de11ee176f0e9b9e3ec3d9d74f78ed382a3c3c3e0a5f0b7f8233c105e603720e35c3de181e1e770abb829dca4f227b505bb5bdde166e09b7051b878dc2a6e74c6a3bbdf8dce76e0ba113988585c18ce14e7233b82734164e1f27056b8583c17de159f0ebf87dfc11be09bf0ea7874f49cae5e77392b87adc199a280caf3bc254ccdae15532db6875ac9d2e087ea33bc92d4142e331b395193edc188e15672a3b831c498ee68850a93991f298ef513705ab5d1de3ad64e96aa3bc239c2bce16e70ff398f943cce1667392b8254ccdae1553232e875ac9d2e1de6a7dbc200411ca14e50ee3875bc173e08ed05769225c163d73b78b73820042be26d370f48826442b221d910b04878243c8e1d97046b85b5c17ae17d70bf88755c3e2e1d3d055c8d42cc44a091704b8820cc18660a3305298794c2aa6096b0f65820ac7a620b6d2e9b85d5c129a34211ccc95864e3b21f0704438321c150e16eb04f5877ac2fd60afb0f438211c2c760a070fc382aec3af614db04ab993948ab269f50a9687a5c11c60ae30b4297282ba6f0aad04ab5b4de142e0c470bf38d42c94ce6f1d0a738559c3a7a16170533984daa26f0ccd26f3584de148e647d0b335f8de3fce08e7261b82734164e08d70b078567c3efe08df391b90d5c3a7d7237bcb39395c18a6095305298554cdafa1d3ea61bc799ce5460a670b73857c4afae0939065c980dcbfae0a093630580de17421e61216b8579abfaf1ce7050b8311c17ce4756abebd175cf3ae1e610e738285c18ce0c473cb38314c12a60a530aa985f2c3a661d6b198d9b904187a6420a2ebd7b5cf3af0c6724eb8569cd8c149d786238739cc6ad51d7a2d89d9043b4a7c013cbe57b5e39ce0a1706338311cf2ce66d786298254c14a615530be5874cc3ad6331b2ca458b5e3b6a1eeea16bc599c199a0c3d155a5b35e2c2e7d570e9e8239c142e0c67062387f9cdead68d7861085ad43a1a0a5d1ba95835e14a615530be5874ccdc416f578ab395d5c2f1a16e6ababccc6cb6ae16e6a3abc799cf6af41c72d4456d5e39ce1e6731ab9e59c6a165966b1abc279c86af1db53dc05f55efcae0ab90b7385e3411ce0c67050b8311c17ce1fe71a859c55a92af0a8525c85c55eb2ce1e670e739159c9e397e57b10b87a342fce7a56a72bc76d43a7d7657852285a143aa247e50bd25e95e2dce350b0a738299ca4ad7257b8da82002a4af0a47242b8311c3fce331b0e738319c3cce0a170ab39615cec2e7966ac2bc239c98c16857b8908599a90af55173a4e82f9cc32e15ed0b018780c10c60a630ad382f5c39da1fa30b3f822fc2be21fff05568225485420ccb05658794c2aa615330ac58292c2b56082d0eea828b463c208b50a8487c443ef96197b78b87f9c11ce0c4704169da5a9d2f3d3123365da5e2be21de70e738279c112a0aad28c69e79c2f960a5304c58212c1196096b0eea8c784116a0a2d0616854243cc61f49060987432912f089f0fff907f43caa17dd0b9597bf43e556f178400857c42b220b910b0485b5c2eae731704ab5ac5e18f229f505fc5cc5e112a0aad0f068232c19960a530f2985f2c2ad67558aa8bccc6c142e561706238319ca22e1666a48bc552cfafa1d4aa88bc29843f421ce704008799c2d021fe73b0bc239cb2cd56178b33820042be2521704c8856442c1216d72ff35485e188e676cb10bccc6ce5460a1735f3831c4109a0c670ff38311c11ce596704009ff9c2dce0a610fd08739c3cce1680bff3d84742dcd5fe784b8820cc14660a530aa9825ac10563d312aac8255ad7cf0c6729f39cd9ae7cf4d793b7354f9ecbce0a670bf38291c29ce4d790b335379e3be20889064491b9acbcf17e70a7393b9af3cf7fad20c087a4c2ad60b6b0f2982d4c18960ccb04d582e2c81cd4ee7a37398b9aedcf77fd1f889339c3d3146e78a8b8fe64effa1d9b0f4c87fac2d0e58d8b173c599ceffa3f110f4c8291c99cf0c012c6c87c1c2d0e16eb0ff582bac1736)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc00b5ffc259cb67e0c29051487a942b4a4e7f0b738319c188e08e70af88799c17ce1fe7050b8739c93ff797f0a845c7fef2ce7b80a8ffc259ca5fe6cff277f9f9fc14ce4a7ea77fc25d48f7e567f05338291cac317aff857285b94e74d6aff84da98bfce5ff0967297fcc8a4b67d62ff86389e9fc89fe0a55267f5b3fe12ce40faa67fd200c12ce0ae70416995ba89ff09672d9f87a942b4a4e7f187185b9c188e0a170e738779c18ce15f123bf8239c2b9a2d60a3bfc24cc2a661d3305298794c2aa61fb306458312c12a61e2b0f339e59c98fe7351065e82af4eacd797f8499874cc14a615530fd98322c12a61e2b263f5f9feccb6158d0bc685afa9cff0a670523919faacff1e9f0ac685c7a8cff0ae7381f5e9fe8f7e0a6704b3929feb67e16290f52856942cce174d05239b1fe15ce547ea63fde59c6a167fc0aa3fdecfc11ce1e6706238319c17ce1ce70b738579c5ac2178d0e998554c12a667bf0ab3874f4badd67bfbcb3953428f7f094d04b396cfc10520c290514858a43d4a15a505338291ccb7e16670573991e42acd65bf8f0c8599cf17e0a550e738311c18ce68bf0499874cc14a615530fd98254c3c5662bf2c918799c3fce0a17205f942fc2ece7f3f0eb358afe18020ae50f7282bdc3f3e165f205f942fc115e433f04e75e2fe15ce7b3f0b735a2fe2be20be7047385422a17f09533cb396e42817f796722b45fcfe168a4c3aaf9fc22e440016f3f8b9c91b629e7f725725335dcfe155a08950e8659cfe15d60b9b37655ecfe3c7a63fcad9fc214c15ce5e3ea59fc279418e9733f9f56877c2a67f59e53cb39475a867f164305a2857443bea08fb0a7d873ec2dd609eb0ff587f6c19760887049d901e2a27f43573cb3904fe18a67d7d04a9578fe102e4e3eb71fd299c39bd4e3fbc87829542a7a17e73d1f518fe5efe1570bd1fc585cb45e0c67062382f9c11ce1e673e1f508fe3f6a503ebe1fd617cdbbe1fe733ef910fc29ce0a47341f510fe2a2e08970a70938bad07f166705669c0febade1566a81fc2b34b8f65fdf1838911babfbf0aeb10f085bac2a0e1f0711f859f7e29ce556f05239cf7c14ce45df2eef5cf7e12720cb92d448285c39ce41c6aeefdc7ac2ccd6ddf86388888ce2be0a173cef9177e105a4802bcefc7f9c148e0a670e7393b7c130a27310ab39829c6efe2c312e0f53b7e473628631b318779ca0023bff3b36820cc18660a3305298794c2aa609330f99876cc1456096b0fb58274c12966f5f13988559cdf621ee71bbf94a7458621d6726cf9b29adebf08010af887ffc105a17b533cf830b4145a1d35059a8798c2a1217c533f285b0caf7a1f1105888270c17da15750b40877a42f52381b2aaa83042e2bf1de7050b87f9c14ce14e72b2f82ae4148e6a250af35597e971a1567292f8739c970a7c5f04da9094c9005525f849c832e439ce4f8ebe2fc739c88be15270fa690804158e0b392ba35117ec7f656190af35617e1742436f04da91dbc18e20a4705339de7cc7f615e737178908aef3f5e9d23cf8779acf3f79ef0af851e7e13ce15b5055693a7c12720b2526cf8739c2ace269f37f7874d4b33d4d9f9f4f8908ca51a529d0eb3854e4c63d599f8af88594c12a61e530aa9822cc3a660a2d0a84878c453a94e9f8af88908c3fce1ce7050b98a7c6fca6fef0b298254c3a6a4deeb14fc30042be227310ab38ddfca53a1d672e0f94a347e221e993a8f9cc7c17e21e31338f8294c1066521f0ab887f043aa208410b3485d9ace3f09331f7a925bc138a0b6705f487d9ae63f431f34f798c7e8db20b66a18fc57c47a62176b0fa985cccfd21751f840082084ec3e6c1f0f9282a947a623af504b585dac2d020a530fa985904106617333bd75d87e10020c010f1887c44a43e0b67052985fa418a6213ea90fc200415a608332e9782582b83f168528535b07e10025fef0499874cc14a615530569820cc2be61e0b0f79825843c82765713bf85d9abfdf7e910af85bfbe2be237e504c28314c2ca6095305298794c2aa608330665874cc145a15090f18855c416ea1e0ca6f7c794c2aa608b30e99875acf3df0a2d15459cf82d3df08010af8830b4145a72ef0a84896c42a660bc50bbe8794ca4a20bb304798270c2d8615d90510857a2e5df08010f1887714139208b3065982acc2d661e530aa982d4c3ea6158b0ab585ecc39e6164b0e75877543cc66bbd0bbe858842b2a15d904898270c2bd1476f8a738599c159a243f05338291c484615653c3750dbe39ce0a1736b7575be157273e6b6b7de9bcd2de082d2ab7d58bccadf0a6705238579cd7961666b4b7c20b4c2dd496f8af8854243b8a5a50b0b7c7f9c444659e51bf289cc414ce0a470af38559c3e9a4f92bd37d200c29ce492f2437855944e620a470ef38299c3fce1ee704c69659c6fca16672237c2b34f0df35df173f899acfc5d486f8ff399a9c18e2084d2cb389a7c7d3e0a47053399ebaef5f15f104d290abacf5f1fe732c69659c3dce08010af894a743ace1de70b338279c155a518d3697919b416da15530be587f2c18561ef305f982b2c14a61e530fa98574c3ce6098b042587aac16e61d0b0eea9f2bc2d4a15393997984bc2d0216412157c28b4ea257caf84009a2bcf15e0ab5045a855f416fa16213d975e2be2be21f113f485a2be10021599279782084e65e16810452829043c820858a797c2ad4116a612f0abe85654f65f1ffd2a588b7fcecae1766b997c2004104208910b40878c4ba5f16410ab85b4be10021e930f92826947a62156b0f29822ccb30a25b0a497c7b9c2bce1f4d23d3584be10021621346b5f8be550226410efe5b8be5de23bf0a717c225c1572662eab17c2b3489d5662f844b8545c159a4de6ad17c7fd43a9a14e7254787864cd9e09390ab2832e43e723e293fe7900bc174208e706338311c3cce1ce7050b87f9c17ce4f8ea017cc4a448457fcf85238299cf6d608e70f338739c142e0c4706338759c3fce0be70b3395b1c6fca0c5304a98279c14a615530be5874cc3ad641813df987b9c3cce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e62cfd0d98844d8ad200d7d0c74cc2e6615530fa9878acef62d3010bb59144b4f431ff56a108585d8741fba185daa0a83774315b10f7876e8612661d330b998294c2aa61f530435878ac2ed650310551a68041945c3a1f25082ed505420ba148d0856945ac209330e9985cccf2fe0a530aa987d4c10d61e2b0bb5940c415460ca32498a6804d0ce082d1daf8559c2bce154d68d0cd2b5a28191a18fff94cfc105a2e931d99940c490ce1fff060b8559c2bce154d1d568d2b42c7a4c831f8887a642ece297f3d6887d9bf5430c010ef88d4d429e20ad10f6888dfc2eb616eb057582e6c10821e890ff483094597582a1ce508b584f2fa2e9328186728612661d3305298554c191609530f158ae4ca0626814f250fb484127215650b32a028417421fff0b73853842ace0c172d4496ac42aa61d330415875ac5ac224233720602873a4215671211bdc83be431fff6990897342dce0c1717198579bee431fff0416acc845ac21d330aa9878acf53ad32112e685b9c182e15e70bb3828f42ba27b6312c86cc872642d32185a6981f326431fff0b738305c2ace15e7051e87ce4ad9e5420ce90c7ffce0cded218b7382d350a4214e11a5689734127a1fff060babc056e822e62c290c7ffdac4230710575857ac2dd61deb0b4d822ec3f36158718a08559c182e380104f38908c105a15e741e085d9dec422d610e9998b44f539f621cc80af0044749d62192e6877c417461fff060b828f4105a15e76c208a3954b0215d14d80be804453245e30b4d87a6c3e8a17450b75827adcb020b630f4487f6c2a76163b0a7d85fec541e15b974a0750863d1a0c4d0fc6bfd041742f2c15410ae0862dced8218a708559b30431edf0a708233b50431e1946e08ed7c2c2e30a90b738c1c4147a0aeb0f75857ac17d616eb04f5877ac2fd6169b045d8541c3a761f9b0ac3830ec6282380141e085d9d678217992c95b9c043ece2d610e998554c12a6fb00d9e0c759cb56215530e998542c5ac2ddc0c1e0c574448ba1fa522f1777062ece48eb24ab8bc042d8a90c0c6e0c2ce43a720ba30fff8c2a42dce0c170b0b82d9c3ace3071051ea1c0415d615eb066a823542dd61deb04ed85cec117608fb0a8385e1c3f36158718a08e005958296c10fd28331416c614fd1fce82ff32d831df105d185d943c4a162505b1959ac3d121e7d1255856744b91cac18ae882d14aac5f2c1849c8559410ca16651daf82ae419721f390b738585c3ec23071057587bac2bd60beb0b75827ac3bd617eb0a8d8316c3a761f9b061d874442ace30a90eb396ac42aa61d3316b0a43042ba22ae2c860c26e4c8ba6fb90ad88788c2a09ff418fff8d2b44b9adb41060babd07ae820ab90467acd04189db741dda08abb3ae8330a90ab385b9c2c2e0b3d157691e8d768309d12cc176d063c3216170f36b4d043ffe0c170b73acd06147a3918e9a0f95051c8215e70fff8eab448460c171c0085b9c147ad84104f3857448bc60b4510f5b96046e4a0b66f2a0c7ffc182e15e75ca085b9bf28315d135d16e506147aa580eca0e8405628215def4a0c21b42a8614f9047c876747df9b1418eda944fba283163d11bf87a642d320b2f0ad8ae103fc830a83044182fb43cc649b105be82f14cfc98e418f438b26460c1b6418aa9878aca06196418400828a43d4a2d610499874cc2e660a530aa987d4c16160c8b0b65821ac12a61e2b0bb5940c419460aa33b7e966c417da0b430f2e8798c3caa088304a083053e8830a83044185f2c14a649b0f220c24f446fda441843597bf414d584418f418d26cff59b84193668a5fbb0830a55040b8fbb54b02f981147298ff443d6242350206410639de15b50b776810611ce0be74ac08785c13ce1ee70f338285c39ce17670ab382d9c3fce0c4706338759c2b261e85052287aa471ca0a290b928b584126615330e9985ccc14a61e530aa987d4c3f6608eb0f1585dac2c5a26c50f319fa4c3a3249310bbe8244c29d2152336b4656064b9ae581c2c091e8b4b033b65124c91e8b0b032d19110e7e6073302888154c0766062b26e080ccc0c215476ca2590d4c0c28f5dd020ba30fd283315a9022d417d0082d8c2d62169b0bd685bac1636165b384e7ba063be20ba36640874242d6282810a8a82745510216f10b758266c2b360b1b0b2d8781c3d0e1deb0bf585a4470020b070bdd8d4843daa0b630fca8c0e305030c01042082bac2bd616eb0ef58b4ac46e9cc818600b7c04755aa4810420752063be208c5114c87a2349031df10a8aaa2042dd60b9b0f448284416d228ecd440c56ec16d25e6ac440ced7d41020855051e897344b21e081ad9f8785b41031617040b87ffc182e0a3d14b677c062da209d131d87bc0613a21df4d780e3c04147a58eac780c9734147a3698db80d6cfc10cdd701b35e9e59cc6ade701851e923acb1d6aa00c380c28f56401fb018639878ac4d8a215ecd80c55345a81eb018af8823d417127e930a96856d416d9d3018f15b30032603096b0eb58294c2aa6086b0f15a30037a030a830ebaa34042aa60acb2442be0031a0315f10e99853ac8cda15090be28244c3afa153505f685834df7a162acc80c56d4cf6223a5144094053120316830641ac406118617431a8b644063ffeda01056f684065766de00e080e7804a67e1fff4c0087a9bbc03ae010b7367806168e1d17299f6b806188ef600e700c21ac7ca60a6afb00c319ca67db601a2899dec3ac030ca304358294c1196096b152982433f403154d114c9ccfbb4035b3f04ef6680619861f432c896a807e402307139d88759be403fc010ef36c806119a7ecae900ceccccf623253065185f2c68c24512fe00c2d3454fdbc018be5820ac14a615530515b300614d68c0193628328be803096b0eb58294c2aa6086b0f15be0044d8a5dd0fc00c78ace97a77b0ec00c56d42c4d9801ad9f87e9bd00353e306516a0061802377f145894a34586215d504ea85a643c2a2a3ee000c248cd5fe51ff27ff9cbfadfff37e5276153ffed7fe5bff04b389cfc148e0a673a8056ffef5fe) (ReplayFast.packedGroup 6 0x8e90b548a5fc5fea2a0d501887a349d09a0318f3385b9c16ce1d670bb38785c3ece1e8505229a1f39fa30b4d5be8abc03efa347a35be8cc1c4147a58eb1bbf79f46167a14e112e6b9784695ab740dde8e6f443b0a8c10cde8fcb4412ce1fff6ee8a9744170a1ec70ecb823dc2ede17ef0b0f8247dcba25b3f0e8f777463ffe1ee10f2385d1c138e17c70b938269c174eb70172e8c248debc1a5d19dafb8204124615850f42831343f1aab516d68b3b45a3a209cd0ecfb9b43a3a3bed1736882c9c11ae160f05f787dfde221bed185e387e5c15ee0b6f0b2fbc4439da31e910b2382c5c172e0cd70febbc443cda3d961065387b5c3a1e1fef0abfbc343b5a3302d1c168e4f4abc6153705dbbc443e5a308010af887ffd59a20c810540858243c121d170eeb82f5de8a25b3f041b6b3466636bf510adab034412461e270bfb87bbc3a7ef8d0e268c21042cd2313efc68e410417eee8d15868822dbd1a3161d06538575c2f3ef0d18f7fbbf8361a3155754888327c113ed80148f07034676be09672d9f82afb7ea3dd514608856143d0a1e670fff8239c105aab517a2882e9c3fae091f0fbf857fc3e9e16df05df82eddfaa215aed5a8c7ffc2f8e08570bb78567c10be0b1f059b8213c3e5e0a9f7ea8c2ae429c2ec50eea8c295584a2b5510ac2a65443eee1d6f72286d5463ffe8551722885bdc10be5b3f0f2f615463ffe1d290f8796cfc131d99518fff8248c3d0a0c85191982e84105ad6517228874a42e8e0b17047b82bdc2c1e1d0f0f8782a3c146e08770ffb855dd64a20b76eb28c7ffc3eca17c7042b85bdc2ede159f0bcf8217c14be0b37054f8213c3f5e1f2f5928c2ae531c28ae10aa687995f281c2518af6877b5c8a1fc5185518328c110677bcce28e6385d8a30b3d79b06b1462b3617eb0a6d88dfbe8a30c470633bc443a8a3179d042e832d3c8a30a550623bd645c72293910ac28777411ce080169c88280c12060c6305eb87db439da36cb04168a56c10d60c6b0b35879ac14a61e5305a987d4c18a617d304d9877cc2d161e333cb38c52c2eaa0b550f16877942d021f5105909ba842e320ca5059c9ec03a723331b6f0064e47db228390f1c8c53dc3c1e168f4f0060e463ffe15ff0eeb8287c16fec100f6c8f244512225b3f0a8fa8403eb231fff4948b164429ee0a1f2d9f8547b8b230c010fffa3a4411520ca90e8b873dc3c1e090f0b878223c2d1e1e8f0ac7831dccb7659e50e9e82ae58002082d0407833342c6e72572cf663a4676bef691e48896cfd122208375f08a4184e8ee32530aa985f2c3a960acb0529824cc109615f1055f82ab4112ab910c948c20042be21fff0491bb4443d2209910ac887644172216090f048791c3a2e1d970fcb8235c3dae1dd705eb85f5c3e2e082d055c8755dce221757618885534faca0ba10b1ea1444755a34ad129591b642d324c83064b85aa452fe1697047487a5c148a15970f6287a14d62de7118ffa8c54d9c023d532818b0c4566221e85064287a5c2b2e98e105d097b936623d6010551bf445c62345131a3a82db3862309170ec29923bfa2308c3040682fb42bca1e54f688c285dca21ad11c2888eab4695a16990f4c9320cde7e5c9cf288c2f9c11cef110e288d40c4edf985118aa6858f4f109b9118416831d42c1a53550f066a4462b6a08bee488d6cfc11fd8911ad9f82ffbe22315935c086c447b8225a8905238599cd0ae50bf3c5f604462c420821045a6f84614ce1fff6608b684439ee090f0b878223c3d1e0a0f0ac7996ec18ee16370e9e82ae42e9ac000ed08c7ffc182e17e765086a8462c7a4e84e508da19c29ce08170f0b8214d842208cf6e088253b84231d3d0b0bb00053822dc11a3df929fb38230ab70666820b42d7dcc118b14a304612cee0811daf6d04646fe175b046d85bac3bd61e87058398f8c5e01b8118491bd7853023a8110ec2b20435023b0116408c599c148e08174ef06c04618e2162951f0820b5ffc2b7e112119884bffc3082d25c96ff863f761feb0e6db9103dfc31d8558f0856db9fc30a8d0ee487eb3efc3088324d86df86ac2637e506298254c2ea60a530aa987d4c10d61d6b0a9589b14ec61abe18e9985ccc2aa61f5369809dec5f002176b1e9968f86176abde17dd060f877742163d1a9a6f7862c5259e5392b6778612ce0ae705338539c2fce91e0faf0c259c15ce24290bf3aa783cbc3c5e105b288ec38bc32a910add85eec2dd617eb05758566cbc1da9e185338291de3c189e18a8abbc03e3c314e758f0c31c4102e91e1e73087a942b0a1e850642ad38414aa0bb50626bee845d260ba13433940c476be15676970820b42c2eeae10f328779c2ece15e70aa6be503d5c31f670bb38579d15c3163d74708553566c1d2e18ffaa41848cda31530aa98752c1596ace1065f82abd31c21f66d670c2255e9c24b3f0f2a7d386ba2642a0da70e0d843feab8211daf9a19c2ace161775b0832bc18de98e18b1eba38618021df1043688dfc6a6a175b0fad8236c29b616eb04f5877ac2fd60aeb05cd87f6c3d0e163b055d877ecc7c63141376585b342ba214f1055887ac43d1208410ba2859a4a425eb61859e85d9c105a15e779b0c23349905b36191bf85d6c29b616eb0bf58566cce7d83618fffae085aac20a7f056f85d3c135e0b4d1a56824f53a42237eeab0da19c2ace16e70ef382d35a34185618fff82b7c29c2174eecb0c7a343b1aae6110359a19dfcc2d16170b08253ba2c30b3d60b0b85864b9a34ad57a0705862d5e4c831a6c7f9863ffe0a7f0ba7826bc695ae440d730f608440d5ce61d3d08f02564c20bb50ef3a4185d4c22d616330c24cc3a660a530aa9821ac3c56ca60f530cba4c7666ca61a818a29861946451305516c9863bce082d37d8a4185e0c2ac611d99919b42aa61d4b056587cadf0c1ac6196b0824cc2a661d3305298794c2aa6172b04358332c3a96f861863a9744c3ffe0ca32ec987f7410ba26510b067c1875f422d614fd074186119a7ba2c830c25ac2ed60a530fa985f2c2e662d61192977e86185a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xca365c4a2e25be421de6d7c4da19c13ce16670eb382d9dbb12637d1bf289b14d1ca4ab110fb7ee27c71295890ab38279dbb1271ff2f4d72e27e8827facc5c4c2ab5c621f38984359d1d414d5d38986238259dc7130ae705238299c29cebd88fec4ec7c43f1dbd898bf3b9623bb130c5304a985d4c14a615530fa985f2c10d6c488eac4c20acdc4195898f0ca5bc3cb13898905f38739d93121e6706338559c2dced7b13cb39b18393131e194c446262614aab8890e7382f9c18ceca894a44a3a242cce15e732c69eeb43cce1567134faaf8477458e898f7387ed45ddaa4890ab38799c3bce15e73a3babe84ecdaf40133108554d6c02bc00e544e5225451208cd1db29200c552192898fda8bbb4ad39a2898ab38799c2cce48030f738bbb456621de723829d1dd5f42155304a989a7c9d8594898fea8799de8a1a48985a68c4a389131d6b0a9589b152661b8898f0c82f9d31130c676d787a2263e16084b0f55b5144172a6b9304d6822d3211308e70623ac7c341130ba179847022618020ba30bf49bcfda1e208410bad87d6c11b63801058a85bac13d61deb04b4831f417360a07055d82c1c173a0bfd18a09ea3429fa62f90bb27cc263ffe9d0906018318c14c615a705d387f5c3dfe15ff055cac7c33a131fff6b04832651c12b5090b1e8287b6a131fff0e73a64243d4e1f0f05bf873fc127a1fff75f882b7b32130b3d588487b842e8e17270553b4fc362130c47408482c5c19ae09d70aebb0fc302139e09054785dfc2dfeddf0cf04ccc6d63e21f3d0e87aa7c31c130c4d5df882cf479d9d6098fffb4025d012da0905cb8287c3c3e0ab9410476827e4120b17042b8335c13aef4510f2b7c82639ce6867410485bfc151e177f7a28858fb041308e70400857c439cef4090f8082424114ef45106137d0270812c4090f9e8743c2afef451041f7102617ceb1f0c204c7ffc3e1e0b7f0e7fbd144187de8098ba38271c2f8e17270553ac027e8a20a26e804c7f5429cedbf10626859343f1abbf1055ca1fc51fe2b7f12cae85384104d8ff1a2ae8538414adb7f185d1b1fc42d7a1cdf1f35856db8fe317e77df861fc7304217b6fdf8f5dc440d5bbf1c2b09b78bb7e30c4755f88ed7bd7e3c6f10f9f6afc61572edf104738cc6c148ee3f0e9f8c209d8de21e26f1f8c585c14ceb1f0e1f8f77c563e20a5763788555bbbe31edf6378832fbdbe31f3d0b538575c3a1e1fef0bcf855fdb3e20aeb0b758541c62661fb578f88737bb3e32c311fb19b8fc2b6da9f1859e8737c189af1f1e37885cfb63e314e74b78747c63d0a237f0b97787c618021e85064285cbc2f5ee4410bad87d6c2dd609eb0a9d858ed89a21fe90f58878132de317e76d7879bc63b0a0a55583871bc6c6fa503158d87ebc62a9660d70ea576bc639cec8f10f4687f9da5e2aa1155d88248c7825d2f1859ea73c50aa209230ec687e34705a0c0f73e887fdb39e3e08104918564c2c9a1d8d0fc6881adc9e214e11214793c64852e8f16c78a47843bbee7d105ef763c62cfead1105df7a3c63f6a58eb5400723c730e20a176cc0bfdc5c101d0f18f438561c2dd61deb0bad857acde7dff7184918799c3fceaf7177b8c7f55e8a1af71cd38badc5cee216e70f73b5dc65862977190b19c56bcee31ee775b8aadc43b0a1e8510c985cdc3f6af870f5b8c2cf5bf61ab718b738599c90062eed04f39245c8d9e4f0f31bea05c4ff5a17cb04158294c2aa615d304998262c109608cb04b5829ac3baac1711558aa5c42ece1d51422087a0c29eab53132ae6a5c62be2b41105b39e2bc145a15090ad6830b475e1a171c0888200382e30aad4a38605c62be215e7063a8acc4142a1de70b6a919b4155a1f150aa99463416da0acb0be5858343c1a0a530ba1878c457219a718f73a8ec43f6a0b3d0a70b3f445dda569d0ef38579c13ce466d3b3691b3c155a15530be582b2c14d60a530ae98212c12d6a4714a38ff144185a417cd238c7a142ece63e328537e1c646fe44311bc685d6b30e30a55050b87f9da0e2abb10ac9a7ec360e3d7b1279f741c77f62d981403896cfded221e3ec038c799dff63f4510f736fec63faaa3b0efd8c285d3f6316e70f33adec4827ed7b10ec2822db6f634f3f0b3375ec618a609530ba98294c2aa61f530be5821ac3ad6152b2818a4cc3576385512d9f82ffd22023c130fdb98c75d8627256d1d8f30c5b302b6b10b52b82041246206b050b858f4d5fa16e70f33940c5d36216e77b58b26c53d6298e10ef38279c3ecea44153587a6c62dce81b164d8c2e847ec691b11bbf6c6c6c6fa413f60d8646c613ce66d731beb06c683fa76fcc0d8fdac53d6217674b188779b3d63154d42888d2b4755a6f3f15067dac7856215e6db58eb0c5ec620a170f33b1ac34d630ac3065171ac7c10209230b738759d25620ba11fb1858f46efe09e7336b9abf483fac510c958f12c42c7a8cb16158c279d0563637d52209feb4a06217cb05518328c14a6ce30c658c30043be20ba30f42832142ecec5310fb3712c62bce163d545887a14190a1767599887d9b5163e331439887d9db742bf310bb38279cc6fa5031065182b0da6621de6df98c2914f5a279d128188e24c1456162b0f158294c3ca615530f058772c3ad68e30c398dd5956662176765988779c8cdab6414b1872cc62a9a3aad14bf894ab66639c516998c553499059331f40082a8bc663086b0635829ac14a61e530aa9824cc2b96096b0f658542c105641bb30c26d4c62f3a1f9d042e8228c11063960e298fa38558a2237f0ad885d6c11b616eb0ef582bac17361e070f4382c1c62825a117d5087b4415a21623042087a2416c61fe93c728f1e39c630a837bf0638c6837617a4fb18c25f5c102fa310b73658c68cda155305358328d12020aa2fd18c285c3cce163d2a4e85d9c3d0ad23105d08fd8cfbfa73b0e918c279d4882637d2818a110415460ca30af3a24050a221de6f618d04fc157dac318f46aa8439863169304298e0043d0e15870b75877ac2eb615eb1fb1858f446fe5f3f379f85a643d32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe219e10c826d57091c219ce0caef443dcdfc19859eb87c446a6d1f0ce0cc7f558551ec1984918259cb67dcc19edb4830a4145216290ad28285db9d21fe704b387ffc182e1ce70f33be7a4102e0c6757f485f9c6a16161705238599c29ce0a6705738785c2dce08530a9e908fc4845efe9a4ff857c35fd315f10bf38291c2cce161706238539c14ce0ae70f0b8542410a615330e9982ccc3ca6155305a98312c12a60b8b62f485b9ccf7e686730538559c3faa1d3d2eb7877546efe99c9342b8fd8c7e2209e73ab3896c42efac08905b3717a62a7a423f30537e7a6136a0c67052385f9c29ce0ae7040b857c42cce161706238299c3c2e15090429854cc3a660b330f298554c16a61dd306258332c1716a6e90b7382b342a7a4cfed374c2004f2fe15670e9e975bcd0ae60a70fea8775413ce7567055682254116a25b1060985df43afa773f04488308447a1dce98ff387ffc182e09670633825b413ce1ce70f338205c148e0ae70af885f9c2cce161706238539c14ce15090499854cc3a66173355f08294c3ca615530fa99a19c2e56086b0665878ac2ed6082d3e5e87b9d2c82a7690b739200d9fa21de6d3b4c2ab4185aa64912d885d0cbb25db6986338585c142e1e6746088248c3fced368d9b4f02a460e1d369d134a35a4136a0c470e73b42a429ce09671daf8205cd0ce6fb141548908b1ad31ce771348279cdf5a0c470400857c5291282b12cb3bebc4cb1adc693fd691b3c9e1e650f0be58294c2ba6093304c58212c1196096b0fb58775582e22ab17b34a85c4184215ad231f7d9a6100215f10b4085544128215710a7a828b59c62fe410a848328c3e92e888d534c7ffc2b8e17970e7b87dbc183efd890b0f789a6188ed0a8d134c311df8d1c269846382ae52111fc698e73a31a476bddc698435829ac14a615530499b562318d3d7a95bd48259de0d208175c348293dfe9215df12119feb370d388690fdab21a42c9ea2a90627721a7c8924802c434c539df951f0698f0c8205c3be20ae77fd4bbea41512e4a905137fea6136a14e705238299d2b11efa98533ac7c4136a14e772548908b6f531fd5788875ea612721d65043282ae43e720a6704b382b9c148e60a70fea8205dfb526867335ea61242dce1fb54e248539c2fcec0c905b37f6a61742c1a90ab399af557c2469d376182b742dce0a2b0b15878ac29ba1fb505298794c2aa6086b0fd5875adab1214e7759485f9d035208130f318220c1146e0a90ee1706a7ae021566c0d4e6aa5555216e70ef8821b460e21eeb05f5931ec13d617eb0bae82d742df608070fbd859d43bce0b4d67f0822333553173725de82adb555316e7183887bac98f609eb0483873f32553569d04668f7c345531db5415870aa63cce82a98e73bf2a615cee4a90ec2856142ace17e750648291de95372a3605482cf48d4ea470f254f50a5015217e77454b5c046a16a08941588593bd15316e760548291c14ce2c311838b78a3a15366bd55f0b38a3c15308a30fa1b7e8381530a3d4bb8602a71e52cf290f9382b5c11be94296b808753b9e5372a36a2463ca614aa0a3d69c48291df45217e71776b78a42ace66bd55f0baca549121de6f594c57c5e8020a6d0516830b42a121e630be285d0da6021553065985aac29d60913040087ffc13ce9e490ebeaf404166a1535045188e64acb6086b0635859ac2d020a530f2982d4c3b660a2b1640874ac14e61de9136282fb42aea17a90e8c8327416721fbcef14c559ccd7aabe10b33b38a66fca289b1dd1820cc14a60a2b04b589b146666249b118d7e8a614ce1df105d1bc8a42f9a2eed4ce4a5dc56851f229e91485f9d2ee1d2298ef882e8df8521dcd1776a67256851fc29d61485854186a20910bf3a672358531e7b04f587d6c3b76b4299ebf85a63a85317e77214650a69cae9588f214f20a4148eb8290ab39ca8d4191b8298ab382cf42bce0a676bb8a4f239053f0295814620a734929848f814c28f52051b0299776a80a5205316e77014ef32413cda029cbb8a2f25e992b7e10523830043be215e7050abaf242f2208510fab8265c3c9a15430efa823ec29f616eb04f587a1c3a0e367af5e4e4f243bce1e4d242e62f26148e166705339ca742bcd93c9850aaa724167ad0611776a5dc42daa3bf1159887c543e9a1e170b338779c13ce0aad4ce4b67243ece0ac37e64a1b245c7e1766ece4c97bd039199c98bad8de34a519a9c98ab3b8204147a928917768acc42ccef4c90ef3687264846cc48e0e4c2ed5c8a181c9c76485bac3d761e87062a8e00411ba528d1f8863b262eb61699046e83154137609eb04c38e004492186c98556a6b23f593dac904f36eb26119a8cc8ed64c76d5cde19ac98e9882b0d15925593043562b26bb2608a306419b44c14a608330b6585f2dd6021570fe64e73241945bcc98edab7624e3fd9cc984358294c2a9608cb368063326147a7ba2fa64ebe85719226c50515854ac14a61f53041985d4cdffdb8c9cc648df94922598c986298254c2ea60a530aa987d4c10d61d6b0a95a2983c193350b5044683274112d448e064d9af557c2b748ffa4c5f2c10560a530aa9828ac12d60a6b7c0089b146665b7498af8829b4105a0a2d0616a61242a1216e70ee2a79243bce9d4904b5855ac3ad6930105298794c2aa61e4b2958823cdf00231e705be825742bb19d49840087ffc3cc6de490ea187d0c16860c130fb3be0042aa60cb30a798762c1496094b0eea85ed463ce1eb539f0857643a4208e920c98e2ec3e16166725de8294c6fca7be2ef24c7ffd1c919e498fffbd0043cc617434724f4c042aa6094b0a7585ed42efa0912d324c7ffc3fbab101042e8228c3aea160ccd24c314c12a61753335e8294c2aa61f530ed5821ac3ad6152b1362946c415460ca3331894983389317e70a73b8205989309230b0bbfec43faaa448ea24c291c102ea448f224c5615ae01a449ec248561414ce68675c24e56242acdd8498533ba1233093796736f07a127f7120939065c87ce55f1268676ec48279cc6faf38938ff89b141546) (ReplayFast.packedGroup 6 0x1fff468cbd26545720c4d0bf3bd9e4170a09c705cb853dc3fde0a1f0f0fbf2e413ddf679cb5c8ed7d5f72ba797d3c8791c2f8e0ba74ddc7e9e7a4f2ea78dd3cc765c2ede091f4ddc7a9e744f2bc7905a38745c2dee168f6edc749e6180617d7052fbaee344f30ca70f6b85e7c3dfeddb8de3ce3465e93209230573a8ae4189a17e7683ca11e5d7720857054f8ff3506b20b1ec23ce3465e9320ae7515c831342c9a17e70feb82efc176e83590b6f741e71a32f499049182b9d45720c4d0bf387a443aae55e341ac8315b5f738d197a4c82b9d45720c4d0bf387cf4154e09d705878207c2dfe15bf486c8537b37730a4775dcc539d1a32f4990573a8ae4189a17e76edc8591c168e0ca70ed38249d21b21fc6eedcc5f9d6b7217170f0785c3c3d1e9ed9775c6d6e7e932a2b90b2685f9c14ced9b90bbf85edd3db2ffd8ecdcc5f9d53729ed960dc6a6e71a32f4990573a8ae4189a17e70abf87afd21b21f5ee0dcfd2654572164d0bf3bff642b6eeeb9c68cbd26545720c4d0b26a00e5c5b20cb6cb5cc7ffd1a32f499049182b9d45720c4d0e9485d1c162e08f70b078743c3e1e0a8f0ffb8e0b506b21ef6d15cc799c39ce08e76e5c7f2e615ce90d90477772e676be17e70ff38285c17ce8d197a4ca7ce50172d0b90e9b85edc196e15170adb8251c122e1637716ca7b658672ea39521c85615c471d0b98a73b3ce43b4e17d74f6ca00e301731df1054485e9d9e721546cf9cfd2642c521d85619c73ce7e93215930638b4ce43d4a1585490c8291c1002f49905738259d667217010b238329c118e0c275d0cb09a366730c67401c74ce786720a4706338311d3db1c33986338311c2c2e09671daf82e8c2fced5390eb185a9d007282390adb754e7e93215937c9cb80a4148e14e7409c7e4e63be2f4990573a58e59c720ab9589c82a2584720826d89ce346415ce81390bcb857bd28b214eec09ce346415ce8039411c832dc2a2ec0d90b9b738e71a320ae706278331c3f1e8c38cb1cfa8e5b4720cc70fc78225c149e80395a1c768e615720a47451c7a8e7e93215930feab07231473a239401ca08e5f8721517711ce47643e6da239b16baa9a38473dc995804608e77872d438fe1cfbdc5e931bc39c68c82b9c14aa15e7040b8299d81b18c39844bb83643c9db439d21ca4763a87316e77a4c8564df591a439fa4c824e415723fb30b0b8205d1a32f499049182b9c14ce686712148579da6b21fd562eca03642dcd803984b3bff6614ce1617040bbd264124615930573b776597b297d9055cba9632fb3d3d97a4c8248c2b260ae70626b0724149e95897064826d54391cbd9fa4cb4f6414aa0c4d6ca074f67e932a3d977b88557b47b38d197a4c82b9d21b2f4510eef7776615ce1fd546ec8295521b2fd18c6ecee76412720ab90ab3bd2642b0a16e762ecfd2642b260c4d44146e767e932159344ec856142dce0c4d70146276615ce91d906279ca8d2b1191d9fa4c8248c2b260ae70626a7064136ac8f10ab367b6610521ea50ad28b58412661d330b998294c2aa61f530f5987ecc191609530f1585dac14cefd19040b8585d05b2949904b382b9dc1b216e6f16cc2b9c2c6eff590b9b60b66d0ce322904b382b9d18b2f4990ac9a53643d1a154d0b73b19843bcd94d9fa4c881ac2acef4990ac982b9c2dcedba16330940c43ece1de741f082e846a1676fd04f36436611cee0d9c1ac87f9d81b30be7406cc285dfeb31e6706238319de932f459049c8759410ca0ab9065c87ce47f6632290e73a3465e93209230ac9890a4d0ce16677a648779c3c9ac359051e962f3a6b3f49904918564d30221ee6e1acc7ed54531835986388233538b209390ab2821942cca0ab9065c87ce4147a1fe70f3382f9c188e0a170e738319de93209230ac9b256525529658e4acfd2641246159305d08c1c415d61eeb0af582fac2dd609eb0ef585fac2b761d3b063d830ec3ef6e6594d2c87ed52cb3b1e10f7379967e9321ea516b096a24d0ce1d330aa996ac334b3aa5934337a96763c20a4ed52cfd2642b0a8259050a82b55c4b2cc594860789663cea17d50fe6bf26304b3f49904918564d9cc21ee6ce2cc311c3cce0c67462c731662ba27b62c62cc7f9de8b31ce705f38285d28b382990fea87ed5a332d8590f46823355331d859eccca216566d29289059e8559b10b30c010ef882e8d1a32f4990ac985e143f0a08450fc782cf429c2569d72f0bf0657fc215bb0edd85eec3f761def0b9785bac13d617eb0ff58763415d60b7b0a7d8566c39b6396b379f879d47e221e990f67828bc52fe0a450a9c85ebc9fa20ac30f62900c411465d930b818320d13c26d1304208294c13421e0b0f78820a42f49d999fa4c8248c4852a9998a73bd264124615931914bf2a3a333f4990ac2a3a6429ce8d197a4c8248c2b26d4290f46859343b1aca990b3363a67e93215a516b0824cc3a660a530aa987ecc10d61e2b454c87a343b1a32290a73b2a67efa21de6c54cfd2642b26669d05d08c8a429cebac8d14cfd265e8a24802c14cffec5e931fc998b3d823eca339dc99c68cbd264124615930fea87ed5a851f499e6088311d49323b5eca4cd31fc3adadb18d24cecc6414aa1e17042985f9c12ce5b3f0614828a43d4a15a5040b8585c29ce0c67047387f9c15ce9719050b8799c39ce0a6705f3bbfa45ac2158d1871874cc2aa6b110cb8cda19c64528d1905238299c2bce5f1d0ab376c6610027967285f9f004817e1f192ee182263663309670bf38785dfa32bd190fa6833342e6dfd19c68c8579b7a3316e70a9e8291c14ce166705739af2b1a3309756f0c87a343f1a098d0bc6821343ffe0c1704b3b82043d4a15a5040b8539c2fce0a6718548214d42321edf0413bf8634233153d0b0b9b3fc2ccdfe198b9b9b1fc2ebdde19d70c8564c174a8c10d70cc239c17cecc190f528ed7c2c2eec1904b387f9c3c2e15850633a686374330ab904dabd2a3343368670a738311c148e081705338285c15cee218c90cc7f5577a1))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| neg 114 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| neg 46 ||| neg 48 ||| neg 49 ||| neg 61 ||| pos 72 ||| pos 92 ||| neg 96 ||| pos 103 ||| neg 113 ||| neg 114) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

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
      change ((2 ^ 16 : Nat) ||| 2 ^ 65 ||| 2 ^ 93 ||| 2 ^ 97 ||| 2 ^ 99 ||| 2 ^ 123 ||| 2 ^ 144 ||| 2 ^ 184 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 227 ||| 2 ^ 229).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h93 : (2 ^ 93 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h144 : (2 ^ 144 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h184 : (2 ^ 184 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h229 : (2 ^ 229 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h65, h93, h97, h99, h123, h144, h184, h193, h206, h227, h229]
      rfl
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b92 : CertH5.Sinz.extAssign p w 92 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (92 : Nat) = CertH5.slot 27 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, false, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b114 : CertH5.Sinz.extAssign p w 114 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (114 : Nat) = CertH5.slot 49 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (49, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 49 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b46 b48 b49 b61 b72 b92 b96 b103 b113 b114

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 81000834017446539126980612)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 1171471)))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 25840603750407) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 97316511015053) (.fork (leaf 114908697059469) (leaf 97316511015049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114908697059465) (leaf 97316510998665)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)))) (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832446984199) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 31337759301653) (.fork (leaf 48929945346069) (leaf 31337759301641)))))) (.fork (.fork (.fork (.fork (leaf 48929945346057) (leaf 18143619751945)) (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361547) (.fork (leaf 10671579283) (leaf 10671579275))))) (.fork (.fork (.fork (leaf 12550660251) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))))) (.fork (.fork (.fork (.fork (leaf 33537051025429) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 34636696870927)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585067) (.fork (leaf 34637770711055) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834789) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)))) (.fork (.fork (leaf 134702859460787) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680279) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185)))) (.fork (.fork (leaf 35737953443865) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))) (.fork (leaf 48933703852041) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)))) (.fork (.fork (leaf 128106595131529) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 121509793800333)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 61028331806791)) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61029271330887)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 46734814781461) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 1761367) (leaf 65426915254295)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 65426781003799))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 142057860602720521998090390) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 48933972287513) (leaf 103972048137830297584173128))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (leaf 139103053652125)) (.fork (leaf 1826911) (.fork (leaf 52232641437727) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007394360208863641758)) (.fork (leaf 123710025212121) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497)))) (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520))))) (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 140203773452463) (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)))) (.fork (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856913489))) (.fork (leaf 70926084202577) (.fork (leaf 70926084186193) (leaf 70926084153425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205941)) (.fork (leaf 139104664461493) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456441) (leaf 136905641107641)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615723) (leaf 8389615675)))) (.fork (.fork (leaf 8523833451) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4309255) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4210959)) (.fork (leaf 4227345) (.fork (leaf 4342033) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (leaf 4292895)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4243763) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (.fork (leaf 4325687) (leaf 4358455)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019)))) (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4325717)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (leaf 4325721)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4227429) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4424073) (leaf 4407695))))) (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4522421) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))))) (.fork (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407763) (leaf 4473299))))) (.fork (.fork (.fork (leaf 4522451) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 14227767307)))) (.fork (.fork (leaf 14228217940) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 14227767315)) (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 116558433779736) (leaf 117657945423896))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 116560312827956) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 548923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))) (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 14362001475)) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 116561655005256)) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89306c582c6c19723dc9862185e4a5b931e790411897265702084a9ce4c7ecc6e1129c984ca827ec2bf6099b05cd834ec18ce0b0716a088fc265930c4b192448b263fa617529e64c27243d2a0b1b064d87ecc16e609cb06058fd2612521e150baa4dd2667e2175493a4c200463420a8095a4c7a6c2f36099b0fcd8771c2cce2c4092a4c32e45c01394986618208a529321f10bc94c5262ce6168b045c4f92618e6091a9724c7ffc152e15cd042b4e9262c1a2a4999c88788a64930cc30afc48926112608c317e08b6842f2524498fd982faa709309c904498599412ca15f89fc4c7ecc2fe63b709bc4cedc42e91278986008d1843f36179b05a087e442e620adb04ed8266c18b60c670fe38e1827d130d9b1744c2e6c3fb5368984cd82e6c108e1e4716d84ca2617e609730f4587ce259131fb306454d2261b7a08b89244c20043d2a0a79063c85b0418aa17489784c7ecc13e537098645822e24e130ca10afc4ec263d2a091504618208c17d6081b0fd9825cc2fe61dcb1db885d5242131fb9065c8290c1b161fb30af54e82611260c430b698364418d13c098ae482654110a0a510b9882b6c2db6099b05cd834ec157625f105d44efc613e2092895f8c7e6c2f3533f18f7c87ce247e33c01061a4f7c62c560b7304c5822e24be31e1d0bb44e7c676e20b4894f8c2a043de2092890f8c7ecc16353ef18540857c4176209289378c294475e30adb0b984abc618a20ba89978c59cc3fd63f709e78c7a54122a08c3041182fe417d630f18fd98312a41e30c7305d54fdc619860ccd0b114ddc617f227718fdc832e276e309c90f4a82864103209289eb8c20043ec216e10540495c6118617929cb8c7ecc2ce6096b10b8c2c6c3fd63d209738c25743cfa3c709338c240c3e7d3a7185f9825cc1455327185a4889c653621fea9e38c35f43fa52c718fd985ecc150124718400829cc2d163071971082a0240e317050f4a4fec612ba17b5064685c346b6215fd045e4cec62bba23b18fd9825aa7b6309150bc94b6c62d1a0d8c9ad8c2574191a1fbd14c84a6c62ce61df298d8c322c43631fb304654fac618e616aa9758c790c3fa536b18b3989ac62d161f389d58c276c6e220c5b0b0e8f2c63f8e165c9658c300452621e1d1a30859743f360bc70fe385e6c2c760b9b062d82aec13b6176904b882d0417c21e311c98c21842d912931860085724132a3fe10f828d0c417c2081105a085e6c71a21f9b1618c5cec175134318ae488f444c820a5d0b648771c3f8e099b062d834ec13b62bd185d48cf462dd21e3091e8c30042b922ad105d4834ec1676099b05cd82b6c187608db0f1885b2410c21ed09568c57243bd209e90f1885b243db624d18fcd858ea71a30c930f4d85e6c13361f9b0ee38599c61c234609da8c257413fa1efd0f9948d46199a0a7504818578411723e1105064a54617420b3098a8c265419260d3b045d8266c2cb60d070ee38259c186a165d052e858747dc124518ae48265417d22ee1061a85874110e165d0b2d8209a7723162315c8c283467231feb0b39830aa7b230855045c4b64611721e230b458e6462ce61fea94c8c5a34171931919ec082ea243230a5105174fa4614a20aae9748c5724132a0c930b9d85c1c2f8e16671a3082ea414ba0be90f4e830d42fa617529048c59746c420d7a9788c5c1c186937118ae48324c15b609db04cd8316c1a760c670fe382ea42ea61e9d052e4c446141a1f391f08c58ac16e6098a9b08c572419260933133085d4a64230c950ba94884650c21f9b1a304b0461802095d059a87cd43c3a165d1ed0836327fc315c904ca8324c69c2165d052e858745dc20ba9069d822ec1336165b06838259c186a3ee18b9985d4a5dc315c904ca8324c3d3a0be90ba9830d418ce099b06834d3862b92236104ca4e3863f3617c69470cbd842b9130e1852e883862c3a1e9d0ba94bd863db6173b0be3834c456c30ba90ef48297246c31dc70fe38209c13360c5b0b2d834ec13b6088705d4834c42bd20c349330c319c12ce099b0b2d82b6c117627a106984d1862f8e16671c30cf0042cb9286184ae8589c2f4e08bd17d0c2c4c13fa1f1293d0c77a417513ba18f4a8224c5f023fc10f114f6866c421e4696d0c2dac2ce61f1a92d0cb484132939a186338a68613361dc698d0c7974112617b319508ef026d431e5d044985fcc7d8232a18fd98320c150633009650c25743f7a167d0f894e286122a15f89450c7a545f0216231a1087e542e36089b0639825cc1496178b19c04f4865f023a209690c7824152a17e89290c2004680209c89490c330c3cea3e209090c2e6c1af53e21854682d325c430bd90f9c4d88617360bc69310c2e6c2bf53a218f2e8224c68420a8317e08c1042f2534218f4a8797411260c230b118320c7f830ab30bc94bf063cba089305418bd0277831e950f2e8224c2f660a7306b987ecc2ce60b7305f587c6c3ed638c09f60c7a543cba08930bf98202c18161fb30b3982dcc17d60b6b064d8e3065f02179305598c1042c462f418ba1857726e8309c90b4f824a2768309c90fff8227c125123418f5c87de27a831e1d05d44b5062b920995058c822641751294184e48d104112521418f4a8586413221dd09b20c330c2c452641861d858ec13361f9b063385f1c58833c01052e4d1061b2609289220c2724112616290bc94c1063d2a0ab30fc18788a5f031e9506598230c2c453b818fd9836aa57030c730bf54ce06197215f891c0c5d4415013d8184cd834ea5b0315dd1ac0c2a043ed6398185b9835ca53031e690b2e4c60613361f9b0f4d858ec6d030b41068485b22750316671e008920265030c010bcd858ec168209090b64492063db6173b0be38c2062e620b310ae4829742cba1de906b482ea25603099b0f4d4cc0617d60c229180c7a5419ca0ca50baa4d4061802179b0b1d85b243d9209091f00c2dc416812e018f4a8341413f126018f4a82454118617f89900c2ea444030cd105a04f006132a300106494d006150209290539859cc101530018f59836cc2ea5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17fb054482492506b095d1eea822f2406b0c0104ae821642cb20b4493eac26542c4e3a550fcd87c1475013dd586008257418c624d504cd87a6c62d20b410bb882b64118a15fb05fd82e6c18b60ba706ad87c4c69ab0c7d0f10493562b92095d04fd8771c1b4e165d0f89879a414fa08c49daac30042b92095d042c831642cb21e4f0af1834942ff6080704cd87e6c13f634610f3482d1274ab15c906138289c2c4e099b05cd87e6c15b608db190a8d18260ab0c010ae487a54132a095d0fff828d4166a17350f9a822d43e7a0897059b82e3c103e0a1f066f87b7c13be0bdf0bef8360410821fdd0b1e8d7643bee083f05d989a94120a0cd50f6a822143e0a0a2f06d782694682a165f0af685c341b0e178704cd87e6c3eb60d3b063387b6c2f8e3461052e888541a52321586b48f6a2442b15c906498b05641c20ba89a0ac7bd42bc2090317d28d3946c4a095f1e728ef943ed227b89df2c572417520d3b059d8bd6413360b9b0b768576c177609fb0fed831ec3ff61f710f6c82a24147208c5050987c9279cb15c906948a39269cb1e950449832cc7f8128e584498324c18a21e1d16088bce42dda16470f238351c16be099b05cd8316c2fb6087b0bfd8319c2db60bc70fb382a2414721e31062e87c943ca20b1d04b18284c2dc617530fa987f4c2f2617831ed24be9616361f1b0fd9859cc191633a592388356411713da58f4a8245411863cf11d848fc142c6617b906dc8ca146d4b1fb3054d49a966f72165f10388d8943d2a090304d289292694b3dc90411492963d2a089313a2832cc15660b550bc982c6c2e361f1b044d8326c3f660c730b39825cc16e609f30b95829cc1a560c0b1eb8898926c4b176d04af49896100209c904ca85d2416920db114628ea0472721f9b0efd85e9c5b8a1f5511e28218c6852095f0bd4831c453e123c58589828943e892dc5840082724132a0c3504f2857946e220b310f28893141b5e34c50fb4824a417620ccd149082a02698b31850ae4493162da22145159c4a316139216ed04af82d7c5e8b1fb11ba2c57c4125127458ae4826544df228051cc282c54428a0ba9103487c1c18b609db129c48516132a0c9304e1834ec167608bb04cd82e6c2cb60d0704938369c3fb61ffb04b3830d42bca17530b7188e1415120b2504a287c0c1a2523858b768a0e27b0b0a750af88283474e20b489cc2c57244a0a318585d482cec7d0b0b9b046d87b426d0b1fb10ba449a162c1a3a710ba44aa1612e60bf29942c7a5413e61f8b0f3c8315415ca0b490ba48c21617e20c7112904fc163d2a08190af882ba43c16090b0fd9831cc13e608731eb882d224a0b099504f2894e4132a0c93056d85b6c13b6099b05cd8316c18ce1e470f83830d43e2a1753048e8bce2500b15c904ca8324c16620adb04ed8266c18b60d3b0f638319c3e0e1fc705d482794186a1f150ba9887e6123a165d062e85bb41b3926f98ae482654192609c30fb485c5475720c350f728579464f20b31056d8266c1376167b0fbd85c9c18ce08e71bf485ae42ea609e90b7187ccc12861ec30666820142c4615d90ff5859cc2bc226b0993cc57242da21de90b74836bc4f721e6d05b68ea0416be1f9b0b6387eb26f7315ed1b9c49ee6100209c906668fdc46d4231a10ff58edc412523d710b39877cc18561749050682ec44d731e7505404eae63e0e3939062d857b42dda09db0b2f82d7c58b20b30945cc5b0c180930b985d485b4416613f3986ce831725e730c5106c64dce67502170d0fcd85e1a567309950f82881a416613d39859885cc42da22af0929cc31442e613939868387c1c110e099b062d8596c1a7609db04138c202547315c904ca834a42da20b3104ed8dc4418b635e8941cc265419260d3b045d8266c2cb60d070ee38259c186a0a5d0af28b766153a17529aecc265448b21fd514ac820fc43b315c905f68bd6464b209c3061d858ec3c76093b13208266c3f360c5b0b2d8319c68c20b2704338e5625eb309c3069d822ec1336165b0ee38249c1b4e0967052e8597472b31f03144c4a5662b921ded0b868361c3f0e099b062d834ec3c7632598f6485b241ae23068962cc79446231345985468253248b315c91c7489c642c120ba9069d822ec1336165b06838369c12ce3c011ccc8ec625b330ccd053a8e8642c45399984648ba64107d3199854683532433308e10f7089d225d330995114c830d468521e25043182c4a453309950649857941a8a17530b7182c4a51330c930f8985c4c2ba609330ba94dc6618d20928938ccac6476332ee91cb44ac667832099b061d8fba27a331fb30b3982c6c3fd6179306218788a623316d106d78333414ea0cc31fb88e86617d61fb30f1582cac7c413c198ae4826541a7609bb043d85fec18ce0ba91e0085c5473d137e984ca8324c166217e904ed87a7418b617531af4c7c1c2bca0c349cf4cdba42e0e1f9b0b1d8fba62d922ee985f6820fa6dd309950649830d42bca1e450ba9824943d3a0a39103485fa271d309950649835c413ca0c510b9882b6c2db609db04cd82e6c18b60c67055d87c1c780234689cb4c7b2449a23a8098b4c30042b921e9b069d8d9a616820b9105d44e9a618020d9b0afd82d0410421fc105a24d1a6186a17690f8a8a1a6123a17529834c5824175120698ae4826542da20b1505d48279418692ba98f0c85d5267530d71161848ea63db63da98f68878c25b5309c90f4a858641832092894d4c30ec133617fa90d4c324c4f1231291b54c58742ea526a9932085b22755308010f2e8224c1896096b0aee8bf042d06270905fc4a2a63cba0893064182a0c10452f29854687d326e5308d9045c49ca62ce6168a9d94c77643b892b2995c88788a66531fb31194c27cc2e913d29862d87f1a5a531e1d1d584d4a665120d489294c7ecc72530c8b0f9c4a4a6198617f89894c300418ce166704cd87e6c15b6179b0b988c8a63f220b409114ce6842ea53c29852e8b0a62d3a0ba89a14c5724132a0c930b8a87c5417521753045d8596c12cd27c984cd8319a7793) (ReplayFast.packedGroup 6 0x17710bb44d28e180215c904ca8ab0c17520d3b059d85cec1176099b05cd87e6c2cb60adb04fd8341c11b61ffb0bcd8259c186a39c3101182d025c4709f311d88c60a4c4737bd1dde828646447096b1dde8f08e3f661fb111944d08e3d420a809211c5d2470472a850f454a08e16da176d045f4808e132a1f9117e1c7c147b5137c384ae857b42cba0a5d144c88f0e1a060b03045e4b70e698a1e309ae1c2fb416e21ec89ce1c300412ba0c93042c831642cb2174506928218c66e92ac38bd48b13440e21e6d05f6857b42dda20fd14218bd0c11ee15e104274bd0e132a3d4306668de0c175d2b438baa8208c2dca25709ea1c20043d2a0ccd0b0f82a5c14be1f8f0f9b82fdc147e1761057089484150208190f0a857c43ea2171d04398823415d1284386668aa0a60870b590aee4810e132a098f0b578de0e3e0a352c93c1c5ecc75520a8095c1c2724630633cd1ec1c5fcc10161fb30b398322c14e63a8298c1c27cc17e61fb304b985ecc3d163a83908187ce255071e9504ca87974109e0b3f049f8587c152e0a5f0fc787cdc17ee0a3f04d28eef46f7a352d15fa822143e0a0b7d0b1782ebc2bba2bfd05ac8e722420708010f2e85f645c4226038aee8dca415012a0384f1822f264070801044987ffc17e20d89054085ad4181a172d1001c20b4145a0cd3050e4dff6169217490af88c21257fb09c90f4a87974112617f3058d82a6c12523b711a72857c43c2a0b490ef9859cc2b961feb0baa85b942f261f1d0461858cc10460d63187ec210c2bb920fd84e487a54132a1e5d195e8213c167e093f0b0f82a5c14be1f8f0f9b82fdc147e352d044287c142c5e0baf04d2896f4777a37bd15fa8da845f4a0b7d04948edc42bba15f1042182d2444e23ba09bdec79741406308c9ddec272412d60b6b0fd9859cc13e6080b19e6496f610021e5d0bb082b841502274906b98280c3c060b73155ec7dac2bb932bd9e9e8fcf4717a15e10f0787ddc517938bd8af0857da517b20bd185ec578415ad20bd84818bcf27e7b15e10f7b4bcf6132a15e1047b87b9c6a5a1f0510cc82bda7a7b080104e4826546c5a35dd1e6e85c043c521de7052b8355c3d2e0d971a96822143e0a1fe7060b8240c5fba28cd0fe5830ac3f66167310b84bf761126096b05b587ecc2ce60beb0f8d8be047b923ba09aeec200413921e950440822c419621fb70b3b82b5c2d6e0cb7048182694459a0d489e6ec26547aba08f70bfb87fdc3dee0a0f0afb8783c6a5a1f05057b8240c639a1fcb1cb8830aa7abb2f9d040087a54132a098f0ff782a7c1b3e352d044287c143f9e16af048182694739a1fcb0b1587ecc16e617b304c58b88411723f9d86ac82a025f3b08010f4a87974523a0b550b2a8edc42fe6080b060587ecc2ce60b730fe582fac16d60c9b1b8e8c274453a16350f1a87fd2453b09951fd68dd343c9e36a11a9687c143f5d309d8f2e8224c19060a8305114dc76132a1e5d0b6e8273c137e352d0f82879bc120624710b5a85832523b09c90f4a826543cba3fed0b6e8273c137e087f1a9687c143cde090304d2893b448e2167304058f61412513fed8400827243d2a099514768793c2f7e0d5f045f8d4b4110a1f05049787ebc120609a517d28c6846d4234e50494893b415021ef117108b2b447620c8a9276c31c42d6a26849476c200413921e950f2e8a5b42c6a1e350ffa87f2c14561fb304b9826942fe60bf31ba282d2252db09c90f2e8224c475a09290bf98202c18161fb30b3982dcc3f960beb05b58326c7f5a0a8304c98240c68413fad8f2e8dd3469ca160d05068788c2d7a2f4c91d6c7a542be221ad14d687ecc13e635cc94d6c25ac163622ac90d6c7a543cba0893064182a0c120609a519388308a455b374d1a728b2b63d2a1e5d04d282d243be60bf30b39825cc3fd61e8b05158788c3e7208b9050682bf45a5b1ebd0aee4d4b6132a0c35068387c1c13360c5b18b48276c2e61362d8400827243d2a1e5d06cc82e642bce1ed70b4787ddc2c9e090304d285ce419161e8b0fd9825cc2fe60bf319e6c24a476e215f105a44b736134a1e949ae6c2694169125cd855e8788a739b0b1f048f8c7361002160d05068a3342d6a0d751ac04eb362d7a1f7d0aee4cb362d6a0a809166c27cc17e61fb304b9825ac145628cd8f2e85834141a0ab517a6c25d42bb9374d8f2e8580c180615dc95a6c330c2d5d334d840087974120615e1061182fac3fd61fb30b39825ac2d160c2b045c87ce4141a09990f1a82bf42bb93c4d8b4687e32589b09cd13464d13669ca21f10fe54e1362ea6091d15c64c13676a217129026c7ce42f2621f106454de36489217f293c6c2e442ed13b8d8fcd8589a571b0d9d042e4ce3619261e9b0bcd8266c3f360d670b3388b22531b0bcd0bd64c636107608070492834942bc60a889346c30042b92095d1a86831642cb23b551886824b413122a349446c9f241b0d308d8f0185772411b0c7304854fc363f3616669786c324c68c2165d0fcd8771c50c2099b04318319c2ea5350d86008c1543c3a2a0d1a304c43611ee0d710f64880d44c420a3a9306c2fb42bda0bf69506c7e6c2f360b410bb882e442ed20cbb055d8266c17361f5b069d85b6c160e1e31159c87b4257eb0c0104ca82574192639350af685bb4109e237504cd87a6c2fb6087b0bfd8309c18ce316905a082a24117a1771056c8318c118a1dfb14e487e6c3e0a16bb051c85da43e4a091d19bac5b8c2ea52375860085724132a095d056d832ec13f60d0706d38359c186a1f05115a822f418c63db5103a823142ee20a6905a0878c47d0a0d9a983ac29cc1501207586008257419260ad9053e825f416820d130fe989ad27b6b0c010ae4825741926091d0f348231415b20a7d05a08344c4d6b179b0b7187e6c2cce1752915ac300419260a270b138789c17361f9b0b2d87f6c18f61ffb0b338296c15120a3905a087c942ee20b910b71894d650d217689c9ac30042b92095d13ea8a0d418b216591daa824b4546b343504cd827ec3b8e2981101a4d0d62fb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf7145e87fdc120608e10afa882cc16720a8105ac821cc2bba2fc1063987d8c2dd616fc947dc20042f6632b3059082a025ef71fb30fb94ddee7756237a93bdc572468c23dd50f3489baa46f71e9505528a2cc6d3609c90f4a8265458263c5b12dd8275c2f1e0ccf04e787c14110a088f0b87830543bb23d8b06ac834e41916168b0fd9859cc2fe60b1b19598572c76e234e504f885d5415ca092892ddc30042b921e9505a087a6c2f36085b052d8266c3f360c5b0b2d82eec13f61dc706d385cec2cce1efb0f138df0c175216851ed585ea44a763b53059f830543bb209031a9dcacac6035253b8f2e8856c3cda16ed111d8240c3c060a03052f824fc147e3bbd0aee488ee3d2a383b1229830543bb23d5a9c1dc20043d2a23ab1d6d87ce47ab60c8b054587a2c1b2a1795060a87ecc18e6097316298ae2c1b16084b05f983564157208790b6085d2275b71e5d0eec820e458a62b8b06ac822e419160a8b0f4587ecc18e6097306c5825ac10960bf3055c85774108624889eadc27243e723ab30645827c43f6617f304944856e2b92099504ae8e1ac68c21e6905a2829f4110a1ed89e2dc3004139215c904498324c2cca1e6504c787fbc153e0d9f102182d043bb2179b103987e6c3b8a173b0b3385fc417520b1f0b768ad24716634609b4dc27243d2a08931ab58cf8c59d62c13060a877643e720c8b0fd985fcc18961e4b04658c06c5636096519244ac6e2b923ab30b788a46c11ee0bed0b648c43458c5291b86008572416821e9b0bcd8216c13361f9b062d82eec13f60da70b9d87bec175216850bd48dfaa60371e5d044982c8c3e460bc49bf5c2724190a3ab305e28258c73d60bed0b7687fdc3fe209289cf5c5724132a34610589879a418c608851375c7b6416893aeb860085e3c2bee0b4105f68fdaa59d70c0104ca88fcc17da3f6b05a0883ae3e0a088e9fb5c57243d36179b04cd87e6c1876173b1a3087b245ad71e6905d44d5ae180215c904018240c4c1a386b05a08c43417520d3b045d8266c2cb61dc706d38259c2cba2899052e4e1ae3d36179b15a48266c3f360da70b338a26468c13bab8600826042e822d2a91d5cb04c6b553dab99f18240c3e6d35ab8f4a8265469562c531da98ae2c58963d8b06ca85e542c2a0a150f8282ebc1206374b0f9c4d2ae3d2a1e5d0449830543bb2332b059187c8c167e0bc504818acae4a5208ca9995cfd8c7b160903049f4b4ae66e609951d158a2cc545633e30f8287e4412062dcb0af687cda74570aa50f4a4a8ae58261e9504ca8f72c2bbe24530f82830543bb21f9116e582fb42bda16ed0afb8297c1abe09030bf88eaca7b9735cb1e054b72e76e625a29ae5c7a54132a258b16298ed4c57162c4b1ec5836542f2a1615050a87c146e961f3905018def466a6096b0bf887ecc13e617af06b682d226e97080104e48224c19160a8b0f4587ecc18e609730bd985fcc1b160b1b042582fcc15020929055c85e4c3be20c430b2487ea42cf12c4b8400879743fb20839054085ecc1ae61fb305b98322c3ed637bd10714ae2e132a1f05044285f3a7b17080118898def476c5258b8f4a8797411260c150eec8bc2c62263f630f018280c6f7a2fc1144985a0c2fe215f905258592c18e6167304a582b2c79652f0b84008797411260b230f9185d7419ba0bc504658332c3f660c7304f98322c10e61ff30f9c82a0476e21df105a4826fc1ada28529e05c802c50161e0f05f687e445961280b8f4a830545be5200b8ae488fcc17da35c312d1830ec13360d3b1ea048fce132a1f05057b4b7ce10020cf90eec8bdcc120624710f9c8eacc2ce60c8b0b2587ecc2f661e4b04658786c15020c85045082024178a26010bfc85d0c11c52f7393068ddce4b461f911db9c787475622dc299b9c27243d2a08930b328799412ca09170b1b85a3c3fde0a9f06cf8810c3f220aa50eec881cc3b8a38730ef887bdc17da2cb09c39c200415022cb30439481ce11960ccb0fd9831cc19160d6b1bde87ce2676708010f4a877c413e20a81129085ecc14323c2298d9c5ecc14e61fb30b39827cc101639f09d59c7ce455672c891959c792c11963cb386428771259670c7305258c92249670ba91c59c2a7450d128b397698db8a616733330afb482ce10020d6b0bb587dac18e6097305b98d18a666735c3061d858ec13361f9b0fad8c5a4475129338f4a8224c2f660a730fd9859cc13960beb040587c6c76e234e515a14b0ce3eea088c9a19c20043d2a0a810bd9821cc14e61e730fd9831cc2ce6097304e58332c10161f1b06a58edc469ca0c850baa8771415ca09f112904bb4e100209c90f4a8265416021701058885c4414ae0d571bde87c141ad60c17063987764182a0a4b04fc49d4e1ae60a809da9c26543e0a1e6e99a9c20043d2a37bd06b585dac3ed631130639825cc16e6161506658246c1a960d7304718321415021df10fe24b14e132a1f0505374914e132a1f0504d74a14e100209c90f2e8224c51260b230f9182f1411960ccb056585b2c3f660c730b39825cc13e608730ff98342c2c96177305408edc43be216490fd8824a416a20ae90bfc87934134128938f2e8224c622637bd17e085a0c132615f905258592c18e6167304a582b2c1a360c85047182f126227080106b585dac3ed60c7304b982dcc19960d4b06b98d58a7827278304004b04e10021e9504ca879741b320b990bcc834e43e0a0c8b0f8787ecc182a32c899f1c200413921e9504ca832c415621f050feb87764182a1f3918d8877126dc7080104e487a54132a0b110b8887c14182e1dd9060a87ce45c0230e398788322a41c73043045c4fd8e10021e950eec8305476c71f39064587ecc2f661e4b04658d58e15020c850ef88771252c708011711891c43e72167306458202c3f663b710bd982d243be20a809631cc6441875346386658352c1ae60c850540820243b893fa38ae4826541876163b04cd87e6c3eb60d3b0f6d82ea41ad22fc292d1c572468c2165d0fcd8771c178e16fb04cd82e6c2d0a0d3b055d8e9a41752) (ReplayFast.packedGroup 6 0x31af8ee387f1c13360c5b069d8276c47ed3aaf8ee385972555f15c90649824742fa63b8f05d44d2be132a17e51da74e2be3f660b1b1857c7d0c2f2520af8f6d894e4621d2f2f97eb87d641171272f8bac82a02765f1dd91d674acbe3f660d8b065c8e93a7a5f1e9504498312c1636179304618245417f1212f84008272411620ab10622498be13b60b309d17c79a459ee17309917cb4b41045222f96178f0be136a082c9617c7ffc1439342f9211822e2485f1fc7052e4e0be6c9e16db1d5882e6c3c3a0c5117874df3e100209c90458832c4129133cf8f4a8315418921f8496e7c29742cba25cf8b4e892ca739f080104e4822c415621f849f67c7d9414852ecf85d4829744d9f29a1069d4eb3e3d2a1705059c4cb3e19260c6704738963a599f22370b4e8ad22499f248115f88fe3a519f15c10ba44c33e3f660c7315a785d2c11ca17b10fc24ed3e123a1fd295a7c27242fe608cb12a74f53e2ea60a95061a4d53e63220d0692a7c855c1251394f8ae48265462a20ba9044a8914458ed364f9127830024c9f09cb0baa4e93e11260c4b058d8abda449f0b310b9882b446451344f858d8913e489216229c27cebdc1635284f8f118972418f1204f8b4582ce27f1f0c01059888adc15a20b409dc7c2654112a16d1061a8a1dc16612d8f8f828a63c3e1d258f8f9985d4a731f0c730af94a63e3d2a089313eb82ce419160a8b0fd9831cc18960b1b04258cbdc2f2616e51a2b4923e10220be105a04a23e3c3a165c9847c599c411f28691a304fc3e16d20c349787c2aec2ed1370f84258ae043c453b0f8ae48265419260b690bf28b76410b9350f848e831742cba1eed06ce4c43e2b921edb0b9d8c2e25c1f16d105d44d83e11260a750bfa87f2c18561fb30b3982c6c3fd617931c07c7d0c2c45280f86338599c12ce099b0fcd8596c15b6179b045d88fda67ef0c730ba548fde180215c9059885cc415a216d11b344a7de2d921ec910fbc300416621731043087f0416813af78fd982d2a55ef1793197bc7a54118638a09e7bc29442e612cf784ed8f4a42cb924f7860085b243d920a091f00483de2f262da10aee4bdde3cba17b306b987ecc16e61fcb05f587dac2fea1e230b5e8577272ef0beb1878877e262ef0a751ddb485de59423e778f318a1825cef15c904ca8ba443f36163b0b64827a43dd22c77852e830d4104e165b04434a1de3e0e0c5b04ed481de3dd20c349fdbc7a543d4a17ee9bdbce644184527b784f482972776f17f51978830aa676f095d0b86857f419192db796ec87a226b6f15c90f4d85e6c13361f9b061d8771c2e761ec9135bcb5ac2cb93ab7864985ccc3c3a0c5c915bc5e442e613cb78f648934468c134b78600877b43d9216c9052e858843d120dad0b864dcde132a0c93069d82cec13360b9b06838771c3c0e0c35052e85ccc2d2931378ae487a6c2f36099b0fcd82b6c2e761731042882ea2446f15c9064985e6c56921f9b054e85cec2cce3461143482ea25faf08010f7089b1a4faf0995044282c3a57af0995044287f9a47af0d8b0625895225baf0995044282f5a4baf080104e4832c415621fb70b3b8bb5e40e61dc49b6bc2654110a1fce9d6bc200416c20ce1054048b5e694629169e6bc5a1416892cd7861d858ec1276099b0fcd8596c184e0c670be38219c6f852757847e8577276af16150bc94ad5e1b0e17870fc38266c3f360c5b06138319c2f8e1fa71be14855e3d2a09f1050a877126caf090304064995e2fe6080b0fd9859cc19160b6b1bde822e268af0c43063c4915e40e63d970fd98322c3e721dc31bde835ac16d60c730b398292c171633809ecbc362c18961e4b0f0d8cacc19720c850bf8857e4178a174304618238a752f1f1b1a724aa5e69ca1754994bc23f42c4522978f2e85ecc14e60d730fd9859cc16e60c8b05f587c6c3ed608b91a728ec5e2bba1ebd0f114cc5e12ba0a5b1c358596c16060d030f13822f2522f15c904ca8a05c186a29c9068387c1c13360c5b069d8276c1752352d1a0bc5724406a0a690b984a05e3d2a099504828ddec538e09a50570857842ec236e70f4c8779c13ae098f0bc78333c139e1f0504428223c48ce170e9b73c265455ce2f670fc74ab9e132a3fc71a738c39c5ece0a969a73c26545ece1f369c73c2be416b20c789873c265476ce0a5f17b3c7c142bda37731dd34ed9e10020a810bd9821cc14e61e7306b987ecc18e6167304b982dcc3f1609cb05f58292c1996080b05c587c6c1a961f6b143389e9a48cf0c150eec8d0ca50cf09c904498599412ca20430eec8c9224f4f0c8515534ee9e180215c904ca82d043d36179b042d8266c3f360c5b05dd827ec2e761efb05d485a14110a277a9553c7a54784e2c5315c582ae46f7a232706ca87e542c2a20a78f2e8224c2f260c43063c8208c16b2332785a185772464f1e950f2e8224c76e234331a72820e42eaa15dd057285b94108625210bc98208c13e22227861985f12784f1e950f2e8224c182a1dd91c3985a0c68660cb89fe3c20043d2a1e5d0b6e8355c2cee3b530540830543bb20873180d8e71e18e60cca94e3c30047c8e38c715638eb1c5a8e1e0e9363c238415013ac790638cd1a558f0c0104ca87ddc3e0a0bed1fb58cccc168138c78600826546e8e1ee69063c3004132a0ad71ba3c7c1417da3f6b1bb982d02668f0c0118a387bdc5a8f0bed1fb582d046b863fa312d14c51e3d2a0aa51ac34f91e180215c904ae8324c10b21659047b82fb4621a0ba9069d82cec1176099b05cd8596c187609fb0ee387f6c12ce16c90ba2829743d12086316ec4d61e132a31871d7587c14616531878600857243d2a2c0705a08d5ac59d61e9b06cd85e6c10b60cf9060a8776413360b9b0fcd8316c15b60bbb04fd8369c11b6173b0f7d82ea42d0a32070f2c82ce419161fb30f258232c51f60c850f7082f144c1a09631cf54c81e2b920b4505348f6a2580f1e950ba08a01c182a200a9403c26543e0a08851bfd8cccc47e537fb8400879743bb228fb0fd98322c6ee60bed0b7689834141e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fe190fb85b229fc31dbf35708ea046dde1f9b0bcd858ec3c5e1e9504ca91b843bca1ee527c09190412060ccd13b782cc43eee1ef7050782b5c3dce15f70f0782bdc3ca20d0518d083054154a1dd917eb87ce4591223d6a370d2b84fb4239690bfb5ab8617da17f6a570c5fdc17da5220a970cbd642d920b313e70c5ba417515ce186008265412ba582133b0826043f02083d0f1e82f3c11ee0bb305f68ea0472d21f9b3ed082f6c15e22e7710ec8f91acec315c904ca8324ca0c20d0f067b877dc176651610694821442e620adb04ed8266c18b61ec7063387c1c3f8e0c35259087e4c43f15161860085724132a7261061a8341c3e0e099b062d87a6c1a7609db05d482cc4456e2200b930df4842b9244610af482fa4166209db062d87f1ca8c3161d062e5918614ea6e20a230c572417520d3b04cd89bc290c316ed0af1831b2a0c315c904ca82574db421fdd0b1e820fc17660bed1d408e4e472d21f9b061a858ec2d921ee93ed08bd6417517da18ae4829a4745d6da18ae482654f5420aaf05d982fb4750239391cb487e6c186a179b0b1d85b2443ee1ee9056d8276c13360c5b069d87f1c4d6d7aa1860085724b1423c0106338599c12ce099b0fcd8596c15b6179b045d82cc42e6222b704288c802b14315c904ca8324ca6420d29042885cc415b609db04cd8316c3d8e0c670f8387f1c186a4b210fc98d43a96430c931d5b85d4aa64352210f769f884fa4355211e7b57486132a0c9314078c844c00155218ae48265419260adb04ed8266c18b60d3b063387c1c7a9e0ba8bf10c324c3f264e20b710d60046c1d4e2185288790c2e620adb0b6d887fc13360b9b0b3d835ec468152218ae48ea0472d22e770fcd82ea4626e163b069d85b248843099b056d887dab04309950bb282754b1820bcf05bb8217c17fe1fdf0aff8235c3b9e0d0f0557820fc17ca1de50f7285fbc99821eed053f833344ce209c90ae48324c7d221731056d85b6c13b6099b05cd8316c1a76084706138319c3c8e1fc705d485d4c3ed21e9d062e8307440e27cc11a728326c16e60c0b0494879c4d4017cc18b46829d47f6e6480a660cea0472d237110fcd88adc17b60af0ac60dc9042dda3a811b778b33c3f360bdb0b1d87d1c2d8e7d4123a0877dc179a7940a3a0c30042b9209951cb4919042cd20d81051787b9415e17d418600826541302170f047b877943dca0af11cb45e5061802099506499190419ee0be50ef285d4c6e220ae3054e82cc4456e086d043082d028c8315c91cb485b242cd24f8110fb5c906180215c93dc082fb4750239391b778e5a43f36166905ed820ec2c7617a70b6493e04166217310b74821843f821e89174c82bc29f030c9304ed8dc4418b617d31e585ee063d2a09950fbb833dc3dee0a0f056b87b9c3fee15f70f07877dc11ee0be50ef287b942dee0903066685c143d2a5301188787e6c2f36162705288d93c14ea0adb0b6d8266c173608470f2385a343d4a5281b2408d39416361f1b0fd9859cc3f960a7317eb8c732c9031e5d3b8087f2c1856162b0fd9859cc16e617b304b587fac1316162317978cc9aee03095d18e685fd45fae0cb517bb82e3416fa1643045e54c06139215c9064982bdc634236a1052885cc415b609db04cd8316c1a760c670fe382ea42ea61f690f4e824a418ba1e71060e9a80410020cc318bb8b6642d6a2380b500c20043d2a0b551a7282c6c3e361fb30b39823cc14161fcb05b5831a4519a1f4106c856006689a17f4b400c7a6c1a763200b800c58d43c6a17f4b000c2654771e0c351a9687c1c15a20c5b13174affe10021e5d06cc8593c46a21f769affcd0cc2ec23d8a9cffc771c560231ae98ffc2e6c1b3521ff84ca82f94771e313718d78fe3c15b6099b069d87b1c555e3f389a7fc265419263a811c9c8dbbc3f36179b0b7d877ec2c4e0aa70bd3884fc74fe09b918bf87e4c17ca3e9f18df8be7a62ff0995064985d4c192a0c350f728ba7a74ff0c010ae48265412ba0c93135f8c1fc2ea60c9512ef830d260ff099504ae8324c3f2615e50431830d43e260b1518df85974123a3abf143085a1414fa174498dfc7f1c635e0c5b1d5f8276c682d26bf9a6f8b4fa757f0c010ae48257418b20a590f1e882fc771e0ba9069d8a6847d3d20bf84ca8324c13861f550be9859743b8e099b0fbd85c9c51712d3f8ae48265419261753064a8f0fc1869213f8ae4826541926275f1a6f85d4c192a0c3519ef8f0fe5fbe0bc70fe382e6c18b60a0704ed87f9412d2173097efc57242cba0a5d05b487a746c3d33df860085724132a095d06498977e547209e505d48dc441a760b3b04cd82e6c3b8e08fb052e82ccc6c9e0c59052c8301269bf15c90b0e859743b8e1fc704cd8316c1a7609db1e9c49d7e1802099504ae8324c4fde221f05f28216414b21659130f85d1413a615d3104882de26cbf0c0104ca8257413860ad50f598f00414ce280f05cd8316414b21e3d047d87c9c51712f9f860085724132a095d1c9c8dbbc763e2f1f174f8887c17ca0859052c8ee3c6bde3e9f8b0e859725d3f0c0104ca8257419261753064a830d43bca37110b988fe3c12f20c59041e8b3bc7e3f1e6305894bc7e2e1e162f18d78df0a763f15c904ca8324c4c3e170f18d78597414ba161d0ba9832543d3a0c3505b48d87e64de0ba8930fc26544fde0be51c0f8887e635e3f8f0b2e82b6c7b022aae9c0fc2574107a16630b0e8bac42cba362105b349fbe132a0c930ba983254186a1de51b888f3da6bdf1dc705e38266c17360d3b06bd82ea410a20d789b77c319c12ce099b0b2d82b6c3b8e08bb18404b3be132a0c93064a878cc12660c05052e8a6843ef52f6f8af6876fa6edf17f1041249dbe2b92099506498ea0472722c6f0fcd85d4c2f360c9518d7830d42cba0a5d05b487a746e220ba91fc78c9be1a761fe504cd8301a58df3a810fcd85e6c635e165d1557834ec3c5e099b056d8933a4f5f37cf056b4eebe10020a710b22878b4198209b496d7c294418a21fe492d7c2564148539af8b398202c76e1) (ReplayFast.packedGroup 6 0xbb30bff55f263f361e1d0be385972f79369310bff56f262d9229a90b9252f263d8632ceb9e4c7cfc3dea77f0b1e4c7e6c3d9216c90b9d99322db930995064985c1c2f8e1667061a8fb8410b959c9840087b842c1a1dc1045c547263d9264c90b645072616e21e62bf64c30042b920ba90f44825c43fb631ff05a051b2612ba0c3b049d8266c2cb60c27043391a22c593095d0f4d8296c1336165b06d38789c8d1154c98b0491922c9930c010ae483424ac9158c9849d983242cb60d03043385c4ac193095d061d824ec1336165b06138219c117a0b030b8951d2612ba1e9b052d8266c2cb60da70f1388f0c2e2543498bb182d8cd8915d498ae68ea02da931ecd1e7b535262f4e7689068185c4aca931e95060a85fe2f2930c010ae48319c2cce096704cd87e6c2cb60c3b0bcd822ec3d9216c92b24c2d043c12464984b882ea2f49315c906498573472d236ef20589f6842ea61e09054e8bb3ad8931e5d044985774f092096b06198913af0931e5d0aee8238c7c920d6ab824c79d4141950498f0482ea2c09308010ae28302416421f38b7c4c219416ed4f8985d982ddaef1315cd0fcd89202cf13083923c4d74243d297b898bba85ab2b7130c0115ab8b35c2e1a16c90f6485884fb130d0905a0576262b920995064985cec1b7617070be38599c2ea60c95054e89684186a3b0f05d450626195a0b77058e9da2471c20a5cbb44c25742c4e17a72344c22f42e26087d05895aa26132a1e5d05bb82eccfe1215dd04b582dac3f661673055582fac3e3644898f118588c11261f430bc9832dca11308930b698234c18597f0984ca9ec24114a0865056b8c2f410723528a384ce08c1a917b09b3048788c17d61fb30f1582cac16865e0905f691422ba130c2505ca87f129a130a6d0b648331cca13099b061d514262cea5908bc84c7d8c2d59590984e68d16481623969058e9f68456927e099d58887dabc131e95056b82694669976098f4a85a943b8966098449950241686162305f587ecc11960b1b0bc987a542c2a0b63041c8309298131fff050e97fc2a81308930b698234c16864cb10b1185fac18e617cb0b55830b41b6a6ff0aff8c30b41b696ff18b3a85fd29fe308330bc95dfc618be08d7041f857fcdde17bf18f8d859cc14e62fd6a5f8c2854125173f18400859d416864cb10b1185fd417d60ac10fd997cc43c560a8ca2f8c224c11a616d30f165a7c616361f1b0fd9859cc3f960beb05b597bc6b6621622b778c2f3c3bfe17ff0edf9fdc4156a78f10b06933c4a5e22fd6b978c2cb43b9952f18bd9829cc3f66167305f58ea5c3c454cf18421993c2e9e31f1b0fb5934c2c9e309cd0af095b42f1e31fcb0615932c43f66167304b582c6c3fd64d30bfb8c7974ef6259710aee825ac16d61f6b0fd9859cc16e61fcb05f587c6c1ae634e50b119b5c4bae32fd705065b5c6100265710b0685ad44d71657184498f5c4916230aeacb8c59d4e2e169718bd992ac414e57171a0b88283416864cb0a0b8dd1c4139a0b4304008224c996216230bfa82fac2d6a1fb30bd982bac16363d7105408343c916209210b90906c42f25747184008d3942b86171b0f8d8226c99620c730b39825cc2fea172b0539834ac2d6a0a8d23985dec63cba63b11a7282c6c3e361fb30b3982fac16d63327061158ec63cba1e2305f587fac3f6616730bd9878ac12d60c2b0aee95ac42cea17f50b5a82a3416865f30a0d8c20cc1a8621a90b7e87bb41ac60a7eab58c200456523a4905ba8cb32b56316750aee5aac63d6a26b8a558c7ecc2ce60beb0f8d962c2856315dd05b5972c62ce61f1b1857532c63f960c2b0fd9859cc16361feb2c58cd3942c4568b1869082a0291630c4304e695b42a16309c904748234281632481126885b22be6308010b1182fac3f6617b3059591cc615020d2105a656cc63cba160d1d6682832e6631fb30b39825ac16361feb3698574c616861622b698c588c9a631e5d044987d0c16861793182085772b26308390aee5a4c612ba413106495c4c62b920da72f188c642826308a3065182c4abc6315c90bd38219c3f36165b0be3824ec14ba09e90b645a8c6180215c904ae8324c5d221f9b05ed858ec14f60aa70bd3885dc2d921ec90504827a42c1216e905788297414421dc705e38266c1736167b0fbd8319c1af617530bbc87ae4c7a24bd1858985c4c10fa1e62b1e8c324c19c61e330b1c87812dba308130589537462b92099504bd835ec13360b9b069d828ec160e0ba9103b85b22c3a329810f64507462b920a6906b487b242cba38e10b1d55b46132a09d132888229417aa08d50b6a90b443bfe08650b0750b463d2a0995064998944179e0b77042f82ffc3fbe15ff046b8773c1a1e0aaf041f85ffc2f4a09030bf785c143b7e4d51042885cc415b609db04cd8316c18ce1fc73aa88597414ba091d0ba982a74aaa14d51b7289d5463dda5551853f8333414ea3e910b9882b6c2db6099b05cd8211c184e1e470b4694a02dca324810fcd85e6c17b6163b1d5883004166222b705a082bc410c20cc8b128c57243d2a099505d2821943f4a090f0fbb833dc3dee0a0f056b87b9c2bee1e0f0efb823dc2dee17050481936441a5208510b9882b6c2db6099b05cd8211c3bb61e47060085a3478121e1d0678858841b194d91a38885bb4d5c21e130ffb8f3dc2b921e95056d85b6c13b6099b05cd8316c2fb60d3b04dd8211c184e0c670f2382d9c3f8e0ba93148879442da24310b148c324cde2217530f4e85fa42d1209210528820043d2a168d0666829d4c9020ab31a72991843e3616b50b398c1d2de2315c92b88827a4a8c157118bf482e745d614711924087e6c2f363ab10f4a82cc47f1e1e512188c2bdc199a0cc3060a877645142244911eb59446132a095d06499d844e02208a306518243c2ffe0bb305f68920416261f9b0bd35d8462b92099504ae834f4167a1dff0b0782ecc17da24810fcd85e6c2c7616c90f64887dcfb420adb04ed8266c18b60d3b0fe389edc17517011ae708293c12be099527f082ecc3b7d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010f2e87d642eb22d80a042c3004192616c9061d858ec13361f9b0f4d85d1c198e1ec7063385f1c16821753048e821741b3a0bcd0f7182bd418d9750584ae822f4aeb20c2705138589c3c4e091d04cd82e6c3f36165b061d8771c138e173b052d87b24895216c8a302c25743bba60052bac87e8c123a42053d5482c4a840b4dd9165087f4c671a0d6705b385d9c13360b9b0fcd834ec2d4e0a3b3814977643d9160058ae48265419261f933f54834cc12660c350b838221c3f36165b0b1d8209c3d921e69042e58fe6180215c904ca82574192641d139348d6dc186a0b413db487b242d920d710f348218412120d091a30859743f361dc705e387eec2c4e0aa704d38266c1736167b0fbd8581c1af64cf90eee9da241a660812a67cc2574192608bd1430827647cee09d3047c87e4c2d7260e905fe9f5a281f30c010ae4826543ffe1f7f067f8215c176e0b4f044f8237c40e26979061a8341c2e0e1f0704cd87e6c18b61e9b0b1d8276c3d9216c904b8965e614d25278b4bcc2054180215c90fff99a641b62097106b8879a414d21eef243c999e6184e1e2704cd8596c15b60c3b052d9f6e2a4f3663905a0589e63d2a1fff04ec823e4165e16b90fb282564c1d2164504a185d2c57021622a43cc257419264d5920ec87e4c80721ddd399c99ee42e2615fd36dc59ee618020da70bd38219c13361f9b0b2d87a6c3db6093b3edcc2d0472621630b6dcc7a5412ba0c930fff8340c3bfa1efd0f1f87a94f972099b05dd825ec1b4e09d9058985a8c13a608f9059787d9412b2164505a585d2c3f660c730bd982a2c5fae08b8be5cc300419261e9b05ad859ec3ef60afb0b0382d04150a7b3904b0858c4c1d216db0f6d85ae417361f9b0bdd835ec50c209d9239cc274c11f17b39860082b4410c25bc90b4a5cce61802095d04f187b8c2ffa1ffd05fe924e416821e9b06cd8266c17360c3b0fed9f3a292737a390fcd87b6c120e1695331c85b241876099b05ad958e615a20960b31cddd6418014639a81c8224af4730c010649858ec3f7628610b648274c10c209d90b1882b6c2db6099b05cd834ec2cf61f7b0b03835ecded208f90b5c540e614e65cb134b8500e612ba08bd0fd19c3649bb22ca10fe98ce341ace0b670bb38266c17361f9b069d85a9c147632812eecc5b24c9920812a6ecc30041b4e086704cd8596c3d3616a7049d82d042d920d0904848204a83b36ad93f6cc2574192617532bac8319c2cce1ddd04cd87e6c114e3e76b56cc300412ba0c9306999c3643bba73a90fcd87b6c2c624f190b648218416821e9b04cd8229c1b4e3f1eb86cc3004ed1246c9316487e6c2d920b410f6d9dd6610c21630abacc30041926175306338299c2cce099b05cd87e6c18761ea70bcd8ca0498b27688a6acc7ffc119a40593cac833343c7d795984ae8324cbcb20d032a2c834cc2ffa1753144682232bcb30c0104ae8324c117a0b032a2c834cc2ea60c6705338599c13360b9b0fcd830ec3d4e179b1940931662d927d89040955166180258c90b8991d242d921fa705a08598418b61f870446501661802095d0fff833343c7e639906b382d9c13360b9b0f4d82e9c16825f193f4c822f2c7330c0104ae9a664117a0d033f4c82d043d36474904cd85ff41b0e088cb4ccc2c0cbe322e710fd38323483330c5b0fc35fa6619ea0d03044685e1c3f361edb0b9859a663d920c3b051d858ec1276099b05cd87e6c2cb60afb0ba38331c184e0c67055d857ec3db6086730f48324c3ffe59190f7793c648fd1609984ae9632454065f198fd182c0c3e254f198f4a8265419261fff0419832541a660c6f2c648329477821e3f17eb877643e720c8b0b4587ecc2ce6096b058d87fac7441591984e487a54132a095d064987ffc3d0a441904318318c2ea608bd05e685ccc192a0d330637963242e2636a11de0878fc2bfa09290bd682efc154a2fd70eec87fc4756544198fa288f142d09581984ca907a43d920c3b051d858ec13360b9b0fcd8319c15761707061a8773ce7d147e98ba98347418a21768b5f4c7fe43d714be9af788788ae7d31fff05bb8217c17fe16ff0fef9eda4119a49a90f4a8265419260d050582835bc155e0c950428894d2c3d308cd129c507a63ffe16ff05bb8217c17fe1dcf0fef9eba4119a7da0bd74c7a542e0a49a93ed052ba62c464b2914a482faac5d315d3058950ba63e061712be74c7a242d915ce98ae4826541926085d05b4879a4123a0c353f948798c2ea61ed90f8a8f35ac1d30c01048482984140a1694b7b4c30043d3617db05a082424b1521694bdb4c324c1876163b13208266c3f36173306338823afad30c010ae48257419261ec90b64825c41ae21e6905a08597468c209090ee387e6c1336083b055385e9ced120d3b0fbd8581c2e2671a90f7e962a43f261694b934c57242e0e08870fcd8596c2c76082730e8531a618025069174887e6c17b6163b31d487b24c65216810578541a62b92166905b48f2daff5315c939d487e6cdb921e690f64828ec12760b9b0b2d8329c10ce3f1eb9d4c2a9c2f4e3f1eb1d4c300412ba0c930bcd858ec154e17a73b4482d043d920b130eee8774c839149a98b669cf22e353095d3f5482c4c3bba1e62bf54c5724ed1246c90fcd87b243cd26dc8b354c7a541a2a78a8bd54c57241b4e17a704338266c3f36165b0f4d834ec3d8e17c7049d87b242d921e692254d9324571978a9844e858cab1530c010f6485b24c9927ec92d948218414097f298ae4828ec2c760b9b0fcd835ec2f8e1f7906b482172b6530c01053087a22965316230b198da9417d563298ae487b241a8a0b1306d38266cea531e9b069d893dc175145298600857243c120d0905d4834ec2e76099b0fcd830ec2f3635c305a0538a613360b9b0ee38271c571946298600857241a0e0b070b838266c17361f9b0f4d834ec194e163b0bd387b242d920b1320e482d0414120ba906b88798ae0531ec92fe485b22c0530bb305e7500a649ee0d7105d457f269f9215c8b7e4c2f3410d94fc9aa648ca02ef93) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbff29da835c49f6a16630fe985e0c40e273b50f118e2bc17d54fb58f4a8265412ba1ddd0ff182c541ade0d0506619ced695d20892a9dac25742ed275b50eee87f8c2c4a17d104b05d6d6936a095caadac2e44d98965b586339e52413360d0934dac30ec2d9149b5845e85f8c3ffa56390b4a506d618020d0905d698912dd6b16cd3db453ad618020c93229a85b2418760a3b0b1d8266c17361f9b0f4d859ec3ef60afb0b0385c9c18ce15fb05b387b6c16821753385a9a2d63ffe16fea45ac2c542d0970b5860082474be6a50550630858c2be6b0c010ae48257413860a69042885ae4a0aa0af5063087984117a16c3050285a54b7920a85053187f4c12fa08c4aa9ac2d0c2cea094ca29ac30042b920c930fff83424168279490f4d85e6c2ea6099b0fcd87d4c18761dc704538359c3d920d710f34948d42dfd72358fba822f2a46b085d1a3082c74119a15cd0aff8217c17fe1fdf0f4a8773c2e0a6bd50b318d2bc2f061e23297882fac3fd61fb30b399b7542d163fb705bb8235c3e7e2f2f0bf75af56197a1e5d04499b7543f660beb0b1182d0c85616dd58f2e8224c12d60b1b054d857742f260d4321a4858ca93ab0c9306999fb52a3ab0c0106838c6042e0d7ed584ca8324ca5aa16c9061d858ec13361f9b0ba38331c2e0e0c35396ac5cccdf9152d5860085724132a0d0905a087a6c1b36099b05cd82b6c18760d07046d87b24186a0a69064a9b312c1ab0c0104ca8257419261fff215287dfc19fe085705db82d3c113e08df10389d194ceca61952aca9c954acaa1f93057185c4c1626087d045e918a42bfa0c350b999055416820d092684505561b36085b05cd8316c158e08c714c65595612ba54252eca85c4c1626087d262a822f2e4ab0c0106d38219c1336165b0f4d824ec6d014c5584ae87ffca48a17130431857f43dde505504cd830ecef295055860087a6c2e8e0cc705a082f341a120c6cbbcac30042b9209950f6485b241b620a69068482d043d36099b06839b6e418695d9584ae87b8c9bb27c15045e55656184e16270f138266c3f36165b061d85cec14b651c8b0cac30042b92095d0fff82efce7ca54252f0a87774b92a0da70bd38219c13361f9b0b2d87a6c3db6093b310a572563d2a095d064987ffca48a16a304e98218c157e1eef04b6878fc1a06171304f185ff4194a47150f1d8316c3f0e1ecd044651c56180215c90f6485b241b620a69314282184ba2a08cd3f4c57456132a1ecd04468361c170e178704cd82e6c3f36167b0fbd8581c2f760d7b0b83989e418695e1586008572412ba6c153e0a822f4184e1e2704cd8596c15b60c3b052d988563d9259790b645f0563f46420505895b0561802095d0fff8369c174e1fa726ec8266c17360c5b236498b24184e0b670fc385b24168208bd1738859843f460abf0fe9825b43f7a1f0d0f1f5cf962b920c930fc99579410ce165b049d87b2414d267b8aaf2dfd941802099504ae8324c3ffe68e50f6485b241ae20abf04b6878fc85ca0b030b8987c4c1a6616e306be830d4c50a17070b3087e6c2f0e1f0ca172c265412ba0c93045e8309c13360d070453830d43cc60d3305895a396132a0c930b1d91b243f360d3317885fd963ffe0ce30b898340c3c7e576584b682afacecb0c010ae4826543ffe1e690f64830ec1476163b049d8266c17361f9b0b2d87a6c15f6174706638309c2d4e0c670afd87b6c2e0e086705a0830d4102a5a6505df9b694fb4a08cd2c8c93c643ddd5a65864983424a4ca0d1d0ba95499612ba0c93069985ccc8d9217130afe829b2e8cb099504b887b2418760a3b0b1d824ec13360b9b0fcd8596c15f6174706638309c18ce1e5b055d857ec16ce1edb0b838219c186a081538d29f6942ca21768bed2c57241ad21730b6d2c324c3ffe17530ae982afc1626524504b68204cc1321e3eb8d2c572412ba0c930fff82334b2321eef278c85d4ce54a08bd0fd1913143e260d69053e8d352e54b0c9329228574c4f1942a5860082654192657250b40825c43d920c3b051d858ec13360b9b0fcd87d6c18ce0abb0f6d85c1c186a4ac50ba99dc96123a278cab92c324c8c0a70c52a1282474ea0a0c9320429eaa4a48a09d332925f496137e096d043f5b4963f5e096d0bd75d496123e096d058f59496f28a0c010ae49f09416825dc50534821443d920c3b051d858ec13360b9b0fcd859ec15f61ec7063385eec2bf60ca70b8385f1c2d720d9d2e745f0963d364e2906cd5b0962f7e096d0b5f5d0969962080caa12c324c2ea67ed90b33956143f363280a412c297c3cbe096d06af580963e6e0cb704b685adabf8b09c90449824a43cca1fef054f82dbc910a1f84ade2d6064f38a40f8a5e2c2654e4d263f9061a825c4f6d21ec8aee2c300412120d090430956148d0a091d3f6c5e716180209952c6285a0412e21ec9061d828ec2c76099b05cd87e6c3eb60c67055d87b6c2e0e0c35266292b162b920995064987e4c192a6dc906b49b3163da21630a662c324c2ea6091d18b485da2898b1fa3165087f4ab18b0c93230295d14e18b1f9330028338cff520d710f64858ec3f361e1d36e455d16ea0a4345204251d1614ea16ad06d582eac3f660c730fe5821ccbae1434586499151465020b090fcd8571c2f8e16671c2651516ab0a4c44bca2c30042b920c930f718342416821e9b0bcd91d2413361f9b061d8321c2c8e0da7062387b2410ea5c4529225291618e616ab0516549165f42095cb122c2d0410ba29a10f4d5711614d209d31e265311618026845068482d043d36099b06d394112d08b0c01314282184dd09504586008572419261ee3068485c4c16267fa905a08340c2ba609d30f4d85e6c13361f9b061d8321c2c8e0c470f64821d42d1a0a690fc65561619260d710f64830ec1476099b05cd82bec18ce15fb0b4285d4c10c61f44b742c5724990a1ec90f34829a48d0b1631056d8276c13360c5b0f6387f1c57196285860082d047d121e88ae42c36ac3f660aaaa642c324c1876163b04cd87e6c3d8e0c670be38e132910b) (ReplayFast.packedGroup 6 0x80104e4879741126505d36ae9d3762cca1e65048b85fc4169209f305f987ecc12e617b30465825ac3d1617c53b0487d8c3fb22602abaecda146ff9675d8400829c42e92342f04f985d6458e1735d8bac87d64c6bb0a8121aec30e42bb97d5d8f7a8573469fd6d5d8400826543cba17f105a4827cc3be60bf30fd9859cc12e617b304b582c6c3fd61e8b0f9c822e43fb208390eec857746e521f590f5e82d6415021fe70ef38225c2cae0b570b0b8305c3dca34e50f118235c119a1fa51dc797484626e221ea82ec5d8415c215e133ce5fe76129234e50fd8829c44a420c853ff659e76100209c9298e82c443c521de7044b8595c16ae0a971724975242fe21f9b0bc38589c2f4e5e9d046b9667612ba6f1d26a487c4c111a0c8d0bfe835f411795e9d84ca8235c3f4a6a9d0b0b825ac14e21fb304f982522d53b09950fd28585c14e2094904f9857cc3f660c730625836ac1636174b278e9bc74111a0c750f5682c7414ba39ff060b9fc7619861dd932a45bc764786095ca78ec7a543cba08930fb185d8c2bba17930fac8368c19ca1644a98ec200413920995044982a042f6608730539879cc1ae61fb30639859cc12e60b7304f98272c11d60beb066582eac10161f1b06a587dacf03a16650f328263c103e169f05cf8587c10be5d490bf887e6c129217c505388258c16de1fa526a45e0762fe209c904a487ec414e20c851a72824a4ffdb1e950f2e8224c42ae0a15041c878e42f8a17550aee85d8c2f260ad30f698c104104617bd0526831342f9a0cacbaf6c2004139209950f2e87cc411620cb1055885ac42dce09d7059b87edc4f5e09f30af982fcc3f660c7304b98232c1b56096b0b5587a2cdeda0d610af087cdc2b9a40ed0feb87c1473fe0a5d0b2e82c74183a0aad0616820b43ec609bd0aee503b63d2a0c150eec9d822dedb1e5d1a1787ce4107215dd23b6c36f4177a0a2cadb6c20042ec20ae105405cdb610021f6b191182dcc2ec20ae113a95b5b6117a1fa30ba95d5b61392161f0f9b82a5c1251796d84df835b410fd696d8ae68e4e292db15c904ca9c4c45d221f9b0bcd82f6c2c7609a70f6485b248f5a0c010ae48324c98d2486d0f04893dc2c1209e90578829743f820bc705cd8281cd0da1f930ee9949141025686db51887f9290db15c9064982ea41a760b3b04cd82e6c3b8e09c7052e82eb412660d9ca3d6c30d45cee354eadd6c57243dd24bada4d682ea2e75b1fb30505831a2c75b09c905f585fac3f660c730bf98582c6e3155ad8bec85bf2cb5b36b10ff5516b611820a80bcd6c2c842e420824b4d6c2734c35949ada210834eae35b2e7718c8546b62b9a61ad974887e6c2f36163b0f649f8242d9176ad860085a042c4233b70b8685bd43c120b09326489b3c696d62adba9485722855b33f705455f2b62b921e950449834a42f526d0d065982acc3f2a0a550f2a8355416aa688d21e69e0b416ee085f05ff857fc3b9e08d70fef85e4c16361f1b0fd9859cc19160a7305b5924b43e7e592d0b1d87e6c2e0e15cd04ca941a4f6d20c34ac96c7b242b9a7da0a496c7bd4dde209952006996d495ea742d061a931342fde0d710f64830ec1476099b05cd82bec2bf62fd7045c87ce43cb2210305a2922d41add742d8ae4859a416d2096937e65e0b6139a63ccac16c2df42bb9682d862282d2c2e961fb3063985ecc12d60a8b26265bf363d920a3b0b1d82e6c3f360abb0be38ec3c2ed16bcd8fdb830dc425e384f122058f36a0d24bc4a1e6c3004139215c904ca825743ffe1f7f067f8215c176e0b4f044f8237c2dfe34e5058d85c6c3e360c9b0fd9831cc2ce60b73064582d2c12160a7305b58302c1252568d0f77901341b6209710f34859a414d2544d061a931343c7e6c4d31a685b2418760a3b049d93c6413360b9b0b2d9fb643d360b67043391314168208bd049082df4a48a48852b2658d3610020c01064985bc4cf72664d056d87b6c13361f9b0f4d834ec2d4e328126a482d04c9920d3304908204c150252450bac959362d461644b326c300419261fff0b188794410c20ae905a091d242e3a0d332b2a82efad89b667906005313610026d8d0f2e5513618020d070b8387c1c13361f9b062d87a6c2c7609db3edc5013610021e5d0fff87b241876163b049d8266c3f36165b0f4d834ec2c0e0c270f6d85c1c10ce798d0f1f9b6365e5e2fd70aee87ce411720c3913975e636b1921ecd0ae4826541926173111fb825a417220c353cac834ccc1321694ab46c26541ae209e50f64830ec1476163b049d8266c17361f9b0b2d82bec2e8e0cc706138319c2bf617070433964641869688d8fff82334ba1a16ff278687b242c761f9b0f6d894e29e1b15c904b8879a42cd20a690b988265415b609db04cd8316c184e1f0726ac830d2ba1b50693bfa5b4362b92099506499a0342cd20b6904f285f9412d21ec9061d828ec1276099b05cd8596c108e0c2706338791c194e0867390685d4ab41b1ecd0b985a8363f56733104355c836f01a1fff0b7f85a3412ba580d0671822f459421f8d3206c35f418fa1f12bc06c2734a0d1580da5e882572d01b5bc5306a9b7d4d16a6ff52006c29fc3e7e096d0edf5bfd62d9a6bf504ca5dfd6132a08cd3934830d4f6d27da10f645afd6e4d20c350ae49bad43d920a690b668b2c2bbeb099b1d575b7d6132a1fff2aca996d4b6ea0d09257a830d4102a16ff337a825c43d920a3b05cd82aec19264cf53b92834cc2ea566f58649927549d6a1753048e906d295eb170728ea87e6c12e2163b0f645f3d61126179311248d13a99eb0995207a8325493aa09710f64830ec2c76099b0fcd87d6c3db655b4a07ac324c3ffe1753275a825c43d920a3b05cd82aecee4a16feadbac2654192616c9061d828ec2c76099b05cd87e6c3d360b5b0b0385d1c198e16a7055d8329c16ce17070be3830d4102a68b53db482334f4ea46750ba993ad4123a6c74a33adcb5419257a7586498258c1a6617530fa98247410ba0b1d04d6931d4d8eb097113c6531d618020b4104498217c2bfe))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c93b4f182b5a992717c71a3082974183a0b1d30499204ab12709950bc38ad5c3f3615d512405824e2b920c9306138589c13361f9b0ee385cec2cce3461052e96c4e3c3a2c14b589c7cdc2bc209e1185e82ad4dc2641130fcd82ddc9a27099504329684c50c21eab0b51825cc19d6511316eb99442a2270b59042185ef28227248129098210c5bad6e1384ca8d39416ee0b1b043287ecc15565a138416828b4183a16a311085484e2f8e3461052e83074163a082d055585aac3f660c7306d585fac195a15f50f115204e12ba08bd378e8cedc111a0cb5063a820b4b90a0cacbbf1c7a54132a15d50f828b75c3fae2fc13ef187ecc13e675e305aa89ebafbc70dab2ef1c5dd4f7124de384b190622ebc70bcb0555829ac17d608230621888bad3c7080104e487a54132a1e5d2e7e82d542f2a0c55050c8206495fa42a30f98822c419620ab10b5885b9c13ae0b37043b879dc83460d610af087cdc2b9a76633db187e6c2f8e5d49052e87c14163a1fd720768332c3d960c7305b9835ac2f5615dd0fb182ab2f6c71e5d0bc38589c2f4e45630aee820e43b8a1ecb05b985eacf2120b77063a9958ede3a088ca2b1c265412d60d6b0fd9831cc16960ccb3b0482ddc3c72599d19e787e94186d766384ae832f4e0c624813bd187e6c12d60d6b0bc38589c2f4e1fb30639822f415560ccb19db85f14196a0b7704b1828b4de3a16a304895c18e132a1f0516eb87f5c16b21dd920768c6c4759d77a38f2e8257449021f9b0bc38589c2f4e08bd19db832d4ab461dc5046587ecc19160aab31518eb3aab4709950eec87f5c73fe165d060e9b60c186e0b770fd29667283471e5d12eb83524107209f30af982fcc3f660c7304b9825ac2d561e8b0aee91db4117162a386de828b28547080104e4826543cba4303048883444162217110f1482b9c3bce08970b2b82d5c140217f12fa18a2ccf3864a2306a4827cc2be61df305f987ecc18e6167304b98792c11961f2b058d85aac3fd61e8b05159160c11721dd9041c8235c182e15dd0fac87af4177a0dbd0b0b832143c460a2d0fd285f14119a72f123e19e774181a0a96a511c26543cba089305388eacc2c2e1dd9041c8305c2bba4bc30fd98792c11960b1b064285f142ec608d70bc987e943f0647c333e1823345c920ab51d2459f0ef3ba7bc2a3e1df574f7870a97055a8333474914bc384ca8797419160beb045c8235c3d7a1fa50f1182334199a0a973cee9f572f38709950449825ac1ad60b6b0bb587ecc18e6167304b9827cc3e160c8b0fc582fac1996080b0f8d8352c1a921f39045c829c43bb208d70b0b83214182e1fa50be285d8c2f261f533fa1833643fce30410f7282334cbba5d20bfa1c310c2cf15f4384ca835842bc20c49054b8b9248886096b06b585dac3f660c7304b98322c16960bcb05558292c19960bab06a58235c9c8609f90ee28eb3c182e0c850fac85e143e0a39ff0b2e83074775d4e4384ca877643c720c170f828e7fc49027d5d052e87e6c3f4a0b1d0bc38589c2c2e6f1d19e7822343d8a0c750f565110e132a1e5d04ae97a0c3f6608cb058d9160c3bb20839060b857743e0a39ff065e892042cba1f9b060e85e1c2c4e08bd19db832d4db06161736018235adb076b0306d187d2c3c5a0b7304d55160e3cba32b31bb787d8c9e3a15dd0ba587d6418e60a8b1d6757a0e19161f8b05a582f2c15560a1b046b9520c3f365d491a308af5c183a08790b3c82d6412b20c4304da85e8c3c59548384ca879742f0e16270bd39bc74b33a088d0fd2831d42c2e6b031d6787d642bba1f631bb785b2c12e609eb05a185bf2d6071e5d041c878e42bba0da30b2250c0e139209950449977f43cca0b17049b8263c103e169f05cf85fc498060d610bb085784b6da0c490b0f85ecc10e60a730fd9831cc2ce60b4b06658202c81da17c5042f85abc3ec61f052fe29b00e3f4a7d5ca601c2004132a1e5d24fe8bb5c3bb208390fec85abc2bba1f05237e82a042f661fb304f98322c17d60d49045c829c43d7a085f05b78788c3f4a08cd06668d3fcf3ba161eaefed6bf4100209c90bf8824a4636617f30fd9827cc19164efca4fec200412d61f6b0fd982dcc13e60c8b06b993bf61a921f39063899bf63fb20a80a37ec31c48e123728ad7ec5d8415c22520a57ec224c17260a570fdb8a2a46f1a3b70ae7ec26543cba08933af69cef411060a8305c98295c3cae0c77066787b7c3dfe0b5d0b498264c2fe2697d06b085784b6da093f0bd9821cc3ce61fb30639825cc13e60ccb06a58252414e209ef0642857fc3f4a40ed16299f57414dd697d840087a54132a0b4918d9827cc2be61df305f987ecc18e6167304b98792c11961f2b058d85aac2c361feb0f45828ac515234210f9c822e43f2a08cd0eec87f642bfe2c53053799d74150209ef064285e8c18e21dc10fd285f14145a1e2d397883074181a165d049f9e77473fd73bdad5e91af4ad7a736d38ee85d8415c25b6d0bd9821cc14e61e730fd9831cc2ce6097304f98272c11d60beb066582eac3e364ebd86a59daf62fe27f9cab5ec2c5c126e7c3ca35ec244415ce7c3cad5ec200413921e9504ca908f42ec20ae10bf89dcf4162217110f148af5c3e0a0c170eec8305413f20a4b0b25831cc2ce6094b05658813c81da095906425dcf613920995044996db42f6608730539879cc1ae61fb30639859cc12e60b7304f98272c11d60beb066582eac3e360d4b0fb5825243f620a71371e8799481da1f050b575b8f6190a34e53ff689482ac7b1e9504498948415ca1755048a85e4c414e0c43057c8208a847b28b338ee5f0f6139209950f2e98b741ac26add38ee8779c112e165705ab85f24105217f105a4827cc3be60bf30fd9859cc12e617f304b582c6c3fd61e8b1a7287ce411720839046b857743eb21ebd0b0b8788c3f4a08cd32eede774199a756cbceec3004662e69dd8bf09277618220b40b8eec20043cba17f105a4827cc17e61fb304b985ecc12d61e8b0f9c87f6410722602b56ec200413921e5d3a6e8224ac5bb) (ReplayFast.packedGroup 6 0xb2b0546954d2c557614b122050aae3cba08930f118588c188608fd06a188132c957176d04df512ae15020ca10f508c662d157080105f587fac3f6616730bd985a2c3e7208b9061c8fe72ee570801065087a841a99472b8b458dca448e15b2b842182d645b214b2b8f118588c10862fc0b195c200412d61f6b0fd982dcc19161fcb06b9994ae3e720a0d2ce48d08ab2571e5d17e0857742c4617d932d6584aea7960ba8a095c5c4c3e265e2b84ae8324c15c61ee336b6558ae117a0ce30ba9518ae17d61feb0fd9859cc12d6168b2626548ae13921e9504b582dac3f66167304e58202c76e23f48b215c57342cbd442b84008272416221f110ba6520ae3d2a17050af08588cd2e24bcabfe5c21443ef15fcb8f4a8255476e2378d0b1155f2e145a17491cc785aaaf7971f43231c8588c97971feb28e594d2aa797308f064958f2e3d2a0c8b0b4587a2c3f66167304b98792c119615cb05f99692c2eaa164906c283212a39727292ba55872e119a41cb8f0e8314459ee5a0cb765c5fcc101676cb8fd9859cc19160a7305b59fd2ab5970bdb0b7d877ec2d0a1f7105a258b2e2b9209950b9d833ec175208950b6885812a9970da704338266c2cb61e9b069d824eca39170cbb2da8f002a19716fb0efd85a142e897f4b8f2e96db4de971f392ba5964c2ee9709e906ce55d2e10021f391b9499bf2f69708bb05d456d2ef2961ec8b5a5c7ecc3eca264eb9a5c3214b495534b8f2e82fac3fd61fb30b3985ecc12d6168b17eb8577410721f38bca5d00a42b91594b97c0891247a5d494b86cc82e641671514b8af19da22c297080104e487c0411020cb1055890d24701e0beb0fd98232cb4971e950b0a85f129497099b06d35c92e3d2a1e5d06ae832f42e0a404b05bb5b12e132a0ac3064a8cb3c3e66099b0673830ec17361ec90b648366c167664c8a025c224cf616598b061b87d64cde61fb3046582c6cdb1624412ec5829142e960c730bf58588c8b162226aec5c368c196d6d8b8f4a8c10419ca17eb19fb93fca8b171e952bf98224ab317670b36459862cc04a16cd32595862e132a095d32da956548a52742d045e9f2b41ae255850ef1833543d920a9d061d824ec1336165b04738219c60996c8b84ae8324c2d920c3b049d8266c2cb6174706638309c18ce0867045e9491410c6175305e68338cb192520b0b8959c2e12ba450b06495ec2e3d2a0cb30fca8295469ca0b1b0b8d87ecc18e60b4b06658246c9fe60c373c0585f128a1735010fcd85cec2cce7c0b0b64830ec1276099b0b2d85d1c198e0c27043382f34117a524504f18218cb19217130ba99482ec04a15fd054e87eb2f81715c904ca8582412120ba93e568279419aa2c4cbc05c572412c608e30496980949a9258c923a487e6c3d9224f719d453fce3cba73f30fc255fce1b2a16150bc98c1043d4617eb19fb83112e7e70dbd062254fce132a2dd70f828bf743fad5df3a7c482652dbe71e95056b917ccd3e61e553619517ce3d2a1e490b2a83522d3e709f30ef982fcc3f66167304b9825ac3fd60a2b25f453bce2b925b13064955bcef95a69acb379c797416960beb12e682912d5e762f3065b52bce19ea0b40b979dbc743e2552f3a5a9992cac5e709950f2e9b74cbba677333bb98d39416ee171b0f8d8219418e61673066582eac16d615dd05be9bdccbbc616b6b7b9c5724f2e60c92bbb9c7974c8e60d6127999b9cc16fa7c73066682ddcdae61fb3064582fac652e1f38b6b9c5724192608cb06d5979cc2d6e7973bf399da243f36173b0be38599c68c225cf052e5f9ce12c66788af39c25d4b3656e738f2e8577412d61fb3064582f2c3f960aab0535857ac17d60a1b045c931ccf8e71f3725a98cc5c16ed4c7386668788cd566160cb239c79749e6654b30f9b9decc2bba096b05b587ecc2ce60aab05f587c6c199a4488bbd9c3004132a0b7d34d987ecc3c560b2b06d5859d4b36616b7166783334d5121ed50546954d459620b1d0fc89f6244d5159b3a6f185ab2d3671e5d064582f2c3f960aab0535857ac17d60a1b395987ce4117208fd057e8208c181a6ab3a8449f74c981172b3844987ffcf9661df510015f2ce132a6a890b1187c142e861fd6aa59c2ddcc96715c9166b8ad5cf9261ec90b6487e6c2e7617c71a30829743cd209e905d453ccedf120994bb99c2b5ca8660d61185e87cdc16ee0c0104ca82574b12651330aea892043f36179b0b139bc74191a088d38999e4ce3eea08f5045e87ed416817133b64985adaa26715c90f2e8324cf9261f9b0b9d85f1c2cce3461124082974183a62330aee82df4efc625cf0b5b588ce12d61fb305e582aac785d6c338f4a82d54c3a634e4aa19c79741a9209f30af9877cc17e61fb30639859cc12e6096b058d85aac2cd61deb0b0d87fac3d1615dd1a7287ce4117208fd041194224585e0c2d3ee9c96bc2f455dd38b4c82652dba70995065e9f94c2d6e16990f4a8b33ce6a67ed305aa8d394dc2661d3858d8bc244f5d7ed384ca82ddc8ea60d61266987cdc2bc209e1185e821949a265a130fcd85aac49020c730f8285fac7ee21fd6a669c265412ba589337a982b5c81a615d52ea487e6c2c4e08bd378e8b0ca81a77c930fcd9c18c49016f5384ca8257410ca5b892aca9c8d28ea7099526c983524af260ad6a5a9df64c1801735384ae832d4156a1f373049822f43eea655305868340c16ed65538ae48361c2f0e099b0fcd834ec2f8e346130a9c29743c3a2c28bf29c26543cba095d2b499264cff260bbd055a826f411721f37054587a2cc1260c7304b9822f42e9616ab05f982914185a0d49061b8307415ae0b770bd28d1845e1a1f9b067193522ff27099526c98352415ae0b772bc9c2194b42616ab063982a2c11721f5905ac830dc17ae1ee536c95f64e3fc20a1105a05b64e14a22cb0a6c9c79742be60bf30639825cc2d561e8b1a44828b2932709950f2e87fa415320ad713d78d0bc2be60bbd06de92912ad27099506b085a64132a6b1305bb9624cd9260865264990a4e3f367c938b1385e9cb339)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x224904198305c69be1752afc3c300412ba0b7d38c387b9c2bc20a971d4087e6c2f3617870b13822f411ae6f1d0f4b83234111a1fb505a0823d41b2e458786b69a78af30f1e950b729fd0c1886370eb8c3d8c1c13295187865e93a1ac30f5e8704ca5061e3f660beb1b2057a1e10ca64b2b743df2b4a3594e8784ca85a64950e6687846b857b417da0a970af087b9a950f0995388382734890e1e230bf5831cc1096648715eb94b6cde0d648785ac829e2890f1e9504598295469ca6f07058d8af5c3f661f8b0b3c5fc1e3f660b1b1a725bc1e12ba3a810fcd85e6c2f0e1627045e826548a0e43070af087b9cc60f0865046b50c1e18020a9719db85ed416820cf504469bc7411ad4507b48382a5ca6f608d6b483c5784ade61ee6b883c210c3fce2bd704e6829442e620adb04ed8266c18b60c670fe38f0045a52165cb503c7a54154a7c06b903c210c16b2284eb103c7e6c2f3666eabe03c26543cba45fb04598d39411ae0b1b0b8d87c6c3f660c730b398322c3f96172b05b587ce411721e590b4c91feca4b615dcb3fdc57b4a6f547fb84ca8797416b20bbd0fac87f9c57ae16170f7287e94139a0a512f3d879b42bda160d054b517ee132a587b054b85a645c9262fb2d958af5c132a6efb296d93beaddf715ed046b53bee132a747b0f1187fac2ce6168b045c87d642c2e08d70fd294deac5f71e5d2ebd9cb6cb1f60c8b0b4587ecc2ce6096b0ff5974c42bb958fb84ca879743e7208b90f2c8235c2bda537b0b6a87e942c2e0959041c87f9c2bba096b0fd982fac3c461783201d54deef3ba2b57214989202faf71e59201d575ee132a2bd70f828305c5fba592ab2bdc3004132a1de505f28a3846e221f9b0bcd834c42e620da124ee579ee132a3fe10f0e859743b8e0bc70fe38209c13360b9b062d8596c2cf60d7b04ed8221c1af20d3135f4830d2e8f77fbb0f2e551ee13b63ab1223dc316c3c3a3cb0ac3dc7974fd765b2b0ff3996ec3cda77bb3fddc7af411726fbb86459ccc42d1577bb84ca8788c3fd616730b4585a6411721f5904e6829442c2e1ee536dd94b6ceb756dbb84ca87e9411ad75bb96589fb6c3dcd65bb8f2e9c6ec3c463a490ff582ef4629171bb8f2e85af43d7a3df10b065faee3cba62db0ff3934ec3cda69f33d9d942ec2bba096b046b87ecc17da16ed0f858322c3f960aab0af587b9c1b2e1e97045c8283419b20a430538917cc2e5a5088a85dc7974be761f7d047e8c442be771e5d0b11932c43fd60a0d0b3982bf44d617b3b8f2e8788c56520beb0ff587ecc2ce6096b0b458577415fa1f38a69dc7974e5b67e3b05a18588c17d61feb0fd9859cc1656168b0f9c82bf416997e3b84ca879742bba096b06b582dac3f660c730b39827cc3e160c8b05a582f2c3f960beb0b95879ac3e361f39045c8788c2c462bd70f2c833642f06169925ed9376c2daa403b84e68294411f2097b06bd8266c17360d3b063382f1cb7b7165d35edd3bcc14b94bdb844987ffc14661e4d064e82034141a096d06da5376e112641db0b068c2bc11261ed30469836d4bdb60a71062285b148be541dbaf6d9fb6e2eda1e96af6dc7b9c132a09cd05288b2c41a9a1de5053a9a6b41b2e2ccf33755cb6e132a52db85d98235ac5b709950f2e8270c1372425b34ad82b543faa1eb31e008299c3cce0b9b062d823ec3e4e1e7b0b5c94d6c17d61feb0fd9859cc12d6168b0aee964ac3e720b7d060b857645171535b8f2e8788c2c4642ab06218250c449215dd060b825ac180a1fb30aec8e4a2d2b71e5d04499166c9cb6615b8f118588c85560c430519883da9cb71e5d05f587fac3f6616730595825ac2d1615dd0f9c9496e15fa08fd05a65096e3cba1e6d382d82fac3fd61fb30b39825ac2d160c2b0aee87ce415fa0a0cb82dc797411261e230b1190aac188669f10aee85e4c12d60d6b0bb58235c18661fb30639825cc17da16ed06458332c1a961ee706cb822e412b217f139a55166e8536719b068b8595c16ae649ab8cdd486cfb564e9b32358788c2c460c43334d53a6e1246179f04ff9cc6acd37691b383590aac18ca0b1704c78207c2d3e0b9f3c0d50a6e3cba08930bcb826dc3e3e0d7f32359426ac93709c90f2e8224ce6361e2906ab97c6ca1371e230b1190aac188642b0af8dc797417d61feb0fd9859cc1656096b0b45857743e7208fd22155cc6e3ffe521b3ed59746c19fe551aae8dd546c2eae09cf05ef9e06aaa37646b0f118588c1886611b348dc797411261fff044f9c86ac2371e5d04499d86c162e721ab70dc266c9c37164705c65d86e3cba08932d0d9e06c131e721aad0dc79741126081f390dd0aac8561521b8f2e87cc4126e0977323590aac452e15dd04b587ecc19165c6abc0dc26543cba08932ee99f6aca8d60d230f918364ce4d61def3a7587ce411720d5904e69afac3f4a0bfeb5f5c2004c5d61fd9054085ecc3f660bcb0fe5907ac141a160d06da987ac3c1e3f71053a8ed4c10fe2ccf337595bcac3d733b318d9507aebdd67eebb2558783abdd77d25166799bac7ee23b532b7959bae491e0c00a375c27243d2a0d4d1fb8942c411a20ce90baa58bae10020beb0fd985ecc3c560b2b22555d3ae10020995064585a2c3d16098b0fd9859cc12e60b730bd985fcc3fd60bf30b1582ffc3f4a4e6b0f07985acead60a8104908273418027d25166782d0416e23f711da98204472d1756b860085d04139a7d25166782d047ee20be106848ed4c8161616b850685834dcd616b504df5b9ae4d720800a735c200476e264ab0506858342e920b490ae085a841501726b8f4a825643eca08b9215682112b8d708010f9c822e43fb23f9caa35d61acc8d71e5d05f59a2ac6761586b8b1182d0ce0d5486b8bb68247ae0d708010f2e8577412d60d6b05b587dac3f660c730b3982dcc1916172b0495835cc3e7208b9054683564ee560a80bed5c200413920893065882ac42c5216773355825ac1ad60b6b0fd9831cc2ce60beb066587c6c3c46162306218910418665a4ab355c79742bba42ab05f587ecc3c56) (ReplayFast.packedGroup 6 0x6db6a5dbc272c2b961fb30b3985ecc3be6168b21b35b6ded36e3ab0a6dbdc81cf36d75b79b278e0bcfb423ab0a2dbc7c1469fd79b7b8db85d84ad6d69b786949f684781171b78f2e9c81cad6e5b6d0570835cc70e60b730bec8aaf2ad6f646b1b2059adee56e175f0b6f9895cc1266f1d0fef5cadea46e6cb706bf9895cc1266f1d05ff5b2def16e58b704db9895cc1266f1d05bb5e2de14ae72a6ac5bd82dc3cfe625730499bc742bfd60b78ae48324cce6e1fed0b2e85f1c3f3678170bbf59cde9bce5257312b9824c3f366f1d05ed858ec2f0e6d37231b5f4de5fba67d6ae9bd24dc18016d378600826547456088505578bf74cfae25bd0687924de2d921ec91658831443f220b41057885984c55a76378b868266c3d1a3aaea31bc26543e0a0d6ead1bc30042d922cb106848c8a2a46f095d06498220c3d060d8306a98595c10ee09ff061e8214c14a63a2b341bc2654110a1f050f97859bc5fba31a11b5099f5c4b7a160f2deb877facfaf2fa51a7296cacb2555bd78ae49875c3f36179b0b1d82a9c134e17a7372b85b2493ae0d3b059d8266c17361dc704e39dd2c14b949d7b8149679c1026580cb0ebc2004180209c90ae487a542e7617c73a0b8597414ba1fbf0f5f830743c3a0b1d05d487da413d22ad1049485b243d221f9105728330c1876099b0f4d82d0412420a810b3883564aeae0b551a72831a416361fb3050555d5e3d2a4b2b16e498eb4188608430bca9f3d42ec673b4b1abc2cc486af0c6105a05f55e2b920b3b0f2382ea43c3a0a690bc65955e2b920a5d04f48d6dab2af17f304058302c3f66167305b982fac16d60c9b36985b95e2d921ec9060083424c9920b41069d85ed43f826e1aa52bc25ac16364d30a92bc599ca0ad6257b7f39379c78020c670b338266c3f360d870b139bb9a88af170d06c385e1c13361f9b06339415e780262e6b02bc224cd52e3dc8bfcbd34c4d2e15f978ae48265419261fed040e87e5c1b6e0d4f0faf825fc16fe080f0b66821942f3a1dc7324b85f1adb2f0c010ae4826543c8209410f58826c415520a7706bb85b5c2d9a0865166b82b22fd2f165d0f0e9c4c2dd2f1f7b047d8266c17361dc7059d8299cb7b55a978ee382972d52f1e5d0b118788c1a8630fcb14bc5ed46b860c8d20cc878ead92f63170f3187e6c154d5497843295d9ac92f099b0fcd87a6c96a67816b44bc995c1251489784008272416d61f6b0b3982dcc10160d730494885041501571784b582dac3ed61fb30b3982dcc13e6080b06b99969ac62f15c90b9d85f1c2cba0a5d0f0e82ea4e26209e90f8985b243cc60a3b05cd8329ae22f0d0f0ef687cfac22f78170fcd8599cf42e0da70fd38266c18b60c270fc39bb9af42f0801060087c4c2e265e2b06138266c3be20d870540822342e825ae6ba0bc57242e7617c730a985972f02f17873e495605e2b922b573e4987e6c2e7617c7052e82a742d3a612ab7f3c5b34c12662e726f387e6c2f0e6ee6bdf3db79c2e915be784ca8324c136616b30ba954f9e2cba3da1042650f9e3eca1754bef3c5db41ada0a3eb6f3ccfdc2be54de78bcd8ad243f36173b0b3393bcc68c159e784ca85e94b69549e78f4a8224c152616150fa185d547d9e0a22b773c300412ba0c8d044682ed42f6a4af3045e56b9e11ea0b40b573d2d4c2f361f9b0b6698b9e2e7617c70b339af6c68c16ce78eec8209299cf15e104818a9246cad64e784498240c6cae1fcb1c57932c291cf69dd06005c39e2e922f4505a45839e3d2a08930baa8f3247b616f678ef282ea29ecf53cb17485dd9e15325767998b94bcacecf09c904ca87e9410ca1f6f0afb85d24169217b11df850d9eb6da65670f9c5759e132a08653fa58279aeacf08653fa5827dacacf6c67045c5159e3bb27166bcb3c5ffcd26277890bd35259e2b9a7610b8b3c5734bccd51678bfc827e45f820b59065c5799e69fe4266b733c26543bee160f04878343c11ee16d70b4c9899ad4cf08010b90916b4d60552678bac99bf2c4cf15cd33fd5099e111e0d6f2e33c5734a6f56c67840082d242e920aa104e082a0288cf080124a587972b0cf21b104f95a19e3d2a0995043287e943eee0c8f0b8285ce4df4f0c8b186782a2aef4f3f0d1e0055e9e13361f9b062d87a6c2c7609db14fb52e9e2da20804b9d3db69c3e5d53a78ae48265419260d6505b2830d2db4f099505bd98b2c3bca7fcab2d3c2d242e9279a78400827242f62087114f85c69e15c60a9d0bd65869e100209c905f88fbc2bd4f4ea717eb95a9a9d4f46390fc194bc2ad4f08010b069aac414197aa7b2dd87974a176632b0aee5ca9e100209c90f4a87ffc1a020b010b80824441a220b110b8887c443c520ae70ef38345c112e1797042b8595c16ae0a01041485c14e24d77278ae4829441a6216d10b4682ea43c3a178d06c68590c10e9632784658332c3f660c7305f5835ac2e366d30aa93c2bcc2de61fb305b9825ac16360c1b36985c49e132a6a0706b09461c2d3266870f4a826543cba72c7045987e5414aa1e551a728235c1636171b0f8d87ecc18e61673064587e2c16960a4b0b9582dac2bba0b7d2d6397f1c57ae1f05043c8305c3c7209f8afe3c265412ba3a810fcd85e6c2c7617870b1385e9c117a7ec7043287e943dce16170af0820e4152e2e01378e8305c191a088d0f4b8e7fc1afa0a712a4182974122609ad06cb5fb1e2b92537b054b85784998e1ee7056d91904f95a71acad63cb9241686167505a65cb1e132a64c70fea8f004139a1e5d14079bd1a998f15e10f739bf8472d164c784e690d1ce18e15e10f7396d1cade570c7854b8235c56ae7c930fcd96d1cba916f47860b99d1c2bba418704b559d1e2fb217431cbb8588ab68f09950f828af5c182e79872ca59f3d2868f09950f2e822942baa5f870aee825ac16d6176b0fd9859cc12e60aab05f587c6c19561e230b118235c132a0893043287e943dce16170af082a5c750236ef0fcd85e1c2c4e6f1d064687a5c196a0a7134238268c2da645f10b16835b43b99684784498324c2f26))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x429f8600825742f82640d043a5327e3bb21f38ba4fc5cc45a527b8eb24fc771c3f8e099b062d8276cfadd489f84008272411620cb1055885ac410ee1e770b0082f24d5e5571fa9d396c7c1a0e2b01337556c7ea74e0d070b8395e9c3e0d531f8f7b82fb410bd431f86669ea9afa3f080104b587dac3f660b730645835cc60e1451f8f8d8d292f23f0b7705f682b5ad23f44f7330f82fb42dda0ad70f7b87fdc8c3e0ccd053a8bf5ce7e22f76b30fc217cf43d461fbdf88d392f43f0b772d0fd4abc5fad6a1f84c4997bc122e16370b4787fbc153e0d9f0b0f8217c2dda0b1f06669107e14ea15e12c0fc7a543cba0a0d0fe5830ac1456162b0fd9859cc12e60b730bd9825ac3fd60bf304c590d9c3e720b550b11996ec4ead63ef8bf88771287df09950f828ea0c2d5d6def8400879741ab20b5916c0597be93de59ef0fc75e7be5b1e0994acf7c773c2dda2bfea4f7c7974112662ef056e8320c15060a570fdb824fc2bfe16ed0b5f85efc199a0c2305f59373c3f6617b31eb858bbed9de0d573953973be199a0a96b677c79741126636f0b6e8348c164617230b3b82cfc17fe16ed04df821fc2bc27f6f84009f03cb6de0a8105f8835d42d5a0dab249782eaab6df0c710b5a828b4af963f89055558dbe975e7faf0f9f5f5be166217310fc883144eadf0c01340085722cadf0c010ae487e442f820bc13437979bc18ba169d054e939bc17515e6f8ee38da24178d4e6f84ca8324cf8de099b04238319c2d1a175306c685f941a8e1769062d87aeaf8df09950649832ec2c8e588f0bb48291c2fca0c5b0f3385d4ad0df0d3b0f9d8266c18b6164705238b6c2ff5f47af0fb085b8416ee1fdf040094abc150147af85bb87f7cb31e1dbeb5d7d7f3cfc5d4baf8400827242dda55af0440822c419621f37185e83334dbe555af840087974e55e16350f1a8797c14be0d5f27578edc42fe61fb30fe5833342fe94eaf8af082724181a1fcb051587ecc12e617f305f99c39ae55f64af369754abe2f660a7306b987ecc2ce60b7305f587c6c3ed65d2eb257c5784187e0a3f2db682b842ec217b30439829cc3ce60d730fd9831cc2ce6097305b9827cc139608eb05f58332c1756080b0f8d8352c3ed63b713b5e574be199a7f96b697dff3c905d4d2f86498587417a6098cb297c59ec3ef678f6bc97c91c4735e490eb497cee0413e5492f8fd9831cc13e61ff322bb504beb7ee0c00bf17c27243d2a1e5d12388b88c2ce6080b0ae587fac76e20b490ba4857c4c34e09290bd9835cc10d21fb305b985d5419161f6b0f9c822e42fb21ef91917520bea05e73f7051f540be3d2a618f3a7b822faff9f464f34e757f3e3d2a7f8f062a82864a4562b82b3e7daf3c3d2947cf8bf9877cc2d164d76b5e7c2d5469ca0b1b0f8d87ecc2ce609f30645829cc86cd4dcf85f587fac3f6616730bf9877cc8aed59cf8af69958ad39f15c904ca8324c9a9e0bb33a6787fb4103a1f9706db8353c3ebe097f05bf858fc18ba15ed0ee385f1c13361f9b0f4d8309c2f0e48e72667dbc74ddcd74cfb2679d53c132d64cfbc679d53c187d78cf8af690d3ce19e754f0f5f5c33ec19e754f055b5833efe9e754f068f5fd3eb69e754f0adf5bd3e76e2342ea7a7d239c2f361f9b3a0b91d3e18fe69e30adf56d3e9bce609329a79d53c149d534fa4739bc74c4ad434fbaa78257afa9f0c5116085753e2e060b0cb6a7c7c146c9d4d4f8edf9d53e18e25e4f29fb9153e2e92794f84f982fcc3f6609730bd995c3aa29f2e231ec18de22829f0aaf25279883abc9f096b05b587ecc2ce609f304058de228c9f624f1a7282c6cd89e1f1aa527c35644cae3b70a927c31443c61624fbac78edc42fe6080b3627c7ecc2ce60c8b0fe582dac10021e5d1b94822e43e7215dd0ee082bf41819404f8f818244aff1f080104e48b88c169217490af88270417626896bdc7c57242cba27890ee387f1c13360c5b069d8276cbb1f0b310b988334455e1758f840083334d3e678f1146785832b31f518f38c78333449d9718fa94787a52a31f1e9530c7d9c3c10320a191db89223c4a414e8fac4782ea2ed1f15c904ca836c414e20a8f101a87d5413ca238528fb54a3e14323b710bf98202c3f66167304f987f2c15560a6b0539822acc11d588f8f0e85a345e71488f8bf987ecc3f966a0eb047c224c3ffe0c710b5a8352464061dcd100155c3e3d167f4ab387c2004921e710f04f9857cc17e61fb30639825cc2f66096b044587a2c14560a81045c87ce4989a1ea1066c82ad41819490fa8879c43e67660b48a887c20043cba09f305f987ecc12e617b304b587a2c150208b90f9c82d6486b96a0f86669c122941f08010b3c87b0418f1620f863883564685d7c0f8bd9829cc3f66167304f98202c8aed640f8400827243d2a0b551a7282c6c3e360c9b0fd9859cc16e609f305398302c2e926cf705a459fde2b920c930b768b73ab7ef1e1105a08ac042eb573f7b8ee94fdedd963b70b1fbc5724132a4af70fcd82a1cc3ee0adb0b6d8266c17361f7b06bd835e43eaa1de528fbcb83c100961f78ae4826541a6216d105d4877941af2097b0bbd8266c2cb6084705a39dc9a95ef15c904ca87b6c16f60d3106bc85b44decd6cf7863887ec453e174f78666829d4f1e20a0ca27bc3334e54d78f78b5c82012b1ef15d52bbb5a3de132a17a537438f00418ce096704cd8596c187608bb2cf35ddde182a6ce6abbbc26543faa1ed52e9b5edde3f365256adbbc79742f660d730fd982dcc19161f6b045c87ce43eb25930a6bbcedc486cd7577851f915dc17ed6577a6f39239a8aef3b712bae5e5de132a0bd51e008e5a42d9244210633585de2b920c930b9d85f1c5a821fed040e85e72acef75b718d78d93c511e4f80ad3bc20043bb20b3932a48330447016277860082574191a793304465b1de15b61dc72d06951de3d1a165cb23bc5c3488ef1e8d0f185e1de132a1ed50aea99ada90ef1e5d0bd9835cc3f660b73064582fac3ed63b17045c5dede4b7a7d36abdbc5724132a0a51044296834caf6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15cd2bb39e775d0820bf6eea0c797411260d23059185c8c3e460d9305ef82cfc2b9ad8410f4a82654114a15d50b82ad9041ac23a810fcd85e6c2f0e162757208783c17fe6f1d2ce7989dc18ea5b6d043f821cc2fe220f10b566b906132ace41843282ffb1c8309e906d687a236c830bff04ca821943f4a1e0f0ef7ae404e4d61e6f0457a090491ce2b49166782c7410fe17f104df82ab562020a711994836ab04833a811cff9fdfc3f360a5d0b2e85e1c2c4e09bf058e83074de3a59cf0538989dc18ea0c2d043fae106b90a08acec20c2ffcf3bae84195ab9eddcf925c84184ca8797411261fff0f7ab400412460d23059185c8c3e460d9306ab85d5c2cee097704e785e7c17be0d7f04ff833fc2d32fd8104828ed4d17023a2b5c8076e06139a5256cdc0c7a5417dacc0104d28783b17032fd70f70823842f661fb305f58ff1c3d2a1e551fb87f607a50208a558c0835856502f5810af095bcc3c1df581f0c08783c7ae20a490fc485ecc10e60bff0fd9831cc2dda0aab05d5826fc10fe0a2d04fa85ab36303fa8150c08783dc3030bed05ff6860617fe16ed04df821fc199a0a750400828343f96082b0fd9831cc2f660dab0b5585ab417120bf11966828b3f5031e955940826943c1eea81ab7999bac2f361f9b04e698b9b6503a28104ca74a06132a20716140a8a0617660bfee140c2ffc2b92e8016600a04053202ad010f0799bac10221e9b0bcd8296c13361f9b0b2d830ec19760bbb04bd8341c3b8e0da706b385cec2cce1e270666adc042de21f4923a2821fc3c12223705d4828c410623b0f5c8085da43cde091d2ec46dc062b9209953bdfbec04186a166904e68ba43f60315c904ca8257419261f555c80879bc112a0c9505d485d4c3cd20d710534913143bde09d9045e9c9aca48a473904576b406199ae2011db8ae804137e5b6f19d96540612ba15e328a585c4c2bfa0bcd06366e4063d2a0c154c0066406132a08650fd28783c3bde0ccd60806c4063d2a17951db885f14738e1ff2e080e38043d2981018f4a826550c0208650fd28783c3bde0ccd4700f880476e2ba0104f88a50411ca17b13df3831130c03b4016900879bb7403080105a48c6cc17e609730f45828add801f20185a49619c2f89d20184e69379cacede201840085fcc10161fb30b398322c3f960a737600d6724d41e0a80e600c2fb42ddab8010f076d00760021e0f25ff87a547ee21f954c0061006139a0a513a4f6e00610fe7f6f04df660063bb2353af400c26541ac215e10f078219560030bed2b79740063d2a1e5d044997bfc19060a83052b87edc2e0a5bff17eb85ecc3f660beb06668308ab7ff3a2b3eff5affea5fe08b8a5ffc2fac3fd61fb30b3985ecc8f9d7dff84008333418460beb0ff587ecc2ce617b30b45830acca5569ff8f4a987fc48e20b951e09587fe3d2a0d591ec89283abdff1fff2bbf8215c176e089f103898bfa8dff1e5d0bec82f642bba6def1ce4825aaa5ff52670f9c58bfe745646bea17fd793ca29d7cff84ca87ffc3f4a1eef3a7fdbb2cb6ee3b71227fd5c5cf1ff7f4b0f45825cc17e665a6b87fc5724132a1f19068c82ea2feff15c90bcd8c4dc3f360d29188755dfe132a169904e69b5faf6ff15c905f69f2b4816239691d40925b43f361ee90bcd92eb2daff3a2b3a3f535fee82e1fbebabfc797411260c4305dc857e41496164b0639859cc1ad6171b0f75857742f266e7f86b185bf29cff627f0ae45d9fe2b921dc70fe38266c18b60d3b04ed929fea49e0ba8b93fc300410c22950b13fc319c3cce096704cd8316c2cb65ebeba3fd13dc180215c92cdf906fc3e621eb104d8824dcc0fd507f85d985ddac0ff1e9527df829442fae0b05235f53efef77e67bebbdfc265410ca0ac8b3dfc7a542e0a6e9ebddfc7a541ac24dbf0b9887b6c3f36163b2edf85c14873d5dbf8664857842dad4dbf84ca824143e0a083717eb83334778159bf8b7382c5c3d2a1705235f546fe2c3a1e430bc6506fe3d2a17053b5f57afe2c8e0a47045d93a3aed7f7abf04db87c7c8d7f405f374f5eafe1392089338af831942cca09650b1b8263c103e169f05cf96b7c1ac276df0f7b87a54132a1e5d066691b7c10be635f350f9379ca4ae6e970fcd87d1c2d8e17a731959477c87be513f3c9f82d548a7e1fa505b796ddcfe966c5f04c58577416e616750b15828328a7f7a3f1ca75e4fe3cba65bb0aee82d0c2cea3b90a89fc300418a21e1d0b2e87f1cbcde0c5b0be08276c16820da106985e8fe132a1f55048f8324c49da0bcd341f904bce3be0b1f32b78daa4e87f095d054e82b8c2f5a17130afe9da22d07f0801060082654192609210bd082e843f420da133ae82a043c0a0b6f0bd9857943f6617530fe582ccc3c66166d1ce650f7e2b920c6704b38266c2cb61dc7045d829742cba1e1d05d485a74163e71df853a9607aa3bf1e5d0b578ad34d2be17d90aee9c6ecb0bd76df84c499baca63e4de6a36fc26541766085ead6fc2654199a62df0fea9197c780162df84ca93d7c3dee531f26f39537ce9bf0865042f5537e180209952b7987b543e0a2cb10b578ad343f220b41049087764d2be1ee11c3953d7e19266a1f31af9927c8cbe7b8f052e858742ea60a9d220f82c7ac6bf09950f2e87c146dae16af15a685784c656695f0bec857741086585eb4afc7ce461c63848b8afc265490be1fd505d99717c1ac20c5f3e2f9997c107e465eb32fc77fc84bd465f8ae48319c12ce312904cd8596c15b608bb2ec75097e2ffe3c00be2fc275c80bd5c5f85bb9ba7ad8bf56a70515858ac12e60b7305f98262c86cd585f86618dedc8e55485fbecf90e7cdf3e1e37202fc3334f1e2479f0f2e5be7e3cba539f059b83334f1e2479f97eb97a9c1ae6697105b982d0c5579539fad0f8275c913d439fb50f9a47afb3f6e9f04eb878dc166e489f350f9e47acb3f66eb28e45167e1b4e17a704cd87e6c3d3617c733759fa5ac33f1f39045c8b8842fb26deeb74fc7974863e34e5058d87c6c3f6616730fe5829cc16d60ccd050695a9cb561) (ReplayFast.packedGroup 6 0x1dd91d678322c3f660c4b054d8330c104665490afc8210c7792164d0aee82d8c2c65829184b587ecc19163b2eee48c7a54151e22d70fb4830543bb2b09104b5835ac2ed61fb30639825cc19161ef306658352c759e0c8506ac87714178a20b330246c2463d2a0c150eecb82463cba0cc304118210ca4ae15dd0fcd858ec2d9216f10f048cacc3c9e1fb30bba8322ceafe3aced388c7a5417d61feb0fd9859cc2f66096b0b458ea0c182a1dd91d678356412b228fac988c2654cf9e4bff7708833543daa15d50f8282214111e170f05e787a5502220d612db682b842ec217b30539835cc3f66167305b987e2c1396080b0f8d87dac76e2563d0fb4878542eaa1f65116b82a3b02237f4f3e8f8f60c76e2490f05277b846132a0bcf460885b543f4a0a8f37658edc50c220d612dbb913fb0c231e955af085c3c3ecaec112db685ecc14e60d730fd9859cc16e61f8b04e582e2c3e361f6b0baab60442c2a0ab910537b046fe9e510f2dbb9969b1823cbe157f08330c2c4661cb1d588293cda92170f6c089fd3cf25dd811adb682b842ec217b30439829cc1ae61fb30639859cc16e61f8b04e58292c10160b8b0f8d87dac76e2cfe0d7f0cd3fc111dcfe184e487a54198625bd04119872c75620b3136a4879442e1e563d0621877243c2a3771307372f861ac26e97292b87e6c3bf6c3e10447bc384149dc3e1b9fb9bb2c3c9e3b7105279da3cbc9e454ed6f0c2654162a4ba718c67d7869f020b30daf0db52414a216db1090835e34bc309c950f0858a4166e1fb70b3b87cdc2b9ab1e1056b85844c30e0b76d8f0c7a54134a1e950b829227b43c30c010f4a82575ba828561059a85cd43e6a08b5040f87b7c10821fdd0b1e990ac2cbe93610efb826943d2a09c30b82b1d846e720d61292b87e6c2f0e0d27058685c0c132a083b0bc385b1c154e17a705869f53c7562095f627082e942c2673f705af85eb418da169d064471386132a6ecb1db8bc3841b5e394f4870823bc3dcac1a105177c38685fe1dd906388a58b21c315c90f42829c51ec2099b069d82ea42da20d3110c8825644cae6f4ec7b0c301c2c8e1dc7269782974b01a2daf1b0871d86132a1f050442836bc145e52570fcd85e1c2e1a0d61217f8257c18e2792ec9b0c5724132a16110b868dce41b0e17870fc38575413361f9b062d834ec18ce17c71a30878ec14ba1ec90f34888530ac309956fd0822942baace610ae6b258352c3b6c11b2072586caeeb160c4b0c25ac2d16a160d8b0d75243f36179b0bc3b058342c36f4b0f2e705861802749f59a09ee3b7cc3d20106b7779863e7208b90fec820e49109ce618f4a826542c3e093f4330835543e7e086533e782fdb0cc31e9504cabe1842e0aca6105fb821943e7dca618f4a826543e7e1fa506779bb2c76e2846105d7830543bb2b8612db685ecc10e61fb306398322c13960ccb1d6785d5411ca098510ab9d5b308c30cf948507e1861ac2d060dc30c7cfc132a08650fd282fdc19de42ff0eec821c452c5d0618f4a826542e0a1f3f043287e9417ee74ff067777e863d2a3a2b0b82bc704132adca106b0af2842c3e093f675082ebc3e0a09950649827349bce5257337587e6c17ee0a87055385e9ca27e3ab11ca787d55c382099b0ee38597414ba161d061f90a7d9342d5a13e07ac704147dd5a18400830043cba81a10aee82df4ed1236110fc882d04124269cf054072686132a0cbd1f3b87b942c5e0b59132b8edc58343620f24876068612d60b6b0fd9859cc13e60c8b0405935db9d43b2a104e69379ca4ae66eb0fcd82fdc85fe09950661ae4842c5e08850528944fc7fc21ee50677829c4187db2a19a7282c6c3e361fb30b398322c14e6fca185b58ea0b794315cd3cee772863d2abf21065982acde942d0210b0f7d2861126ff210bc982c6c2e361f1b0fd9831cc2ce60c8b0525829cc16d6c0a133e7a42842b9a5c672bb388fcb2143099505d787c15a401c0a19d418330cb4edff21e810824fb7e4309950449b9f043daa1f050442b9c841726093f145492ffd8681e721de1082335f842bb21742082ebb76430801060087a541986e8410b179379ca4ae1f9b05ed858ed72420bf70f6485b24596216f10fc88314416820af1049087a143bb20c151d598cacc3f661f7306458778419823acedc90c7a541126b6c104118310c1086ce2117d291bfc2f261f39048a8322c2d161fb30b3985fcc749e15cb1db8884242ea9ce218f2e8224cb6da1761057085ecc10e60a7306b987ecc18e6167305b987e2c1396169b040587c6c3ed63b710bc985774ac7a66a905be8258ced11fc21f4208587b784309c90449a508414ca166504b28587c2d5e1fcf26dbb0d032843a0215810a2084198631a10b11ae08617d61feb0fd9859cc12d6168b1d4162086175e15cd3c3b6c0872042d0218ae6ba10320430baf12de82fdb4043098961a082ebc2c5e2fdd06618c684cfae4b2b05f587fac3f661673062585a2cb4ede7c1ae338587c127edbc12b7982fdb77835b2b323576f0697feadc10649827349bce52572b3b9ee3c6dde1f9b05d7858743e8e16c70bd39aebc179a17533a1f828fb5b830893064996db414e616730f8db4804175e31a104668dbbd08027b8f0661858bc2c3a08230ba98310c9fe1f1c1e76087cfb6383169d054e939fc2ea5e1c18600857241a760ba90b68834c43f220a5105a085e84ca5dcec18ae6995dc10bebac0db60c2fac3fd696c18fd9859cc2f66096b0b45beb06b6da3a82dd60eab042bfe67cf5da08343b558309950affaed041a1e4bff5160835bc3e0a5e66d160c7a543cba089306618208caf6e1dbf05578310c1086ff412db685d8415c217b30439829cc1ae61fb30639859cc16e61f8b04e58292c10161f1b0fb58edc42f2615dd2b1e824542fb21f510bfc7fd06829e792edfa0c257414ba086d0bd68771c178e08890f84857f43c1a099b05cd8c5a4117a08470f238d6c376836e876da0d379ca4ae1f9b05ed858ec2f0e5776f9a0d16dc1329b3418f0e87a343f223ab131ab85c338683))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc30b1182fadf4621feac4f8c26543e7e08654850826543cba08930fff82745a5e209cd3dbf822142c5e619f17d28322c2d161e8b0fd9859cc12e60cc304b582bac3fd60c6b0411823b5e4e20c430aee91bfc2f261775373f74bc6139a099551689edfc3daa82f18400830043d2a5257165887e6c83a21f9105ed858ec168216c90f64824842de20af1060a877643d0a32b30fd987dcc19161de1066082ce3e1e309957058aedc42bc2093f0b0f87cfc176690a112de82334198652570fcdab9c52ee215d50442ae4842c5d977186498dbbcc93e7b8f43b8c29742c3a2dd8ddb8c2655cae2a3710fea8f0042bfe93715318aa58366e31f3f05b6829fb26e30d6f04e68d97b46e3ed710f9f70dc63d2a0c150eec85d5415ca1f651ead7b5c62eda15ff042f8333583623b711b50a78c57cc1e57184ca82ecdf2e2486b0b0f7e5c7e8e2a9710666824fb32e32c530442b1cc352e30ccd44b8725c64ee21754c4b8f39c5214217d95b6087ce41916168b0fd9859cc2fe60d8b058d8572c76e29270d738df79c187dce71d338ba2c43e7290a1237f858bd43620994d338c797534e208b90f5ea42856d823948cd38c5a2c2ce61feb48508e525e4e309950421a86c42c5d92718f4a8224c3bb20c150baaab1c42f263a4f046189dc41045ac718f4a88c042dca2456fa38e6ec4127eb7b1243bb21c4ae960c8b0b4587ecc2ce6096b058d87fac7a4290a0e438c7a543cba08937458857743e72096b05b587ecc2ce609cb05f58202c3c4616231db8a428444921ef95aa86dec7b762162334b882fac3fd61fb30b39825ac2d167f4aedd8c5d0d21419bb18f2e85db51b624afd49d88edc4bf96d8b10bf964ec690ee3b710f2e85fcc101626570fd9859cc19160b6b0f9cbf2c42bb98db18f2e8224d83620c830b4182d7411ba28a9745882fac2fd61feb0fd9831cc2ce6084b44d8f46c458a6d2010537746c6132a69ff0b97a86c6110a8400e0d8dbeec11721f39040087a543cba08936658921dc9056fcb10aee825ac16d61fb30b39827cc13960bcb0fe582fac3e361e236158820343d420a8104e087d0c2c92179304e2ad543856308010ee0836d3f96308010f2e87af4177a08d91a119339b996308010f2e823f415fa0c3934b8932c4101a1dc10540612c62f666971114bb62c63f6608fd1c947a2c63cba0c8b0b4587ecc2ce6096b0ff58a2a42bb9e0b1b25582cfb41632861053e9432b016309951da9822147ee208af0ff5859cc2d1633a4c798c2655ae62a73105ff75cc6132aeb310affa9cc6176680d0e398da7fc2e5d87318400826543f4a526704f766cc6eeee1e94f598c26552c621e950b8285734132aa33174208575562c1a33184ca8797413860b77312b9379caf6e6093292b876fc155e1f9b04ad82f6c2c7617870fa385b1c1a4ec16105e687b542baa1f052bbb835bc1a1eb6c106b6829fc1986c831041185c0c1086cc312c166f8c61172c6310f9c678c6132a1f050442835bcef6e0aaefb18c5adc1ada0cb6eb18c7e6cf02d96318feaad7447801a63184669197b8c63080139ae87973f4631fb30b398312c12d6168b54186a8c63d2a3acf0f9c96db4109217b30439879cc3f660c7304b98272c19960d4b0baa903b5586309850642730c612d61f6b0fd982dcc19160d732db69327b48631fab063587ecc12e617b30625825ac3d16a831ad3ba858390630c0104ae8324c10fa1fbd063e829f42e1a08f505a087e44a7ce1e210b0e878746e2208f10f189432c698a169d5fa08297417c62228e3e8c265417aa70cafde8c5e6cef4ea2d0ede8c265532a21fd51e0082ecc18ce166704cd87e6c1b0e09270bcda0f4387a30a693e7060f4765029dd16420990ad99a19dd185e7a374491ced0010f9f6374790821f3f5ae8c57348cbdd5d18b669115b2ba3ded12a93b3d4410021e5d0ae8825441aa2489740e887ecc17d61623269882d0c193615dd05b993a9c1816bad0c0e8c20042f6617f35d6877b4610021e95055982d5469ca4639058d8326c3f660b7305798302c2ba2095106a8aeb479aa20a80ed68d525c13299ad18bd9829cc1ae652f10fd9859cc16e60beb0f8d87dacc0ada2d18ae487a6c6b6e2b4904cd827a4d3699cd18f4a834543e3a0ae8e668c300412ba09c3059a85cd43fba163d2ea78597b89a30b1b0f8d87ecc2ce60c8b0539ab543d1a31e95044987d9412b217551a2b8ed5ba1a31f1b0b3991cabc1a31e9506618785417f180d1b7f385b35bea1bf51b7f3b7d46c1266f1ccfa8e3d4475adef51bcd6820035ea316cd042773d46b2ae2da8c7a8c5ecc14e60d7334b887ecc2ce60b7305f59d3c30ea34a570b117ed462c4e17a7397976d463cba177d067e996b42c45cb518b8385f1c68c20a5d0ae48265419264f67174885ccc7e1dfd518bf98202c3f6616730645ab54616d6a160e6a8c272412520acd10a06d5463da61754eaa8c318c10c6562af2a8c300412ba0b350b9a85c342cbdb951b76596ddcf1fd995186008257413a2c84152f08350410b20c59052c8596413ae098f06678273c13021f810427857347456d650e728da5b46dde3969174c902c3aca31e950b82a4c4411ee16117ac89a5b4ba921f9b05ed877ed64a2088f79a0b89441329b25184ca833e544a2e251843282f3b44a31e951cb4902c4fb4216f1057887a1588a2905106b585dac18e6097306658352c190a0c151d94711462b920995064985c3cfa820c3526e88b9dc2e8a0b7905d48274c68523736c828f2e44151e08010f4a82654198a0c150eec8eacc65661fb30fb98322c17d63acf06ac82d643bc22fc10f908208ceafe1e4f704882f3cf492ab918af28f91b972308010f4a87e5469ca0b1b0b8d87c6c11362fa522b387ecc18e6167304b98322c14960a730bc5b3a43eb2308010f4a8265419aa1ed50aea87c14110a088f0b8782f3d4e22b6910fca8d3941636171b0f8d8226c5f4a1fb30639859cc12e60c8b0525829cc16d6178b0eecb3a46759e0d5934589459b6d23dc9104aca0a449656a6918f4a87974182a) (ReplayFast.packedGroup 6 0x165b0ee3822ec785195a985ac83564c6b9a5a986138589c3c4e099b0fcd8596c15b6173b052d88fdb935309950b4c8b33c91cdb1a9853885fc48be591a9bc0b87e6cc2eda1a9bbb38265383532ccf63949239c3f3617870b139bc74c4edaea9c798b6f439d5366eb3dbf63aa63d5e086f5b54d85dca4add6a98b66834fb2d530c0104ae82cd42e6a1f5f04efb57442cbddaa98ae4826541232171905d472aa6104a08cb066587ecc18e609cb0b8d8aa5b455365b52aca9532c8255fca98481b92a379534ff305d19a0b339531fab0fd982c6c69ca6a0cc654d4914dba1f4a98481aa2a36953774b0b64752a61206165eca54e7d452ba1e4a9852b8355ce54dc4a98400879742c6a1e350ff782b7cc9ce0a5ed454f21053e521dff7854c2f3c1a1e66eb0bcd87e6db701a0a9adbbb02a7bcc2462b064587ecc199a8750cf94c2f3d5e51ef29cd68bc4a35e533a2b0effb122416ee085f0666a3d45ce5334e517ebb13438e53173b0be38599ccfedbb2984ae8324c124608a3065182a8c16ae1e770f6782e7c3bbe1eff0bee828f56252173f6a9485ffc132a09c305d9892051a531f9b069385e9c809dd5298f4a82654120a1fd50aea87c14110a096f06578240d8712090f04d283334ef6df12997ebbafc3625315c904caa7124121efdc969148361c2f0e099b0fcd87d6c1a761edb0be3a58a559920ba90fea89edb2c530c010ae4826541a52aa2904309c9fc3c621fd506b4859735453099518b4878c42e621f050f68748a7ef92fc295b64b2324132a15d53de47f0a62b92099504e1adf25b05216e904f4829742f8e1fc70fcd8316c1a4e17a704ed82cc42baa0b130b81760a6180215c905d4834ec1676173b04cd82e6c3f360adb0ee387f6c2f360a5d0b2ebbf242cc29fc98430991dbdf930c01054482d041b5adc48fbe4ddf241329b7c9860085724191a088d0b30a2f2413361dc7052e827a41b5a0ba905448ba2416758bc98600857243d360d3b0b4382d041752c0c906108cf43fb9315c90f4a826552d9209050fea85754134af6c948e48200d44920da70bd387e9c13361f9b062d834ec3db617c70fc382ea414ba165d0646877a488ed91c98ae49ef241b4e17a704cd87e6c1a7617c705d4829742d3a0c7f22c3856fbed937bc95b64d5f242f4dd6c9f864829732d939cc90f4d8366c2f36099b05cd87e6c15b60d870ee387a1c158e173b059885cc418a215c905d4833443bd2086d0fce85bd43d1a170cce64c2654ef92a4c8d664c361c2f0e099b0fcd87b6c166217310fc89d5bb499324810fcd8256c3f7617870b638349c2f4ef7493cb3723264a72447b04ed7c32611ea0d9cd864c3004166217313ab783184ec6dc0c98ae482b6c13b6099b062d834ec3f8e0ba9052e85a750491f74984ca822942daaa24962a4b8d2576920c7f06b6856fb76930c010ae4821b418da08f50b4e82d0417520d3b04cd87e4475e1e349860085724132a0d293ed0856fc1ada17ff063f8244c3f4a0c6d047a8783416820b910f108f0242db1c5498f4a85c15329209db223da99233293099504e182cc42e621e9169c485c0c3f4a0bef37658edc42b7ede49060e9927c2cb9de4984e487a5414e28a490ef8827c4ceba09292db682394e75a17b2d324c572415b609db04cd8316c1a761fc705d4829742d3a474ec524c252413e61fb30bd9825acb6dab950d124c200c122617fec124c30042d0216f56e24c5ed42e199c498600826541386af890aea82f542f4a0da50432892043f36179b05ed820ec2c761787069385c0c191a088d482483324fb421621057864126180215c90b3082d041842173104ed8316c3f8e8e41052e6be26132a77c961c463e262b921e9b0bcd8266c3f360adb0b9d82cc587a21730fdc4c57241876163b04cd87e6c3db60b310b989c9fc2dd23168e9c4c3004191a088d061090d5b8713f5893de460e262b9221f73ed08276c17520c5b04f4890bb9b131e9b14d09955beb1315c90bd38219ce2621f9b0b2d85f1c127661d0fcc4c2655b5a2a2d104e887c14110a0ccd0f9b82a5c175e162f1d15b6f4513e234e541788be93fd13ea890b646fa2612ba1e9b052d91d241336165b06c38789cde3a0c8d044682ed42ffa08bce344c30ec3c76fa8984cd8316c184e1f8726677aa261802fc8905a087e45d9121ec9061d878ec13360c5b061387e1c7f61fc8986008572410c20a09253f7b2262b921f9104b88af4319131ed104cd87d6b69131e95047285ec42c926de7062271226100209c95884822c419620ab10b1487edc2cee16010f9b977cc199a9089d3848c2f5b612099531939be25be11bf0984e6a5dc3be131e5d05bba3c242bba53f32b7963c2616fa60253f399da248d9262c931e469c26c64eeb09056bb6c255a12cd08ed84c2654df12724af584c2db416ee16b7498496cac5bae840105eb64c26132afd090aea903b5a4021fd6fe84f342416fa09cd37b96742613e673310ef96b427b6a26788e684c7974112615dd7458825ac16d608b90fd9859cc3e160b4b05f587c6c3c4662ab046987b4c1886212f066c6c426139208937878bf02414ca1665054f8367c3f920c290b0f87bdd0812820945048274554121fb30bd9825ad741209730f4590fbcade5ba098f4a87ffc2e161dcb15d46a8263d2a1fff5104628263d2a1fff17eb827842f661fb35104c2c2c13962ba8c104dd37c1329fc09fc0482cfc3c1e840972048bf5c2f661fb305f582ffdd0023f711da979026132ace41405895bcb0813cff104ca7e026132a1e5d0449b17c5efe20c830b4182d7411ba28a90507ba2c417d617eb0ff587ecc18e616730bd98212c5fae89b167f8c2ecd8fa2400cfbf8e8fc4199ad7f1c7a88bf5d4be2ebf115c5af985b7e2d201057b76fc6132a08652b797afc63cba08935de096cacc2b6459ad9f8cbf749655d3f18ffb825b42fede3f1c2588797347e309950fea8f00418ce166704cd87e6c1876179b0666a3d445faea5f104e68a03cf2ee0af6d2f8ee0847ee1c5f184ca824fc17ee89f105d987cfb33e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8730539835cc3f660c730b3982dcc3f1609cb05f58292c3e361f6b611c830d46c9e6d490fd2a3aa4105e176f401caa58384731e9504ca822143e0a082f4754958f43c2a1f51706885d543f722932ea1cc2655ffb20c350f8985c4c1b3a099504ae87b8c117a0cbd063185dbc110a1f056f30820bcdf768ea93235aeea50073095953487ff66100209c90f4a826543f4a176f053896ddcdd96de61054585a2c3d160c730b39825cc2e9615cb6decc2fcc2c921df104f882a041252f3d98bac823942eaa0ac50fc278f6618024ccf064682234184e0a270bda8266c17360b410ee38271dad91f5d984ae87a6c1b360a5b04cd82e6c2cb60d870ee38271c3c4e0a5d378e9673c191a0bb5045e87dd41b39d1d984ae8200c6f7a0a0304b5835ac16d61f6b068f87ecc18e6167305b9827cc16960a4b0405835cc76e25b6d458c85c7da5b21e9b052d8266c2cb60d870f13a2b66191a088d05da9c8d3a5b30c01758c87a54132a0d870bc387e1c13361f9b062d8309c3db61fa7426c857546c9e0b31475487944182a1dd91494613663e2617130b51825751632171f0f71822f418c684690bb76c366132abd590b4cadd6541b315c90649afd443fda165d0ee385f1c13361f9b0f4da3d66184ef7598bc39333b6eb309950bbf8217c2bfe0bff26f39495cc4ae1f9b040185e1db7a28f311a7282c6c3e361fb30b398322c14e60b6b5f3487c15f5820d6edeacc26541166083505d985dfcc4ae080357547d566132a095d064987ffc11061e8304c18360c17060d5305a98595c10ee08cf0b4f85b7c13fe0bdd061e8214c14a608ff103885a65fcb31e95470c8583de632bf197f8c87afc134a53f70eff826556132b2590bcd87e6c490274170f8287efc2cde0d6d458cadb0590b267cf74cc6c96618021e9504cab56643f7e74170fcd87eec130e17870fa385b1c179a9d990f6a948dc110a1f050f97859bde0b20b41642cb3e643f2a34e50be18be9452665b6ce42cc272d2d8215caf82cc57242f6a1f9105c694f9c2c8e1e470f0e8266c1736c0c9069d82f1c56c21e30e7ccc30042d0208f50f6cace643b8e0bc704cd82e6c1a760abb75cc85a742e121facf5ccc5724ecfe0ba93eab82f444be1b3998f4a8597414ba1e1d0b4eb60a490c25acb060a90f9c2bdd9d99860085724c93e165d052e878742d3ad098eaccc35b5163267cf25db92ffdd33224810fcd8261c2f0ec698f4ccc2654112608850f8287cbc2cde6baf2db685d8415c217b30439829cc19861fb30639859cc10461f8b048587c6c1886563d0bc987d442be29cd0e34cc30042b921e9504ca8224cc93e39390b2e829743c3aae1905a08248561920adb04cd834ec3ef6756f05d487da417d20c350b0285d942cde175506619aebc122a08232db682b842f660a73129087ecc2ce61fb104798282c3e363a090bc96c266159a94a8e84cc2ea55c320d3b05a08266c15b6b0c8ff8cebc641329bf1984ca8200c3d7ecf19578cc2ecc3bfdcf19860087a546f7a09a505b5859cc10163b71458c87efce82e1f9b0bcd85e1dd6330c8d044685ed4b5cd8b1986b69cdb3e633099504528575417aa1ebf5c8c8200c18022481324f87e6c2cba179b04c385e1c3c3aae19044682d0411ea1fbf06b68def416d6f9199cd79cdb372330c010ae489204c93e1f9b0b2e829742f3609870bc3878755c320b41586482b6c13360d3b05d485a748b0e1fbed70cf03243f225a0cc70cc26241802099504e8877fc1766086524b39167d66d20cd50f6a822143e0a1ebf0f97859bd6032b419040187c4c191a088d364b98a5c16820c610b3085b242c761f9b0f6d85f1ca8ee1e30da0cc7a54a46e0aa557f48d39417860b1b0b8d87c6c5f4a1fb30639859cc19160a4b0539969db603315c906c385e1c3f0e099b0fcd8316c3d8e17c73a0b878ed69520a5cd7f4c30042b921e955fb4830ec1476163b04cd82e6c3f360afb0bfd85a1c3d8e16a70bdd857ec194e17c73a0b8597414ba0d9d0fdf83074163a0cc30fb4827a455a282490f4887a3416821ed90b86824843cc20c7548f48258c3e4a580d0b4287a14168a1dd9060a87d8c1b626def56748eb3c1a5a2ab2c8f4e07a43f660c8b53749867b03d308010f4a879742f6617f304b582bac1502374106ac82b945b9208432ad6857734dd31e5d044987dcc19160beb0ef08208c1ab20843062182ce42fb215dd06b582dac18e616730b9585a6c12561f1b179485e4c2df21632d674c33143d2a8ca90eec830542d46f0e91d599867c40e60c8b054587ecc18e61e4b0b5583214185a1f2d05e27c3a721d228fb17bd8778321d30801066082b0416721e2d1f5882a2b7ed30c010b6487b258ed2170d0b3082d043f820b8d0b238266c2fb616873b5671da6180217b505a08282410c2767f3eab8597417361e8d0b6d878c366d31e9b3284826542d921ec966c487f551f11fd6984ca87e74106a179cceb4c771c13361e9b2473735a6132a58f75f347d5a6132ad9690aea87c142d920dad0f04829743b8e8c893b3f765a6839615c904ca8eac4b41a1e8d0b2e8771c13360d3b05d48782481620cc90bd282bc37cd3465f1e00b05833cd309950b4c995db5cd30c930be38599d0ee23460db34c2004e0021e5ccb34c224c3f963d190615719a63d2a0c93065b82f342eda743f056b85d4dbb5266eb0fa9b0ea474569089065987e5414aa34e535e685c6c2d460c7305898332d40d1cc6984818587b18d38f5117eb7d1a61126c4d11a72a8ea328d31fff6de8a72a411d9c469848182cfb08d309c90f4a829c476e2164904f8877c41252488504728591360d30c010ae487ac43d9216d6d034c258c2f89c0698f4fa2ea300d36bff04007fea6b6eede61064582a2c3f660c73046585d2c2c36bca9043885e2415021fd90ee271ea789a25c6b7dd4cd394df75bba984b587dac3f660b730645835ccb8d58ba98f2e82b74127e0a0f6de885db42d7da3a9bde585e4b8753099504ae8218c2bcaa0b0eed4c2c252a019da9b612824fbdb5315c906338259c1336) (ReplayFast.packedGroup 6 0x83459b508edc5428af904eea2f151415eeed4584ca8324ca27eeda91d588e53c2ea61f550b0e977d5c381c5458f4a8c685b28a1e5550a2765163d2a0aa552f87a5165046d3f0d4a2c295ddc8a09036de8a76a4139a2ccf67547851789a234e4d0a2cd39416361f1b0fd9859cc1916fca0cf22c2dadf581ee458481b01a35c8b09036de873916122e098f040f9719c2c3e091f752285db4ea4a1ef704e68b33d98d2cea8cd22ffea41001ea45e634b6f43548b095d209587b8c18ce08bd04cd835f43b8e0b0d6122c26b414b9824584e58572c3f6616730bd9a2583d88bf04505e787a543fbe1dcf046b820fc2bfe0bff0b82aa1143e7e26715454b6f45308b176d0edf7a1162d9a9e68d422c573491ce2bf165a87c116179e1dcf7bc2820fc3fbe1e95046b857fc17fe1f3f0b82bd2a44ce2dbd15f84acdc31f0bc4896de87de163dea97850ae6ac5832f0b0c0104ae82cd42e6a642b1b9c7ee1610020c81674287e3b370b5bad24b67ae16149eb58551c28273472d27da10ae4902c45eb25048d1c2c26542b9a5d493d24902c472d21f9b058487824fb420bdb55c882bc36b0b09950f27b0614109e15cd34b6975246ddef58920588e5a43f367da105ed820ec15e22e990f44822545471e1858b2f990ad26c1c1858481825b532a1fe85e244a65437d0b09f33f83a74233d0b1e5d0b97822bc2bb9ce858400826543cba1fff0f4c83664173217990fcc8579c17ce1ed70aeb87a3c171e094f05a787d3c119e16cf0f67878043eba1dcf05d98240c40e25dd30f4ab3215290a0aa53cf773216132a08a504329a19c2bc21f76ca42c3335fe0a4467064582a2c13161fb3063982dcc2fe617cb0b15b7c142bc23b71404285834685e0db50fd88ad3b010b176d06277fc163d2a09a56f82c7ddc17daea80f782c5a65b7a1af058ba482d2418e233b2fb82c34dc1b1e0a1f062f85b342bda83b8e382c224c2f660a730fd9859cc17d6451ef582f2aa43d29ab0584ca87ffd90821e6d7e828229410ca1fa5060787bbd060b15e150547f41674560ccd6a82774163d2a08930baa824542f260c4304118e39c5f81d5058fffab814181e176d055f714166d423b717c82c7a541126b821642c8788c2c462f810ba1b841460821ed374588dd23c20b08930bc9b4344f9e98105a415bd1a48c56de6105a18c105d161ae0584ca83265000ae6052df38599cc40e65b4f302c7ffd7ff2ef290597a3d442b920c930fff8bf5d280a66eb32da9f2b54be20c6f7a3487d4c2ea60ae366028266c1a76659f05d491b24133a6c4ae602c341c114e0da74c026d01615b63d8132cf650163d36179b04cd87e6c1a0e08a706d38599d300b0995064987ffd4be20c6f7a3487d4c2ea60c950571830d43dca580cc002c7ffcaeca0bbedffcc26543ffe0885779482cbb5ff31fff63fc85bfb1ff33b8d378e7dfe613e60bf30fd9825cc2f66096b2b8771fe63d2a09957afc96f9d67f2cbf90eea85c150bf1cbf98f4a85c157f729178d9fcc7a543ffe08a55f449e05d8d121f9b0b9da77e4134a0c0ecefcc7a543ffedaa92cf3832943dddf5f986338599c13361f9b06c385e6c2c4e4ccec2fcc7a543ffee1f9045287a94134abe893c0b87bbc181ec6890fcd85cecb3cde1f984ca87ffd22f215d5043287e94181e1eef75bc9bb2c76e281396b7c7dbe62ce60a732db675be6100209c90f4aaf3e4b6eede61507c85a2c3d1617f10b39825cc2b960bf30b24acbe610e217b10540824a43fb20a15176b836142ea9bcf98f4a87ffcb6da17b30fd98272d09f21755060a831bc415ea5a90fcd85e6deeb184f984e487a543ffe1f65047282cbc12526d490fb482b6c3db6313704cd87e6d1eb1a0f9840087a543ffe5b776f309f3fc1516168b0f45831cc2ce609730ba58572c17e60c6b0fb6829c42c921df104f882a05e7b23b40f5bcc7a546f7a0a0304b5835ac16d61f6b0fd9831cc2ce60b7304f98322c13960ccb040587c6c1ae63b711a7296db5b2f216490ef8827c4910a3b4142bcc34e411ca09c50baa765e6100209c9043885ec4150209290fec8855c170a0d38c8bcc7ffd7d127817634487e6c3db6173b06238251d30f2f27904018def42e260d6b0fb58258c18e60b730665835cd14f2b879063787ffd366261170bf882efb14f31fff693c7c9e63ffe9279693cffa24181d92798f4a87ffd0272b8790637b21656d82a8792db6821cc14e60c730b398330c1496080b05c58208c76e21dd9060ab25c42bf1b879b6a782653b0f30d6d35d7661e61b4efa890fd36a1e63ffe6ecb1db8a41e46c9e6d49403c641e6132a1fff0f828221500f30c6f529c82cbb7f730995041a87754f02e1f9b0b9d9c3fb1f73099545dcb1ee5b7720bb3506c877552351c7b9868b878dc183e207141dc76ee63d2a170505bb87f7c11ae83b8c5dcc7a3c129e1dcf69dcc26541766a0d95b5487755ac6183b9ea5cb46e47456bd5904cab96e42baa1dd5506c85dfd62c1b5b9a6f387e6c2f0ebe68f2dcc26551372177f0687adaa415321f9b516882f6c2c76178766b4626e6bf2e78170fcdadaa3a37315c904ca8324c1b5208a906298594c13ee0a99062f82ecc10cabe893c0bb1a243f3616c90f6d8571c2f8e165d052ea2ae5c7b21f87062d87e9c2e260bad06ce62ae6de3a0d0306138289c13360b9b06c38229c1b4e1ea70600ad2e5e972580d1ae182d05e1929fc8fa5cc2eb41025b4b9858483673a97315c904ca8324c5b9ab0d906d4831941aca0b650f4f85e7c11521653585c82ecc18bdb0b986008317cbba6d1d97aecb14e4de3a0c2705138589c13360b9b0fcd82b6c1a0e0d87046d94fdc1a3e8139569c96db42ec20ae10bd9821cc14e60d730fd9831cc2ce60b730fc58272c17d60a4b0f8d87dad8472364f05989b1dc3da20c610b866b4e6132affd9061a826543e0a08854754820bd4a73c85961b8714e61a3ee3d906c385e1c3f0e099b0fcd8316c3d8e0c270f6d85c1c2f8e1fa7052e94fddbc7281399a7282c6ced961f1aef1cc2655a8725b6d0bb082b842f66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167d270d74a56172e0d6d6c629f03d7929c29586498574c13a6178cde4ac7a54132af0950ff48edc41432fda50bf98eef4142e1f050fd98def41a620c8b056d87b6d7c62099b0fcd8785c184e0c677df27c256e6da37bd39fb74256132afb510fcd87b6d6e2a0b9706b6b63142d320d310f828285dc22ad87939b68def36e2b09950b4cab9a32e2b0995064987ffd162a0bb304d985acc193e17530b33aac563f36179b247362c57dc2a8115608aaf854183e16cd0f4a8265412ba48e70b4c87a6c14b6474904cd8596c12c60d0706c38771c1b4e1e2729d382974de3a1f050f8987abc182a1dd910398ddbc2e3e1ee304d6822f41afa0b0cf08ac7a5416aafda4e08ac7a3d7c298115df0a8584413edbe158ae6826542d3279dcf70ac7ffc169e0c9f046f87ffd2c2a801506076585691ce1fff0f4d85e6c14b6e21523a48266c3f36165b0401bade41b4e16670f1387bbd7b8a1f12f10ac7ffc3d36179b052d8266c3f36165b06d38599c3c4e5be7378e904ac177e0abf06b69cfdbc82b09c90f4a826543ffe1fa50f77b1345048a6ecb6f308edc43d16a0f904b985fc417e6164967f285ec497e180158f66bbf93ffcb5be73c0b6ff963ffe1e3f55829a2d3dfcb1ef50b08abfe39fcb0995044987ffc3f4a1eef6f30a83e4460217930bb198f2bf7cb09950fd2bed457b8a4d48f5f2c7f0c69ca0b1b0f8d87ecc2ce60c8b0539a7913c7cb09950432a86a387cb1e5d0449bb115f3ca16dd0f6e8348c164617230f918355c2cee5c67059f8273588d2b7453f75bf603f3cb08010f2ea339529ca0a350b1a878d4126a1f170bc787fbc15be090150f2c7a542e0a09d12e338297c12061e9504e69379d6e8a15f704d285785cdcaace504d779b963d2a09956900944fc729e3ab106669939c2eca1f55040682acdc3821fcb06158266c3f6616730ee3833cc165615cb0ff582974163a46ead672c333419867424c672c7a642d1e0b8f2e33bee1329cb20717272c300412bace45713282cd42e6a08b5044b82cdc3dbe1fdd0b1ea0d94119acb510fcd85e1c2d8e17a706668597dcaa20b0d06b08200db7a2f7650b08877dbeecb1e9504498324c134a7d4f04af835b416be71a776d485d4cdd968245626887d4c76e234e50bc9b36942c2a0daf0baa85d94729d83658f4a826541926aa656de8b4594139acb511b1287e6d2d5216c706b082694fa9ee3f141a28257c1b5e0d6d1ca782d7ce34eeda90ba982f958f520a2ee8b2c77dd82ca165f0b08a5aa382cb1ef50ae482735b7027d4f0fcd8eac42c768f512970857241ac22f5905d487a54154ac4d11a72a67c5de520daf10c885b441a61aa658401a499596a21f9b0bc382c35a95192658481990abc4cb0c0104aebd89410b20c59052c859643bce09d70667826043f02083d0f1e8273508c9946584e1a9193c8cb090357a869196124e0da721746119796a21f9b0bcd82f6c1076163b0b7d877ec134e17a7769282625ff4a084f0481b6f442eda0a4effd2c7a54134ad7a51a7287c6c2ce60a7305b596db46f7ac4d0ebd2e6c957d4a6e976f52b3694111e6ecb6268a091476e2f7f904cabe295654a394f405285c4c3eaa36ef0486820142da24e7efed2c7a5418aa3b71050c948ac6f7a3d82e6d2c7a543bb2207362d28315476e20a1959e29bb2b8b4bc9a50f9cb1345048ab6c1064587ecc1b169270e4d2c200c6f7a171304b585dac12c61fb304b98322c13960d4b62926fa97854adea584018def42e26096b06b582dac2ed609630fd9831cc2ce6097304f98322c13960ccb040587c6c1a963b71374baca958a4a088ed952cb3bd5bc208137c52bb6a50149c2a58ae482655798a088f5f429ba5cdd96c4d141228edc5f14a394f405287d5412ce08050b2d85b44f695f8a584e487a542f521e1d0628824a42cba09f1050a82f1c2c92175505cd836c42eca2f0ec052c57243d2a099504498324c729e17650faa85d54100a0c050b0a85b442f260ba90fa9834ec2ea6099b059996a5b364b0d612db685ecc1ae6696d1b7787ecc16e60beb0fb58def51ea2d81130e58223c75626d491d3f7b4962b9208f74492858442d921ec93ed0a8e1415e2ce517492714963d2a1dd9060a82f141a72ac310baa7a4963d122e770b74bd783124b084f04818bd64199a3a2b5f12835845fae31a175c28223b7c4be3f170a2bafc42e1ea5f1044782944c7edf625f462a7714119acb510fcd85e6c2c760a870fa385b1c2c4e17a74112a8895c44a0bf7337585b243d927da14dc2788961312fc24d112d4bcdf84a6e66c112d719c152dfc25ae3387a543e6e093f04d2be0941ac25b6d0539835cc2ce60b730f8d87dac69ca37bd47c27e097104af0251db8a60961016167305b58def4dd9588258fe1b8513e04b90251b77a87151f099025c7e28def5658a096b05b587ecc2ce609f30405944fddb52fdc5061f63f17b7a2513f5738bb6a5048a0c9305e690a7ce87eed450ba982ebc2c3ac3710b2e979bc14a2162ef9e2e2c646f79b3c5a9158def3a78b1f9b0b13b8f162f4efb51552293523078bf0f16de87f716fbce7576dee2c2575aaa20c92cee2d719c152e1f37049fa9714139acb510fcd85e6ccdd6bf44d2e2c7a5417ee09a56e6283585038a16670fcd85e6c139a513f76d4830fc147e7de71311b6f43438b16270bd3acb13038b09950649b6e04139a4de7304987e6c2f4eb2c56de8b8fc5068a0baf289f8eac4729e1f5570e08266c3b8e165d052e85874187e1753054e9f79b658b08031bde904ad098a0a3f2f278eef43f620c3ede62f8fc58a09dcc5c850b6e04139a649f232fa1004f71e1f9b052e858bc2f4e289904019dedb098b16270bd3904ad5ce1d8c58f4a87954c81de8c58f7a83335528afca94062832dd418a0ad70bb6ab913418b090304e6add13018b8f450481a31a37e8ba2d120588e5a5f712838923208c5431e8b97450481baa036e8bcb5131039edfb2e8bae4574a28240c139a2ccf65a887e6c3e8e16c70bd382f34e87e97710f4ab75142eda09a571f8bb5142f5e) (ReplayFast.packedGroup 6 0x1e9504ca82ecd29ca1fa50677a6095048ade612dbb8edc4191691f50fd985ec42f1208710465824a415020a150fec85d541b0a1dc4f9fac2654110a1f050b1782ebdc22a9ad4e1fae0f14132a26711bde82ecc1ad60b6b0fb5831cc2ce60b7305258332c10160d731db896db52142db812a3d87e6c2f4ec9a504ca8575416621e513f8e6c7d73cd2d3b941ba647d6100209c90f4aa0915bcc25b77054587a2c18e609730ba5b6f639deb5dd3617a82fdc9bce52570fcd858ec2f4e1e9504caa0dd417660865337585b242de290a1417a8200c6f7a0aa50b89835ac12c69a54e17afa115077182f59d15bfa13f9eb0c0104ca825743ffe0b350b9a87cd4116a0a1f0faf8337c2cbee8f50efb82a642d9a099570c2858443faa3738f47ac2654c85616990ae482654192696a96dc087e6c2f0e16c7069382c3599a2080305d9a6544fa9e095f06b682d7ddb5271a70ba9858742cba1dc705e38266c17360d3b0f2382ea41b1a169d061885eb42c26d854e9bac572419261fed040ebf5a386eb39af05b560dd62ffe083f0effa65d3baebf3c54ebac5ffc107e1dff0f9f8bdbd12e9f5758bff820fc3bfe1f3f053f82bb5d2e9c5759a72b6315edf21f1adcbac7cfc4ce2d000ccbad774dd2eb1e95773a85c1512ebda750ae68e8adc2ea9e755754785d62c22c9a90687829fc3b7e0d6d6de8a79d61006fa74f73ac7cfc40e2da754b3a899c5b7a298457854659d63d2a26716de8b1224134aa8a8fd3ac57353cd26256ed3ac7a54132a08b30fca829543caa34e5058d85c6c3e361fb30639859cc19160b4b0fd58332c14e60b6b7eda877fc2ffe083f47da85a646f7adbd1423ab88d43e7d84758f7a85735bf6aa8750b089fd2c1a1da8759d4087e6c2f36a1610400879743ffe5b6d0687823b419da68f7785a85fbbbf6b09950f6a85755376a0d61305b63ed6132a08cd0fe185a65b7a2cbb54ddaaeed53cd20ccd0f9f6eed6199ae3b50f9f66ed6132a1f051d41835bb976b099506b082fd43e7ea3b50aeab8ed76b725d48d1dafc114b6dadb4106877f6d612ba0c936b5a824f41a7a1e8304c18360c17060bdd061e8214c14a637bd54da8233542c20d6117eb9774dfcb20d3ed4dac2655c46a0d3f0b4c857355d6a0d6124738ea0c11721f390bcd859bd196a1f9b0f829ce9b5d6b7f4b04ca8583c10ca68373b0875ad6132a095d4e5a85cf42d32dab504878def4fe95dab584ca82194f7920da704338266c2cb61e9b069d824eccdd6bb292cf38573417de173f1bde93133396b37bd3fa5ad2d3596b099515c5bf753196b08014ad487973696be2350400826543cba1fff584c9774db7a208ed0676a02d410ca1fa50b7bb1345e16b6a67059c833043eb20a810aee87d8ddea180b584cabe7943daa1f05579a82735ae69af35860082574166a173570c2877dbae6bbb357d9a82ebc17ee3a8306b0be623f66bbf9569dc6ecd7366abf95305b66cd6175e0bf71d418358545a282f0f99ac300412ba1fff06a08216418b20a590b2c85f9c3bae0d8f06a785d3c159e15cf04c087e04107a1e3d749a879b5726a0bcf0af695dfc109db935848182f3c2bda084ef49ac27243d2a0995491a8def414060bcf04b5835ac16d61f6b0fd9831cc2ce60b7304f98322c16960ccb0405835cdc8cad3d50452821943f4a08f7054796db476e2d9790b24827c43be209292442823941a7216c50fc2648d6139aa234f11acbf5d42c1a23584cab4f54114a15d50eea82f5411aa16d505e7b6f4410ca1fa5047b82a3d304a3b71409caef54111ed83541828213bb06b547b374b8301412860c937fea83584b6da36ef36a48d37c2e1e17530419b1c13ffabde616268a091419160a8b0b4587ecc18e6167306c58212c3fd60ab90411ba3442f06403b0b876ef563d2a0c150eecb21644602aa310baa8322c3eca2b2ee9eac2654c0520bcf04caaf754120afdd58b4cbe7937babf9d504278240c745609950b4ca1194110a1f050b878223c199a31a117ee8bf5ccfadf9d584ca87bd56d521f9b05ed820ec2c761dfb04038261c2f0e17a70b4c8265508ca0cd50f6abd3541ac23a2b04ca883ad99aa1611047bb845535aa37bd06b582dac18e61673066587c6c69cac9a4cd6ad867c5f4ac8595b608322c151634e5066187ecc18e6082306c5825ac109608430621b74148dfe27711d2773356132a08850b877d356132a20eb04ca833e41986fd55044285c3c7456ab55047b85b243d9216f14baaa05542b921fff04e18200c1826dbd10692a90c411da092d0f44834a413d20af1052e8218c3b8e099b0b9392f232eab0b130f8985d1412c608030547a9c4412b282915d2aa9a4356abebe50f4a830543bb2cda54c1296db415c23b710bd99ad2c6bfdfd5584ca822142e1e3a2b48aa823dcef6e25bd04018def5c22a171304b5835ac16d6176b04b187ecc18e6167304b98322c13960ccb0f8d8352c69cac524c8aac26242d9216f16f2aa0556191a088d7ab485bd3bcab1e950f2e8200c5fbaa7114a348308d67e208430fca8295416aa1dd90aee87d8dd609ba559a7285c6d34ab0c730665a6cc354ab1e0305018def412d60b6b0fd9859cc13e60b4b04e5857ac17d61f1b42348268c93ce1792d62add494599ec729337587e6c3c62163b5a0279156180215c90f58826c4ef7e16d6dc2ac5db53489d85596a0be79330ab0c010ae4834343e260da704338266c2cb61e9b049d92d4c3d6209b13bdf7fe5694961e9adfcac3585bf2b0c010ae4826543ffe97150448832442d221ea905f38325c18ae0bb30b66b6e55772b161104f376e563d2a099504498324dfd2a0803378e8309c2c4e099b0fcd82b6c3b8e0da70b3385a641a620885052e859743e0a0817058e8285c5f4ae115642c9867d6d8234e5064582a2c3f660c7304b582a6c1096dd0506ca85b942f2608330461858cc2ea6096331747fa5619260997684ab4a550d2a0c270b138266c3f36164706d38599c2e260ae3614a85d4b0d2bda9526a487e6d6e29da9584ae978ac3dc60c67045e8266c1afa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1f062fba4b42bda1e1ed4b6c7ffc1b6e1f5f0b3f825fc16fe177f69d6b21054659c16d84ca825743ffec8417836be9b4127a0d3d053b823fc1a7e1dff0fdf857342bda0bb37aacaac54e82dfa6d8fffb89b415fe17b7066f878fc2dfe0bbf04f6bc4b41ac27cff6fca789b618028c6d04a0822dc2eee15ed789683584dd963b713ca7abc1318db099504aebd5d41766b86d0b9e85cfc2b9a15ed27a7bc4b370dbdbd10af6b4eb330db15ed4436bc4b350db1f6b1cc0a068310db0d6139fb7c1b6dd963b7125dba41b6e3ba5b6d057085d842f6608730f3987ecc18e6097304f9823ac19960bab275e6deb616361f1b064d87ecc2ce60b7304f98322c14e60c0b26bb66eb62fe6080b0fd9859cc13e60a732db6917cba75b1e952bbf8597c1a7e163f042782a5c2e0addadf78682735db5b1e6d7ad682a7caefe161efad6c81c4132ac8410f9b824fc152ec9ad0b4ca66b4147e16ed5cba666b63d2a092d04d29cabb935b260d5cba626b6180215c90fff829042c820911044883244152216910f5485b9c162e0c570f2b85d5c3eaec6ad0f36b9ab43dea577ef356c5a5d4d5b15ed066b71ab63d2a17054a5682334199a080104e487a54132a169777e68358419aeb4ad5fca821943f4a09e70f0ba091589a298252dbb8d395995b3b7148fa9e69d65f1b4ad8f4a82695772994adc85685a5de25a0d61066b87a54132a161104f382695bf2ae3f10fd28785d89a2fba94034642b6132a0cd705d985a6518d28f516420827347456e72904ca8324dd7e208170442834c415b616db04ed8266c17360c5b0fbd8319c3c8e1fc728df829742ea61733059982a754be21605369268cb62bdac08ce196e47d414e215befe96c57242bdaf52d04d48255c3eaef12d2eb3afe53ea5be92d6c96b69d3aa5b1ef50bf6b94b77f2af12cd296c7ffc11fe0aff0b3fb78b43c7dd92d84bf82dfd8119e92d8fff8327c133e1f9f40267c4b619261fff6f168254c3eae0d77057f826542b9a16995d94778b63ffe1ecd7b1682c5c126e8fb9044f7d8b6132a1e5d044987ffddf9a16dd0f6e8348c164617230f918355c2eae167704bb85e7c19fe169904ca82ffc17661e9504cab8f943c1e09a560d4821fcf2da09bf6de88200d105a15d50fd28ea043bde1f9b0bf8829c42f0eb10104468252418ea09f31dc085ab3105b2b573c0b82234191a1f9b063a832d42f8e3461052e83074163ab8410fe67bf363ffeb7cd0f2b831dd1f721f7edbe6c7a543ffeff4d0459832cc15661f95052a879541aaa0b551a7282c6c2e361f1b0fd9831cc2ce609f3064582d2c3f560a1b0665829cc16d6f5cd068b85c5c1a6e804d064f7d736100209950f2eb4335599af2cd78e682e643f320be70ee7b8f943eee169960d498fbc2c9df1cdaee9ae3346f7abacd40e68335c16ee8374c0e6c2004139209956d66822c419620ab10b73b0f95b5a21fa5056b830dcd79a16490ee293fccd6060ba2dd66c24451f71dacd860085725ad6a08912eb3ac2342e61f2cd84ca87cc415ce15d70b9b85ddc2d3209951bdebb33410ca7f4b0b6b7b336fe96b88cd666c26542faa15d57866b63343e620ae70b9bae2346f7afac10f82820db719b0c9747dc76336180215c947dc822441922868cc466fd8c415adf0cd85f38575d1f71d0cd8fff8215c18ae0bb70bdb82d3ded19ff4dd7c6881c4180215c904ca87ffd7c9a0c4104888224419221ea90b7382f9c192e0c570f4082e0416521f2940a6822943baa0bd556a68279c19ae1fa50f0ba609476e20931056d8266c184e6f1d5e26b85335a9b0995064985e941b4a0931056d85b6c3db609db04cd82e6c3f360c5b0bed8319c3bb6163b0fe38597414ba0af10b0e8b6dc1991e14d84cb82e5c14e2c24cc0a6c24c5611a0cd6df26c7ffdbf1a8e4d05db85edc169e8e8cc726c5724132a8fb90f9882aa42bae17376626822943baa0bd5055b85ddcdb2e1fa5051ba609414e23b71612687add5cd28ff95e26709361ada17f179e2a2923789b095d573487e6c2f0e1627456c73136132ae44d4a2685b5c1532b88cca26c26254899e44da83f82653489b1e9504d285ddcf02eb08d0fcd826542d32173115ab8d184156eae690f4687adc191a0d6d04019a78b009b1e370f478307d8119df8d8fff82b9d1f720856d7c6c26543ffe09050bea87f542baabb8d048882b9c1a2e085740688235b771b0c010ae487ffd431a1f31065482aa42bae17370bdb85e042e521e955c4685ddc134a781758468ad5c3f360cdb0ae385f1c68c20a5d04ca87c14110a08370beb82add5cd21ed106ce87adc19861e310419835b43d1a0c8d04019aebd8e0a5b6cd0c6c7ffd751aee8d05f387a3c169e80d10ee77ba363ffeb68d062ba3a36193ef68d846fabfe36d1b0c010ae4a3ee411220c910f54a1a3619aeb08d0f186ea36100209c90f4a87ffc3e020881045885ac42dce1e3705db82ddcc96658173c0b8ad5c15ae16b70fcd8269468c2aea9060e832dc100637bd06b68323412d60cb50fd982aac1059b88d8ae487ffc155217b758348b35c2eed888d8fff85734113db08d856d87b6c13361f9b0633bff93811bef0d0b1fb7c342d9a83b8ef86c5b353ad2d374f786f58343c3e8d0d0466a0ee41ac21e95062f82a9413921e9504caa20957f2a08650fd2827dc2ede98251db8b34346f7a0a0304b5835ac3ed61fb3063982dcc13e60c8b04e58332c1ae6b80ce686fff641a3d8d0d8f4aa24343caa34e5062f82c6c3e361fb30b398322c14e60b6b1bdeb24357f2af704e486dd59c1329890d8f4a8317dec1a09a50ae6826541126d4b906b0afe541a3e1fa50bb7a609414e23b71552aa47d3ec1b09f70b08bdc13ac1bda7504e687a559deab1f504d2827243d2a09950b4cb0fd41ac2900d13388def414060bb304b5835ac16d61f6b0fd9831cc2ce60b7304f98322c13960ccb0405835cc76e2db810fcd85e9d101a94e50fd2833bd701bd9796c06c592413e21df10494922150af1880d84ca857543e0ac9a505d764037b7a2f3f541ba820041392) (ReplayFast.packedGroup 6 0x167f0f1f85bfcfe96ceecc79ec26542d324467499e8345c112e17970b2b82d5c11ae2e49054bae475323a15ed0f738365de25a1e9706b6b4073267b095d5e9e834f410ee0d3f7e96877fb7a7be53d6a9e879b539daa96d0af68bdbc18bec5755176754f7ea5a17df6e76794f63c6e0b3704db879dc16ee1f370af685735723a991d4466a9783127ba13d0f98826dc10ee1e950552b7d73427b0c010ae4826543ffeffdd04a082aa42d520ae70aeb85edc14ee0d770b4cb48f43dea577f0bbb879b41766b23d722a858ec3f3609cd573487adc12da0ab6d91ec5db4156dd23d8400827243d2a0995045b85735723a16d70bbbb04742bda0d61521e822943f4a0a372dbbbf545048accacd21ec7a54132a09a54d0e85ddc17662b57481e9bc74156ea03d06b687e6dc78a1eb6c81ec589c3f36a03d855bab9a41ada1eb6ffeec324c3ffecfdd06a9823fc139ab1dce7eec5724132a0c930fffbc7743fda081d0bcb8253c3ebe167f05bf85a6513ba1ef52bbf85dfc3cda0bb3042e8771c2f8e1fc704cd87e6c18b61e9b0b1d8276d5bba09cd4aee6b776132a08a5043287e94101e83050b7765776132ac9dd040783334cdd616c90f648e8ac43eeef290442834bb93bb176d065f6277715da163ef8eef077563bb3a2b5b6e74777c3ba1f9f588e787763d2a09a5670e707763ffe08cd7254abb74139a0aff064fa14735dbb1fff05a7b3a142b9a1f8edb6ef1b75b5ba1ed70f478233d86b9c6dd8400834041a2e165761ae76b7795ba0b37050f8277d86b9caddf78eacb7410eeaf1cd96ec265412ba0c930fffb7d75343a093d05a9823fc3bfe169905d9a237549bac4dd0b0799bac2f361f9b3a0baa37349bb84dd626ec5db43d7d84dd84ca8583c10ca76110442a4d743e5da8dd8f5f825b43f7d88dd869fa43742c1e16117aac64377eab248e70bcd87e6ce82e1ebf06b687efbbebbfd1d578ea3d743d321de7508e63d76132a1fff61ae8345c3d1e0c1f050f8327c3f3e0c5f4d0e85a653e3a0bb30f36b8d7410ca571f0442820bd26bb0ccd779478d7613ee176d068f70d763ffea55d057f8215c169e08df066faff942dfe9a1d0f7ab3bb43cdaf12d06b0ab8734abb09950b4cb7974146a089705c785f7c107e9a1d4f8e82ecc3cda0ccd7794828bc110ae4e5043287e943bee8305047777976132a095d0649b917411460ca305ab87b3c3bbe17dd051e85ffd343a0bb30f36aeca41ac2c25d0b9fac97410ca66eb1580a519364bb090f05b6831fc13868d293a0b70976132a1ef55c8e9239c121e1e9b04cd8369cd2621fa505f796dddfaa23b716196791761002b05d058085c05c9529a1d2e7787bd5323ab91d06cb87b9c1ada1e96d82ec2004132a1e5d494e858d43c6a0935069a8277412021fdf05d9b5e743cda0bed0af6927bc2bedd79d84caa0e7414bef12d7296a6475723a48e706b087e941abe15f70f2f8ad243ede0d6d058e85fc414e20cad3497917cb073b1ef5066682655933a17f50fe5828ac99621fb304b985fcc17e6b99d7cf2821942bee15e11db899d9b733b099504428914c185e08c34b3472676132ab69d0afb8578499ce3657625485e0c2c564cb1062182dcc19860c2f04c58914d596a08b90b6a9f5eb6d3b09950432a87943daa24531fb88330c17d64cb10fd98203416560d6104a6acda4163a48251320968db253b0995544ebee15a75aedad4f8ea0dd417660ccd26f3bd274131266eb6bf87d2776212099506b0b62743f4ae3f17c4eb02a42dedf89d8bb6a041415ddd89df5f8b8fc54be2acb4d44ec20043cba1ef54f8e83664173217990fcc8773cf3de15ed488ea39341ac26866cf8ef73b5de3b1e6d4d0e6bc76100209c904ca87ffc3e02088105148275c3c6e0b3705db879dc16ee9a1d0b4c82ecc3cda4de7304994d3c3e6efe85518e85db4196da31d856b99bac599e6024fe8ec7ffc119ae4a9568e82734176dad1dc68e87a6542398d1d8fffb5474139a0c9eea8ec27343ffe0aff05a78237d0a3b0cdf0f66aff93723b1ded0b08bc4b3323b0aed64d4bc4b3523b09950fff87e95d6f21eeed88ec307d465a0c5ec88ec7bd42bdae52cd08ec5e3de669c11d8600857243ffe09410b5485edc2bdade2cd70ef9055ca59ce1d84ca8257545da0bb30af6b68742e7a7bc90487bc4b41b4e2b0125a97687795daa32ccd0ec7ffd983a1ef5760eac874aefe17b6d90ec7ffdc43a577f05db788763ffef3352bbf823fc15fe0c9f066f859fd7fc9ec1d8fff95dfc10adcc1d84ca87ffd003a0ae70ef38345c112e1797042b8595c16ae0a97046bb92a4176615ed0466bc4b5c7ca1ee7680ec26542d32c9a906cb9a78c3d2d801d8ae4826543ffed6ed799aa73b597da0aa90b5485edc2eee0bb30af6a6fb413124bff5bd6aa1b4bba6c16d055b66fb6132a16d7054c9b65b97db1fff49f68337c13be17df557664fb612ba1fff4af6824f411fe1dff0af6bd7b413124bff5bd6aa1b5f6da1ebefaf6c583d6bdb16116b54bd5632bdb1fff6cf685dfc2dfe0c5f41baabbb4e22dd9ed84ca8324c3ffefeed0f2982bfc176615ed7896abbb4121e086525a9bfe54f791feed8fffa2bb5465a0c9f6776abbb61312d4ece776c26543ffed2ed04328303baddb09950fff87cc43c6e09b705db821dc3cee1f3705bb857b5de09aaed841fb2bb62bdafcf4c576c7ffc2cfea32d0bbf74bb63ffec2ed0b7fa8bb6e22e8374e176c7ffdca5ad52d0af68303bb9dbfcf56046673b63ffe1e3f0b2f834fc2c7e08b70b9fb76b3a9db1fff33e792ffd6f5aa86d787685bfc2ffed3ad0f7a8317cbba68c6d7836a75d3e1db1fff7fb68287c193e1f9f69d6b21042bdae92cffb6c25743ffeb76d0b9e82bfcbba6c8414636a61b42e7db76d8fffb9db570dac76cf3b6c7ffcbba6c76df9b682afb0edb095744d67edb6132a0c930fffaa5b5e6da0b53047f85a6582d9f36d8fffb95b415fe17b7064f8337c2dfebfe560b6b21043fd270ff25db85cec3f36179b2473a94b413da906d05df795b6132ac8410b4cb05b41a6e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175f046f85b7c3bbe17057efe6170e180215c904cabe90c114a15d50eea82f558c86a2c304a085aa418ee0a7704e487a54132a17057bde8240c140637bd045b85ddc12d60d6b05b587dade25a1fa50fd9831cc2ce60b7306b0828dc13e60c8b04e58332c10161f1b06b9b65e476e234e56c0668b0e180215c90f4a87ffdb68616410448832443d5209a9062b8795c12ae1f5744d685c14132a0c93622187e943c2e09031bdea6094139a169704b5835ac3ed63b710698bc4b43f660c7305b982b6c13b60d6104f98322c19960d7304cd8316db2f20c670fe38592414ba165d0bf8858745bb20b96eda1c7a543ffe964369a187dfc2e0af7bd548eb110ba6871e9504ae8324dea86093d069e8220c16a617057bde8240c1a7eea7d0ae6b410bea871e9552a1b950c2fbec142f2a1e150d0285a5438f4a87e7d828585438f4a8257419261ef578969239c3d36099b06d3b590c11460ca30f7fa89242e0af7bce0a1c5c151a0581438f4abb90c127e173f0b82ba5f3dc871e957b2187bfc2e0a8702fb21c7a542e0a90fceb21c81c51a0596438f4a825fc2e0ad702e321c7a550c8717055c217e90e40e21e5d044987ffd7086c24351218220c19060a830b418795c18eed842d121e090def79c24384bfb5c0b04871fff4e2185edd18861776ce21c7ffd688608ff0effa310e132a0bb37fc16d10e132a1fff6221bfe0c1766f042e221c7ffc2dfe0cd753de6e10e199ef334ec21c7a7c3dbe1eff05ae823758dfa1f7ef821c2bfc19be8082e821fd56491ce1ebf0bcdbcf143f364d7effc1c257419261fff7341834f411060d5305a98255c14ee0a53047fb9af5ef7a0803753eb6e0c12060d3eedc1c7a54134a09951bde825ac1ad6176b0fb587ecc18e6097305b985a642b9a0c8b04e58332c1a960d732db6ad60c3f7e8b190f5f6d60e132a89830b898258d8a4a166f0f829d05c3f36179b0bc39239c111a31af61226260e132a0da70bd387e9c13361f9b062d87a6c3eb61ec70f6d85f1c3f0e48e7052e822344902169d786487c1462d23da8f341c2575ae06e2830b9e87d5c1aee1eff3de4bdef41b4e099b0f4da4a0c3dea48e7789664a0e1206173ef141c30042b921fff684182504155217b7063bbdef410060903045bbc4b41ac2ea7d0f4a826542b9a169915ab826946f7a096b0fd9827cc156ef3c5578287adda78aa03ce841c7ffdde061f7f066fbdef5010709030f4a87ffc3c7e09a572967bc0e1802a3030b20a26b412062dcd498175c0e3ffe1f9706db859fc16fea302c381c797411261fff064182a0c2d061e57063b87a7c16ba08dd5d7e87dfb26071e57729685a5b46078d030bcb826dc129e175f0faf879fc1afef7bd0481a27731a0708010f2ea780c19020d9905cc87e642bce1ed705c787d3c2d9ece850fc7b780c3eee1e9504ca826943b9e911d0af687e95e25a0c8f06b09be9c1a71de03dbde8773b3c0709950f2e8224dbffa16dd069182c8c2e461f2306ab859dc2f3e0bdf660182cfc17fe0bb35e018783c15320bed0432b0f943d2a090305528ed4d72021ee104708ff1b7807c4690af0992ac132a9b8177827300e3dea0bff04ca82ecc2bdaf12d06b0a100d723a1e0ec201c7a54132a09a50ae685a657942991d0fd2821fcf2da09bf0ef785fc562020a714dd6ad225e4020a1514a077ff6100209957efe85c041a2e0897052bbdef412060a97046b82ecc2bdaf12d06b08def412d61fb304f9857342d32b91d5e50a64743dce1fa506cb87a5c2c2e0d6d58d47f7f6132a1e5d0449a53f415ba0c83054185a0c3f6e1e9f0f6f82d7411bac6fd050782a659dfa15ff05d982fb410cae4e5066687a54132a0903061182fac3fd61fb30b3985ecc12d6168b17eb82a94b8d608854f4273bf6127e1ded789692d4c2f361f9b0b338f004d5cdc6fddd7e824fde4fa15fedd7ec26542bfe0bb30b4c833343d2a0995048185784134a0c23642082fac2fd61feb0f3687ecc18e616730bd98212c2d161f39045ca1cc532e2e4e4ca7ef63f43c6e0c1f050fbdef41206b11d0f0f763f7c1fa1ef5487e820043cba0a350b1a878d41206d27cc87ec240def79e0fd8400827243d2a099574be8220411620cb1055882cdc3e6ef7bd5abe82b5c3bda0a99789692d4c6f7a179b052d82ddc12d60d6b0fcd8596c1766086571f287ecc18e616670f13a61548e920b4b06658258d7b8a0aa523c485f14186e093906ca8e73b6afb37bd05bb825ac2bda1fb37896827cc1ac245f30ae6a6475ec61e97df8be828d42cbeda1d041f7c5f754fa8e7d052fbbc343cdace7d0f4a899c46f7a16ed04d282dac147ef919061f739f64c1a1f3ec73ee29f5de1aa32d0576877b41a1e0995053f85a65b4fad1dd4d3e769f6114a9a7deebaba9f786ea37bcd53efdef414be8a7d8fefbc9f62bdae8457896749f614be1fdf04ca82ecd18fa1e6d05f6857dc132a16990f4a82734134a65eec63ec7a54132a1699743e857dc134a15e16fae8d39416361fb30fe5833341019e87d84ca8219587ca1ed51d15b7d7469ca0b1b0fd987f2db70209cd165887e6c9bce0c310b1d968dc199a48255b347def70f7ac7bcdbdec7a54132a08650552a44734f7b0c5f41ba71ef613a2ebbcc3dec30042b920c4104d482f9d0ed9ebbd8600857243d2a1fff449e822cc3f2a0a550f2a82d5469ca0b1b0b8d87c6c3f660c730b39827cc19160b4b0fd58332c14e60b6b60de825043e6216a905738575c2f6e0a7706bb85ddda37a1e6d0af6b210539d9d1bdf11a822ddbc5a0d616268706f6132ad0bd0f7ab3a1590821e6d445e85a65cd7ababd05bb8235c18be177f41ba79af619260d5305a98595c10eeda74dd5ee6af4b9dee4a8cd5ec324d657ae2bd0f298254c3ceeda74d95ec2cdc143e1f5f7eda78af6100209c904cab88d411620cb10558878dc136e1601545e8262410ca0ccd04e698095463aa2a932dab1ca4599ef5890fcd87d1c2d8ec668d45ec2b5c617a1648c45ec7ffc10ae0bb7711a742f63ffe8f3d047f82bfc10ae0bb705a78327c19be) (ReplayFast.packedGroup 4 0x1f050b578776470e58ca3abbf826543cdace450fd28219416deb8550f7b6128e3dea085f0af6bc4b5111a9e68f451c7a55f4461e6d58518779d5845b0a38fffafc8c192e0c570f2b85d5d4d5af6430b4b6fc8e3ffe97230b9b85edc18ee09775b91857b42eedb723845b8240caefd9723cb2187a543ffedb23066f8277c2fbe9dc2ed91c7a543ffef62379918248d3b860cfef991c7a543ffec5230fbf8215c11be17057b21bdef43c7e37bd0b7f82dac13da17ed0b3982efc157e0c0f04058269476e28b18e291c7a554f861e956ee1a950d9c46de2344918283dec858923fb2187a543cba0893064182a0c2d061eff05ae823742e0ac6fcef11c81c54606173f0af685ffb9c470bed0bffacf0bec471fff044185b7c13fe08ff7b21834fc2bda1dfefd11c25743ffe93c35e11824f41a7a0b3d04418255c14ee16df04ff823fd0b86160f7b21ad7b41a7dbc23ce118353d2c859c238f4aa308d5847178f04e7a190b184709950fffaa08c2e6e17b7063b825dd0b8616d7054cbd90c116e177705d99b65b50471fff5fe187dfc19fe08df066fa170c181ef6430fffa94b42c221e3edfe1c30052f861641064b85d5d135ad7c30481ae4742d2dd7c3f6e18279b2f871e9563e1a9f0e3bbe9dc2e3e1c7a5412bab3c30b9e8248c3dfe17057bde8240c2e7eb91d69e16cf0e40e2a302e9e1fb70c121d93c38f4a87ffc12220ae70ef38215c2caeddc385aba770e2e0aa302f6e1c7a543ffe85c3064b85cdc2f1e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8770f3ba770bcb4709c90f4a8265411261fff74518319414ca16650f3282594122e0b17049b8263c3fde081f0f8f8227c153e169f06cf82e7c3d2684a30b0f8217c17661705663487a5525460aa504ca85a64132a8ca30aea95dfc3cda09cd243587bdda5461fd10618ab153a547fbd12a6f64a8e132a15e10f70823843dee5dd305f6821959c8a) (ReplayFast.packedGroup 1 0x3d2a1fff5ed187a6417ce15d70b4782d3c119e1ecf4ee16f68e13921e950fffb968c3e6216290b738275c176e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 55, 76, 79, 90, 113, 120, 145, 168, 205, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| neg 27 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 102 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 55 ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 212).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h55 : (2 ^ 55 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h55, h76, h79, h90, h113, h120, h145, h168, h205, h206, h212]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b56 b60 b72 b84 b102 b103 b106

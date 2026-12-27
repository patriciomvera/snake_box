import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740957888517) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552966797) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 79724190736521) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504530632850) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47832447049751)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 118208171548823) (leaf 118207768879239))) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 18143619768329))) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10671579283))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 33537051025421) (leaf 51129237069837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))))) (.fork (.fork (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239321546759))) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 128104447402149) (.fork (leaf 101716168335497) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 101716168319113) (.fork (leaf 128104447385737) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964965) (leaf 59927477723179)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 103915460010125))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))))) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 64325524299827) (leaf 93089501971846011145191444)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 134702322458773)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 65425170161715) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 125907571875973) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 136616439954784637960077444)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127007486173319))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 57729259986953) (.fork (leaf 44535120437257) (leaf 57729259970569))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59929625501773)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 121509793849485)))) (.fork (.fork (leaf 121509793800333) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 114912858267791) (leaf 131405532717255)))) (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 101553310987325458780586000))) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265))) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651)))))) (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 46734814781461)) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007239381) (leaf 134704738771141))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 134704738771093) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426781003847) (leaf 47834326425623))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 135804653084887) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 135804250415255) (.fork (leaf 122609976533143) (leaf 135804653068439))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142661511833270045606740120))))) (.fork (.fork (.fork (leaf 142662397276985583665217688) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364418591) (.fork (leaf 69825364353055) (leaf 105785658228184424664186958))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599))) (.fork (leaf 122609976598687) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (leaf 62129454243881) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))) (.fork (.fork (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946257))) (.fork (leaf 62129856913489) (.fork (leaf 70926084202577) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 62129722695729) (leaf 70926084186193))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (leaf 2023543)) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213253971786519461942) (.fork (leaf 113038991888536552793096246) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 151729562424653919393988790))) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))) (.fork (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905641238745))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))))) (.fork (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833403)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))))) (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4276487) (.fork (leaf 4227337) (leaf 4227341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4342047) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4243763) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4227393) (leaf 4260161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4260199))) (.fork (leaf 4276583) (.fork (leaf 4227433) (leaf 4211055)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4358527))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4596271))) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522391) (leaf 4571543)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719)))))) (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257)))) (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4424125)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4587991) (.fork (leaf 4424153) (leaf 4473305)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4489695) (.fork (leaf 4522463) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))))) (.fork (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))) (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11677319179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))) (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11677319203))) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))))) (.fork (.fork (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611)))) (.fork (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 117661435084876)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))))) (.fork (.fork (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))) (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820))))) (.fork (.fork (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39461732434))) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 5538369) (leaf 5620389))) (.fork (leaf 46176444995) (.fork (leaf 46847615557) (leaf 46981849669)))))) (.fork (.fork (.fork (.fork (leaf 5800635) (leaf 5817021)) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6349397) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x10011ffe5b4c4205012e00f040f0a03c503c5d1e375e9209248fff2da121190125c0e76075781da10ed40edab20504924328a3ffcb5e88a27028a028ac0e840e8703af03c1c0f580f5a07b381ed11ed607b603dc03dc809285af807af23dd90ce85af946070182027ee8d6f435d233ac19ec0cff0683834680d28069a06a3819e812de4c0744fb82d5816be0b6602db01ec90ee891e72d7d16c2c1e76db06458382c29d2b4100111b6229944ffa23cd0b14100109fc0f47423d08a6511b40986040b22ab8159e8546044d1318850d8f47a2db4c0782b083dd916d40512899d597a45ab16bc11cf7657208028fff2d58a1048104e0444024e024e80e8c0e9b474f81d401d4c0ea7287a343840e90d8c706070302c27ee8eaa46b7a1ae11ae486ba42db02d7c19d60cee033c033d80e788e9646838344c1a8e0d5f036201b2819f60d17068f035981adc06c6068781b200cf4495d48f593250275c11e7052b029680a1c5652458382c281d2689f704b7be398200a3ffcb542882a049b024dc0e740761076923b581dae0edb03b7142501d8ed81a7e815a9e47db813e2c1043ffcb5328f8647c583e3ec8143ffcb3245a944319164087dfc3ffcb39a07de03f003a681ed407c207ff81350b4660f975fa2027dc1ffe07e147ff816c40c1c0b6e03eb23bcd1ffe08862d1b968e513de54e16d37a3378524ed12803d43257c0f428a47023d13b3a71b43ffcb47a3f4a2d2aa295c14b611eb4343234391a1e8d124675833b80cf00cf6034a01a681afc0696069d034c81b2645aa4369036d81b9d3fbeb47c06516d1fa291c08f452ed28be14615a202123a424921888190e066a42e3012611a1c8d0f4677019e01a740d3245e70fff0f510fffa5bd0fff029802998a5bc4eba1ffe45981e650fff04af94c0d92d0837e1ffe05611066a144813ee4b0e0799227bca9c28c0a060704fdd1ade86b846b921ae919d60cee033c033d81a0e069406a901b040d2c0d0f06a781b200cf413ae2d09a12dad0643ffcb4208441b4190fff2d0501f590b640ef3664a07a882ce026fcb3a859d509d1a36780d9c0dcb06ef837dc0e240e47072d13254175c8fff03e8b14f1815e59ec436d236d90da006d204fd81bf81bce04dc49f2afbd208ad02bc08028bae629e21b691b6cbf83436801b480ddc071107290395c1bce073004dd2137183688817045901348086035d909910fffb39f0fff1493a39991b3c13a3458392c514e8d6434b3948752b20559c843dd5902accd166750ac2599445af966ec0ef8077a2bf9b631c13dc09ef21bacbdf82eb2194509a805122cd7218400c220c2603f101760176456fa44f7d736acd196694ad12d12644f7027bc27eecb0e24ae879887d9325766544297814be57f36a70a3ec92841124a09f057f3698207ce82db02dacb32807cc03e7013e2ae743f2c98bf5fce1ffe0c1f074f01f101f8c0fbe6cbd83bd909f054e16cbe24fdd1ade8d72435d233ac0cf00cf606838343c0cf44c941ea74fc51f3505b60fc9065247ff963a8b2d4865a065b01d401dae07c407e303ef9b19a0ef644b710dd4088311821ffe595d476783c580f8007da43ee16081b19a09ee0779225bc0a233f0ab2b48f0b03c8d8708200a3ffcb292882a024d024d80ec20ed2476d81db8b19a594c0763b4a7e7cf43b7d86ea0674afed0fff2c9303efc0fc00e9b07b501f081f0c58cd0779a12d8419a8a260220827dc977259314537029cc977e45824248a12410da53be208029f454f4381b480922849046db13bd112ac047c245225e78200a25bcb22e88270447811201d4c0ea72c8c224181d5489f721ba819d28625636039e4135013ee590f453f01eb81f140f8e07c7d0c1ac67164310f8d640a0ca4d9044517028bc1edc0f7303dd13a4ea7056401b20204f8afe70632b1930bae4329363d10c640c6b031b01f889efe8674299f11240b1b01df2afe689ef2c77a3cd993203e6eb1d858bc64c44b8da62fa19d25c6c10011ffe080f022201ce81cf60e86074583a5c1d348e9e03a915fcd13dc09ef073fb633895fa3a3e1ffe58cd43a301d841e1607c003e121f100f8c04f8ae8b0561a01958bd6c38163250a243b7eb18a85121d5509f2030454e1828903eec1f2420cd6c5f23dbc0f753a621f8f3dfe09f162e60f9c096f24c44b0082eb219451ffe58702c55962b5183e06100308830981d3e0ed6b0df54e1460558aa87dbd8208200a3ffcb142882a024d024d81da48ed703b7583787ff962711f7c87e4433a5869832923ffcb0e6d869466f029e80ce80ce6033881f801d360f6a07c3032dd1ccc87344735236780da40da7037901b441c94587642b084fdd0c100d6f46b9233ac0cf04b0e069f0343c1e6491eb22bc8584623bc3ffc9f54a82f1f2f0fff03f0a3aaaa7041e3a60343db81f1407e202ec02ec8ae6c1f7a175c86526c29a2f28183e065a03a803b5ca9c2d15a07cd24fdd1ade8d72435d233ac0cf00cf606838343c0cf44b311ea70bae432923ffcb040584042f3032cc1d4e076e03f0275f51cbc8d9e03670372c20f409f70b0882c4df5f410051ffe5835441501268126c0ed2476b15385b034500c1d8f0fff2c1101f781f0c54e16c11a4fdd1ade8d72435d233ac0cf00cf606838343c0cf40fff259887a887ffd81babf9a127286443ffc0e980ecf03ed23eeabf9d40307cbc4fdd1dbe8d6f46b9235cd0d7486740289033ac0cf00cf3067b0341c1a1e0d5e033d15fd923ce11eb2c0222d5899281d7212de0b131f81010010924cb6f058d01d9989960bab45bb02d6c706444e15f09075644b7016da5e8c1949af508b7205b983a5c1d9c078a03e001f041f6c07dc2a70b4f51181c0c0b030404fdd1f768d6f435c235c90d7486740289033ac19dc0678067b0341c1a260d4706af81b100d940cfb068b834781acc0d6e03630343c0d90067a09d715eb4af820ef244b7016d8af7a2e9e23ce11eb2bda95ed91c7e872146cf01b480d9c0e4706f3cb0b84b78ba785ab02d7c9928490607d5b2c3114ac0a5aaca50b07058501f4112de29ff750f04006bd1a10281e1452b2a8b905d64328b5de50bb80c660633818d00ea2076c07b983e38aef40f9b47e5219d0af1c0ef744b7016d8144c443c9763051204b7827dc97588b5605af90c750fb0c96748f3a159015960cea433b233ac19dc0d5f06b302cad09081682ae643f2a080084926ba2a203c1114088b0223022381d0c0e8b03a701010a9c2d7690747b573c3aa41584181613f7430401d511ade86b846b9219d019d60cee033c014481aa40d1e034b01b20ae8c890604b7827dc9702d74f431505c2d247613ba0ca28b13224b03a490a8c0ae65416818a0963832ae77af301e0bac86516b7ca2ed80c200611061303b4c1edc0f8a02ec02ec8ae6c077a6b580fc7848315cc40f988fc745b54ec282b083f1d0ce8096f2b94a2c1c161444960fa504d42603b5be916ac0b5f07d735c4823ce571a062fa1b05611e8ceb0347034ae11a414b00a5c0530053311bec444a8d074675c21d8675219d919de8ceb0677019e01a0e0d1a034a01b041a3c0696068785055846811eb0296014b853a089db6982a11e8122488db84f74e9d96fb06526b6ca28b8145e0ebb07ad81eb8a9c2d6dd6b6f24fdd1eee8d6f46b921ae919d60678067b0341c1a1e067a08f58479c12de4e9345ab132143d254b087afc3ba912dc0f77433a3cd3aae821584abec56ae2b591538527ee86080607035bd1ae4c3750675819e01aa406c106a781b20275c56c347c935ac03bb5597d0ce856bb458382c289d86896f02db56b384b79301d13ee05b6258701dc916264b14224b0eef8775a1f210ce805b6980f040042eb22418ad128a7e053f815000a8205422a7821f210ce805122b4995a450864056604b7827dc8b920f7b6a71a299823d6a8934343240ed416c2d5816273df612de0b13224b03deda9c68b0a08f5a4f5c567d538527ee860806070302c1ade86b846b921ae919d60cee033c033d819ee0d070689834680d280d47036081b280d040d17068f01a581acc0d6e03630343c1a4c06c8033d047ac275c11e72b3023e490ce84c0745ab132147a5d59709efe896f05ab4ca7833a1595c16b6040048fc049282860295814b4050e050dd644820021249ac7222996b210236811ae04ce040b21261155c0acf421521644a02c2d6c163d58ba08008492514ca236811ae0816424c21150155d580a0800890a047984fd1102c8a92044b02b3d87da0b3b031d0b2b84b79301d13ee0b5f258703d3d162604004328b5849121408f3023c10f8827e88816454901e5125168896020e30fb409c00cab626f840b118be858411570400424928a6511b408d7040b21261155c5602422a02548167cba3c02c883cbd16142b3e0ca2c3ec0255232ad19160b8b0b25216440b2005920567a18b0330c10010924840904650232c119c54e1476f24fdd0ce80d6f435c235c919d60cee033c014481a0e0d5f06b301b20aba4cc074328a2d5816be22994765a15901596059442d022cf916568ccf065d906d9dee82c4e761d50beae742daa850d572914fc0f7a69500f92aa7ba3028aa0607bc277022d58aa088906219a8135012de55b6429802998275cd0f545af81f29963ac3360f4d05d64328b43d50ce80b5f03e533f5c0f4c847a04fb95555148c5590452d847ad0d0c8d0e4687a344919d60cee033c033d80d3406ca069d034c81b264d91226222f4c9b7404fc0509a321c1956a7e522e48f93aac683cf9a5cd3bea09fc55790797214a00ca2865268f3118f90da40734065ba197019568c872abea10ca26e4889585ac8d0765d904fc82eb34615a3cc55651112a341d0d088d0a4675833b80cf00d2f034e01ac00d4004fc26c8913110bd40bd6a59506516aafa33ac1a5e069c027e377782002341c122488da0a69a21280ca2851c0a529486c655c10010bac86516a982295c14b611eb425881a191a1c8d0f4689233ac19dc0678067b033fc1a0e0694034d01b281a740d3206c99364489888bd326dd013f014268c870655a9f9488e2889a446d020b914cd54b41e7cd2e79df504fe2a87014f914640a3b028f1543c1e5cc63e4369037380dd806f606fb024ed09bc08b32428213d109a00481436f236f90dc08d9e03680369c0de40d9f039255058523d18583822382d0e0c8d9e03690369c0d9c0e4706f3858462d5c4f087cf553d49dc0d08105ab02d78a60cd0532a7c94eb09dba3d5e0a184edd884154e143de21f210ce80b6a27cf225be19741ef10f9086742603a2d580b6c0eeb44b791724162605121d2aa297c1ef68b0a520f54dfa9b70f779d0f04014209024e80e7d44ca08028fff2a1da33780a600a6609d7236390d908d934675819e019ec0d07067783448a96c882a0232024dc0e740758076923b5c0edc0edf44b7952f116ac0b6a218ed140aa5d141a8763d0c7513ee051205adcbdbaa36a15848d90431d45ab1522d12de54a92a5203b780ea80f7707ddce87832921968196c0e9e03b54c48aa4fa3a181d160e9703a94bc5832935264a92c8cb2065983b6a62441d800f5c07c198655493475d83b3a5e4c1949a91c4c3245b902dce9ef41949145c0a2f9d270fff07df01f801d34076807b503e180fb407e16a38a14d814e40a76029e0fd19096c3ff106e5a37391de68d9e036902d681cbc0e4a129687d687ff940801de68a26a02b0fff2a3083ef81d340768078b83da81f0c07da07cba1f85a053453212de545b478501e281e3653270f0d5452474303a2c1d2e0e9e03a901d511d1e8b6a88590bae6a2622f280ed40f9a682287e4aa209510d16ac5140689882da816bc0f772829d149a820a3e3e8a0c3aec1d9c0eda076f23b1916d50e6608008fff2a132102008c80ebb03b003b380ed0876a076d150ac1d8c858c076f22daa7c741584863a8ede45ab019d25e4c10051ffe54024415024d8126e0758076923b5c0edc096f284b215847e808edf45ab019d016b6075665eaa28980dc48dc746e5236780da40daa072d01c840e640b1305d5a2ea95546065261ec97d885d7219491ffe53ef45e501968196c0f1b07df225bca6c685611fa034fcd0a194fca16b74fc616274de2162609f7a6c9065247ff94f4d16e40b73074b81e280f8207da47dd025bca7a885611fa023eed16ac067405d3a38fd0e428d9e036901b381c8e0de703980144a25a5453c7cb43ffca73a5378428614f1d1e0c0f1743c814ac80f0c896f29df8f26a9d3a25bca7768e8603a914ef41d1e8754433a02daa5eec15847c46f19aa75c5140694aa2d58a180065269d8a28b8145e07ba9d294e87433a14cfe5e2c1584a50253aa43dd52c2a955a286ca5623d5e1ffe07e007b503e18976a856107ff81f85a0188b6e7f090fff05839117ca6c4850c29be14e400fc00f6a07c312ed5162c52b90fa3096f02c602c5ca6fed29545ab14300a70e87baa1874e87433a14e09117c533e974d538003ea4bea84fbcfc387c9b28744af142ea1ffe0f176959016303c354dd11d5c0f06078dd34ea9b821d800f5c0f8ba69d065247ff94d89a53c8cb607df21f9112de536344fb8144816b63cfb1ded515a1f355319299214d7509700e7ba579065247ff94d39145c0a2f078303d6c0f5c0f6a43dd03ddda53c896f033a02d59e63c3ffca61a896f29a3229f81e140f8f298e0f92a99e21e400f8c0fcb694f219d016ac4459428914a00b08c1001a66e880e040794c703aa41759a65a8bbb03e4219d0980e8b5602db02da874403baea6524ac9288c13b3e743c1584a64cd2c01e4d514145ab529e820023ffc08100409075d81da11db40ede694f219d016ad301e1ffe0b07222f94c5116261da2a62484b8a5790fff2987a2c4c7b542c4c1ffe07e0078b81f081f0c4bb5694f21586959c221a96ed137420042da87e5c3ffc9f3c8b56297f225bc7b543ffca5f6896f0ed10fff297c225bc3da43ffc12de0e9a03e103bcda5c807a8450d94b940f4287e147ff816c4a57e87d6677d211e8148e51e6a3bf4f017e8d0fff029804eb90fc285b103eb347983d454b5d16d652ce296893e790f814b2e0ef80ef203bb03bac0e780756a56b093a039e22dae7cf43a380ec40f8fa5770fbaa57106514523811e82a28c2d64533a2368190f35161eb650811eef0561a09d514f2945a2d5a7cac3c2e60353b6116d61dda943b40fe1ffe0ecf283707daa84083dde8a4c2d5a8064158636442eb90ce80b6a295021798a4c875f6175cd149433a02da8a54085e60ebea1df19f3c8e5e481d2259a8a850818443875687ff94a2d0ac2528d294c2fd0076943ffca52abf400ed10fff26030fd001f7c07e007b503e180fb52ed61ffe3f401d350fff2941239ec1d160e97074d23a781d1ed04e0ea904d4a4ff0f8fa1694bc33afb0fff293ba11901d5e0ebb03b003b38a15a1da2175c865247ff93018a280d26242f3031ac0c6c0658065901db80fc08fcb4307014480ce80b6a032733e7989ca397a08028fff28989496d10540ed2476bd09587ff9495d1f0c8f8ba169065147ff94568a38c07e147bb93a1d12de058c149ea2d78110c09f7271323d5d9b72847a17189486914ae0a5b08f5b47440d0c8d0e4687a1a211a24879c4675833b80cf00cf3067b144e519fe0d07034a01ab00d940d3a0366035c81a4e0d93050f826ec1e8c88db114cb48801616ced912f285bf0655c194586d845d34655b0d05190f0f8e0ca2d1e628f581e71a2728a1f07a32236c12248d0743422342919d60cee033c01a040d0c0d16034701a480d3806b206cb81a001a540d3606cb01a801b0c43ea04dd947e10a540a4a911704924328a284d14ce903728a2014681956c3c1424c33b6487d8c3e308ad09d6052394791a3be0a1f1e8d0d8e619b22278200a2eb9a3be0f46689c4d0682492194511b6459b4489228d80a340d074655a33ac190e062203430365e287447ad0d0c8d0e4689233ac19dc0cf6035601b040d980d93a3550fff028914031a2908b6a02d883da80fac888604fb9468d12be0a5708f5a1a191a1c8d124675833b819ec06ac036081b301b2651390799243090f508fff28d302c2d0c34db1e0ca28c46276c93a487ff9467c1e64c9688b310fff03d4212491ffe047a0523938d89c66517c28c2b4404a3028c87031113b640cd4946a42e30dcb00930cccc4343233ac1a7c06ac28b90b0b8533b166d1a7c88da887b065168808147028d4b72c19570d9743662366919d60cee033c0341c0cec0698069dce278328a3ffc0c34515e03d4211e8148e4e330533b44040a38146a5b960db70195689124311023680c5c92849ccf0fff046d828cc8b361ea20ca48fff065b03ef90fc8867405b50144812de09f7984f0b6a9db10fff03ed342047ddc3ffca29007e1549ece8787ff94031a01c0b6a1de706514639027f8a98d3b62779c3ffc1f2e8f7a07cd03e581d8e07cea23f44db9d4706d203688379c1c9415e9619c4d0983a850f487ff83b3c0f8207da47db83ee81f76d126618ed081839a33bfc7354fd001f340f5f07cb025bc88308b13a2314ee0688c22c1c162e0f93650e895e284d42d58a2288f6b1fa00f5e827c10c741d8c0f7a07af83c380f980e8f287b2241812de0b1e288281f2916bf32be0b384caf433a13f5dbf9c194511ae0a3a04892341d19d60d2f034e0363809f843e521b513c2995f0f77995f040147ff82098104e044404478112009380e76074383a6d1d3e0ea607539438116ac50e242b0bf4083a422da87555436513dc096f05898c27c1d5485127c8750d6458393e38755543481d268eaa458bcf8e856f928744af0509a42b089f851d54867404b782d6e863c2c4e7c741cf1144c09f70220a5e7832933a5c9d9f3dfe1d1c076203d701f041f1e4ecf1f2550b2474701d881f160f8f07bd33b6116d43e4aa1348464073b03aec1d9c076a076d03b1936b44f9e685023b790ce8058c04b79128888550e7e0b113e3a1d56896e21f7a1b450da407349d4b505d2849a24dc1dae0ec7680622da876fc1949a0de86742843a1968196c075007cd22da812de4f9f04fbcfc4a842224e8a09c1d22a1008fba07cb22daa779d41ec9f464ede67d6222183e742d5816d405b605af84f0916cc0f5f22a7941b108644fd70589b5afa8348f9e877922dae779c25bc13ef3f82110d3e561d5407e407dd83f2c1eee4ede45ab0a4f523d6096f04fb8221a7eb433780a605052076f83aa81f3cd04145ab02d78527accb81f67504d449b83b5c1d8e8b6aa019504503a41410516ac05b609e1225bc1626e88216d45041449d01d4280653e8c9f4b31221ffe0fbe03f003a6c0ed00ed203c603da81f0c07da03f0b402d19bc0530053304eb91b1c8ceb068394075a0408561044303ffc9f548b5602d88c2a00faca9d0619b07a887ff83e5d16b70ada1ffe0ef34513012d8a01c0f97615b22d58088209f70f4387d049772420722c3853e82b082db8110d3e7a1ffe4bb542b0940141de68b6e9fc311eb04fb822181ffe4fb645ab016c40faccff0453b0fd191b968dce46e7a36780da40da7037901b441c9445558ac73f4b9fd90b12229e240e89d1c3ffc7e88061a0318a1b0519d60d8e22cc03cc90f50847a999904429f6d4fcf4483047ac863a4fd645b5019d09fae0b1370bb0a1b0f4d0f9e671323f2c16bc058c266f93f226c2d3f281df4a93d47e582dae653c2da84fc24f0a44304260110acb2185b507e4833a4c27a7e023eed0ce897f29f58856113f0a2c4c9f5e8f77433a0f1f81dd48b5a4b690fff07df01f801ed407da25daa15867d553dfd88b2067497634ef367cf07ce87ff83ef80fc007da27ca8f9787db83eea779c3ffc1ed48f6f03dd4f0d82894e87832923ffc9f2a8cb3075381db80fc0858c04b7c45987ff82c489f1a8a27074381d789f021ed20a253b0e1ffe4f87475303b6c1ee64f811f7f0fff27bda3a7c1dac0f6e03ef2a4ec89653c3a1d540ede9d0f076125ef07c884fb810051ffe4f434447811201124049c074da1030103c4f4e453b029dc14d44f6a5ecb04618230a36cd0db48db646dba36780da006d206d38377c1c8e0e6603840379c1c34072205d530ce015b4856c45d72fcbc15f60ab605532a720134e0bea136d4f4a679e21b481b6c118608c28db346db236780da40e47278dcf2287ff93c289e7c0ed207b54bc0a789224da79cc379c1c340e4a8a3f096f076fa19d00a240bae5498254bc0da40721039a043dd1754860e09b4a15b115b49505072f2137113748d9e060382fa984cd0ce0175c8e12070d057a515b48bea154d0bae46f3838681c94433802b622b6909b8854e86734f0d2755111f514ef32060da33c0e1d760f0607adcef387ff81ce81d0c0e9a656a13aa8527710921c340e4a9dcf0dce46e7a1b481b4e0e4a0af4b0ce1104c11e80b59398a0da206f106f38392a235522e449dd3b811f2ccee102c413a711c7e872146cf01b480d9c0e47070d10ce098948ada429d10f31153c8afe0b193aae9dbccec21ebf0b139db90c0a9d13096f2743a19d18594321e23dc1005175c8fff054302a1c0f5c07c107c3225be1ca419d2603c296c23d686864687233ac19dc069a06bf034e89b744d910c13067497bd4ea7275913af89d6b3af61edd3a829d304eba42c44ea982c413add5218a0be52744c0a99070a76028903dde63dc194916e40b7304b7816309d24ce9f174d44e69d390a76029e10f5e74cc3dcc0fb93a82200c0588522706d1072510ce2058c25be63dc38fd35d70ce213e63cce0ca48b7205b9c4e8853da9ce8329228b8145e096f07bba19d1e63c22180b1809f72274238fd0e428d9e036901b3a62553a1116ac0fcb07c901f92641c25bc13ee4e3a07e583e480fc80f9e671321e7108f44e69452b8296c23d6868646872343d97ae0ceb0677019e01a0e069a068f034e81ae408869b1d4e6227320f468200233a82c7c52da143e088689b9040042492194511b609124683a1a111a148ceb0677019e00d0c0d16034701a701ade0d8e0345034d80d4406b006cb01a80285443ea271e214a81494052426dd032ad0930c36c05bd031c887da8596420d054c82493358c328c291c9be04e3467132236c1467166e9c4138261ade86b846b9a1ae919d60cee0679833d81a0e0d3a0699819e809f938361f960f9203f203e791f668b5e99050d8e46c7a1b2119d60cee033c0341c1a740cef0699013f01f960f9203f203e7999048b5e2706a11e87d9c1001122499cc446d14b187e583e480fc80f9e47a33320916bc058c07d9a11e89bfa84329a7f147f02452341d0d088d0a4675833b80cf00d2f034e01ac00d404d5114cf05d64328a296c23d684b111cf01a191a1c8d0f468932f5c19d60cee033c033d81f960f9203f203e791a0e069a036081b281a3c0d3a06990364c110c4c8245af016301f66cda3423d018b09b2205de66dd03d1909f80a1f086d26731460609920655a13714fca06f246f3a3ea91b3c06d203674519846dc46ea66f9361514ae0a5b08f5a1a191a1c8d0f4689233ac19dc0678067b0341c0d3406c10365034781a740d7206c983d5d0bac86514329211e852de8c0a26c7336440bbc8bd302f50317d0c443d340655a59e82d9a065c263b05d645f78191050b417590f38c4dc450f83d1911b62299623708e4a68c43d5d08f44d441847851fc09148d0743422342919d60cee033c01a181a2c068e069781a701b1c0d36035801a809aac079c625810ce089b88a1f07a32236c87d4296f4249219459ab80a67481b85c350a340cab624a90fb024c419450a540a4a2237032ad1866a5360ca2cccc45238299d978405d64328a52d909f8151445f78436911b405de518182a5c0bd42b7a19574cde619b030289a6c0f46450f93459200c8734473521b481b4e0e4a110495e982492194511b64cf404892341d0d088d0a4675833b80cf00686034701a701a6c06a20358036580d4043ea268c214a8149405242237032ad0930c36c063902de8b7bd0f8c29f45c3608028bae626e01e71148e4cf407a3334190da406d106f3839282bd284dc44c50262cba7436d81b9c0e07070581c84118c88c7667ca23682a288ceb069f133e0533d166d1464053e44ad0c7d049dc194511b6091262cda341d1a148a360675819e01956869c035008c0c0bac8a4722cda40dc142cc3e3028d02fbcfb9c286c7abc3d5d1436047a219b133300f38c4b0219c11371143e0f46446d824491a0e8d0a4675819e01adea73e148e4cc1085b21b051b0c8ceb033c03428122488da046d95148328a35bd89768ceb069f01b0414ce9068065f8cab829802998275ccb1d4364219e019de2218219b0f5787cf225bc994e93ae4364219e01ae413f77e8142b649fba303813ee0d6f46b921ae919d60678067b0341c1aa406c106878353c0cf44afe664922c2a58a447ac23cf32161f548b172645a10c808820efa48f5cc869ea684018990891eb08f383d5d143728667c1e3bea12de4c7b98f5291321e1a1b481c340e4a219c43a28443442987cf3317c490009f70589931c90a182e3195dd4c6f220c3110221c4302827ee8d6f435c235c90d748ceb0677019e019ec0d07034a01a581a1e06c8033d4c5b84f7027bc13e449d80f3909f7082321b480da20de707251313c95f2c37562102479c23d72b5a14ee1006629203999274e1e720802cc3d175d0cde029804eb90d9086780677930c80fc80fcb07c9025be61d4379c1c340e4a86994c3507cf227dc9600cc0986eb058c04fb8221a1b942eb9983c8bca0289025bc13ee4c2707cd330241dec84413bcb0401430701630110c1044436901b441bce0e1a88ab0bae43293301d0bcc0c6b031b025bc9822077c4289027dc61304c090f9d0a260ebea39791b3c06ce120d827de2484144a5eec479c16b6aa8a0a252faa1ffe0e7e075901e101e2c078c478f01e4897d2cbf10793a19d00a244bea45ab02da80b6c0b5f078721dc597943c4e0a180f27433a12fa90b6c0771450d878184b7cbcba5f183c9d0ce8051204b7827de5b742d581e4e8b6a1fa00f0ea587077284b7827dc7c872e9a080288cf0234097583ab4343d47228d1e080288cf02340f6bc3ab41005978a89f70467811a07e081d5a13ef2e9a92ba4fde08c80e760763225bc0a2409f7963522dd0d9d43e8481b91e3894fc54683712371d1b3c06d207330382dfbec1ba145e48daa0735a92787ff83e5d8af8833619d634be0baccb0065d3217701774280e07cda1350961c46a7258d8ef782002175997224b6e453f029fc0a80054102a103a281d7e0f0b03d603e1c09f0280e22dd81ef11ef68b0a148128ee825c01e081e14283695934b892190a3c390b18c0220ac24b8503bf12c6e5bfd2c3996f807714220cad3873d92a4c73fc1df88d4e1dca0f1d2c36162643d5436901b441bce0e4a039801005175cc4b444bb812f09648136a16b52c3208028bae658512cb9150c0a87054502f3c1d16076007c5010380bc20bc725a41106196b28b5b07bd2162052bd0f560eeccb5507bd216221c841104502a8b1303690603d26988b5706dd838bc1c66072e0bca927ec7bfc3028162643d54a8281b481bbc0e1a0398015a80ca08f7a49fba35bd1ae486ba4675819e019ec0d070687819e81e96ca1345ad8479c23d7256e08028bae6190a25dc09780b13087532c881e1cc3a0460502d6e20c4183a1d0418c10c628c2f0619241282982aa28293170b85adcb02a58091061847649604589858811db41518961e056e141684a21414431194144275a4b4d2bf4799ca7a17c241cc225a43c1c1eb4280e07af32c0916b61f9862bf0774a20c230291da52bed1e4f2bf20f3884d493b10f9286690f2707c910ccc0ca48b13147828bac31b485cc05cb832dd0b840cca45d90754076f03f1c1f940f7607cf32b941df4ca5e87e34ad549fba35bd1ae486ba4675819e019ec0d070687819e823d611e707aba286c887128668871106215bf14320baccac645db02edc0f1c0f8a03f103f1d958e4a930f99040042054abf82c4281e820032af9081404b8078501e4051a646c80f0d4a5c255ca29f81e1642d451c34ab3473d83a2c51a604d424c80e8fa558a2c4d4ec52a4895560f92146990cc909a9264208028bae432932a55150e0a8a020881ef9162e1722148325c50301eaffb088d832dd0da408c646df838cc116625d0090528d32199213524acc2b7c94be840145d722a18150e0544054501d80081c041102f082f1c4d1804d421ca3295994c0ca7907bfa2d5c863a8c0a2529a24ca531d28b894e84a6747a5a7e0e202d29c542d092be949306526219a1b481b760dc70248a124111d688fa051f12c2a529a3028873e8b13941b281606df8371cf15d27cc7a5d0ff518140b1389b30bae432921798179c0c6b031b449087c90a34c93b03e7a886686d206dd8371c1bce07300248a26e90ca08a0711d7065246d981b881bb606f206f781c101c7e0e56072f012455338894602510237c09420ba7429f222fd169604f104f303279427489b343310274c264414a00c9005ca12e8277750e308e32438d223e81b3c06d006d581c101c7e1e33473381b84ae3c3449883e8cf606c993ae8200212498970848a4477823c92e4c1dd90882134c44dd226fc140e132216ac43d54369036ec1b7e0e2f071981cb816b6077642208603d2698979524fd812092bc088b3873725d0047d024ed46708dcb5186236788a1aa54a12de08b605898c26c1efec9e44219011040eec8b5a023d10c7527ee8d6f5c6994288463298811b6685cc05cb836781b96093b424f08d590b6c46f30eed0fff24c82143014ec0a770535029bc0a240a1f21baa3b780ea80fca07e381f851e8cc9c0458382c281f54b9de216a326f416ad261a936c49bd24dbc98688f5a343d0cf00d7209fb90c7516ad10da2c2284d804d701b391b3e86d146cf01b400da40def037d01bd893244994453304eb9930c8d8e436422d58885c8ceb033c058810d820d72022f022ec27ee04f4427b213790c3c42d709d5499162da91eb829891e864c343ffc92d20ede03aa03f281f8e07e144b7c98288032b89a20f50c7527ee86ba51c32946a4bc03be90882441e22dba3028816486d206db022da2ea42d6c863a93f746b7a35c90d748ceb033c033d81a0e0d0f033d047ac23ce495b1eaf49596290c63e82eb2194518cc0c67031a01ea914370b4a16b710de1436050e1e7544b8446ba388850d916e57c243ffc8c7c86d206db037380dd806f606fb0382c0e4207340737839cc524e488103ef03efc1d340768246d03bcd923e843205ad90c75181c13f746b7a35c90d748ceb033c033d81a0e0d1a034a0343c1a4c06c8033d047ac1376490603d0b24980a7c8a4f03d4224ed1436049e91d106514329228c8147c0cb7427c10cbe13dc3ffc91e08534248122d58863a8c0a09fba35bd1ae486ba4675819e019ec0d0703608343c0d90067a08f584eb823ce4905428f01e850a1c97b68b2e04de027c48888fc8123c4127688b3247e2302a2be4194987be0650464fa331c196e8648066b0335c4656c59009bd094741ef0fff029f2293c0f50893b450d8127816b6431d49fba35bd1ae486ba4675819e019ec0d070687819e8210691eb08f3a3588328a19491ffe04412459814f9148c0528052781ea1196e893b432e0127891728b5602d910c750fac93f7435c235c919dc067803410345c1a3c0d3a06b301b301a1e06c823b610838200a7a1c8afc0491424827d64e15c10051464053420788137809f048a30f4381245092084a2049da22cc08f808bf441d9f9b8328a19491ffe0b56218ea4fdd1ade8d724675819e019fe0694036081b281a4c06c804dd84eb891108521028f032dd0f4286660655a31c886d85bf21ffe15ad5195a2c1c0c3c0c5f430d29d1a3d7228c80a68484c140aa2d580b6c0b5f1deb90c750ef40ef7060504fdd1ade8d724675819e019fe06940365034980d9009bb09d7010010ca28652427c1213d2c22887306cfa1b401b7c04812428024ed093c0521028f032dd1dcc86660655a88e92a36c36c0419889a82e615bea16283bbd0c351bf2120c47c9020021249907488cb023303b4c0ed8080a075bb133516ac431d49fbb1d451ade9265337b281542002124916ac0b5f218ea3028181c48104445022380e9c0751020201d050e9493f7423d035bd1ae48d734675819e019e60d0706a901b201a6613ae240b210c80914a299452b8236c09f91d46858a0e9245850151815cc8c5a475f05d64328b1f3990048c660633818d00fb0c2d2423d0159023ce85a048f8867682eb219450ca4c7cc430801848184c0fae637d811e88fe247d0045fa22cc1276852123e90cb78219058456502343a157281b391b3c06f20200213e055ec09c744e531c95102c84be0225033ac155c04da43430264853a0842a43422229c19dc046246a982c5c8e561f4a858a0b132e83044a027c09ca87a901ea827eec6f3446bc4b88328a194914bc0a1b028702d6c863a8c0e03a083d480f540f3a49fba28f81ade8d72465ba33ac0cf00666068d01a501a4c06c804dd832ad186709ee0ca4853e4523014a0149e0cb7449da19700b84049e23d023028863a8b56502b281545ab016d816be431d460711e098ebc8a5e052d0286c0a1c074107a901ea81d6e0f4f479d24fdd27cc8d6f46b924fd10c2c0ceb033c023681a3406940693420a8249219458ec23bd703bc23b9d0ef40ef709fba1ae11ae48cee033c01a081a2e0d1e069d035980d980d0f036401261195693ae047b8321c0b8c066a42d0a2ab829f42361452f8a168755aef7408827e5208008492427c11d2d11960466076981db010140eb763a890ad916ac8ed227ee86b84677034781a7414fa339905d64328b1b7c8e348432140aa2d5816be431d460711c7c8de686100309030981f5c8f525a1d011e88df62ae52392a33ac0d0c29d04342233b81aa6472b03e922c5c08a0917e08008b0a02a302b3d15cc8aae89990d07068d0244d091488db052dc27b82eb2194518cc0c67031a42c482eb21945858a281545ab02d7c8e0e46f346330319c0c680c6a03d521f6185a4847a08f3a284d29ac19da0bac86514308030981f5c87d245850e838282a852e237d82c4cba641a511a548ceb0677033a80d0c068408f3a9d085ab02d7c863a93f746b7a35c90d74c4b851c4033ac0cf00cf607a7a341c1a1e067a046d047ac23ce14c30915040043a701d44080807414328a2d6c863a8c0b09fba1ae11ae48cee033c034781a7406c804cf032ad502a8b5f03a52321cb86c10010bac8fff025c025c812e604ba04bb039e80e7c0eae03ac03c181e14078a078ba3c681e360f1f03c802ecc1e4c867422eb230280a2404f804fb825bc8c444690635291a450b6c45bb8bf5463e4369036d81b9c06ec06fb01c041c160721039a11a498b86077042db117688b760c9f6322085663255179c8b861dc28c46c63e4369036d81b9c06ec06fb01c041c160721039a11a080ee085b647694673452b8296c23d686864687233ac19dc0694069d119d116be0f125d2c8780a2ddc5d583c0219458c828a32232922d5816be0f12423d11958127688b3232e233ac0d380d8e0b0c2142111ae0a4a0489232ad2c181a121a0e06940245210c8117e844a138d049e028f0586144383bfa8b760f0f632211929093c1618467581a522e9d10cd4b9c271821f00953c884219420ca4852106652808829f214a0149f18f20da2161188cd065246e701ba80e680e6f049da32dd093c05c20b0c233ac1a0e0694034d08e0819968616140aa2d5816be0f12423d0244911a645fc1297461c1df70b07058508edd1e1e8b6602db3e148328a8ed116ac05b605af81dc11e24c5fb03c02291c2a4a847a0284233ac1a748d3b46838354819dc06780245235381b1e0d2e0565856508ba40cab42b70a0b416263a3a1e1f044a09c90a57257b0401432928fa1088206d212bc88bc83e821f900703838ec0e420491424826f5c10569c6a423e0195a25cc19490b6c23e862ed019410da4073422c1214a00f008cb7450d018f077f439791b3c06ce0ae843df827c45d1a2e98f0f858988c6830d09c7862309db84b7814488b848b5602db01dc113ee45c8458bc4968787ae2bd08640b1321632286c3c0516e913ee45bb0787a2d6c715e843247630b175df9423b0ee1048a446d14c392ee22d59fa041a191a1e8d124675819e019ec06c106b90364c27eea5be44125ece1ffe0de70fa2a13710b6207a844c901f5908f419cc450b213f10c8808db22370609823d0291c23ae244a89b7119a147e161062a8024ed0c4c0b9e022e027ad09ec895e4273013401374848143792367836f43ffc0882411345ab111962a9437381c160734223cbf7d91f43126e25ad0c7516ac05128ad90e66439a239a91cd68d9e03690369c1b5406e2037901b441c9406e88ab10fff22a4212d88ac8c5515493a1cd1485283761fff154a1ffe1611083805ecd88cc2209079921ea10f428a470519c46b87ff9154c1de68a1b028744c0920dc51385ab87d68220c465a2a3961084b783ffc1f2e87d6425b10c7516b43bce16b63bce0c91145e8a6e45436253c4299fa21149413ee28314369036d81b9c040144632231d08b408b2265306ce436a236781b5406f2070b8392c8a4a44291fa202eb98670056c456d22ad80bd08bea04fb89ba853b452384f9bf42829e0a0c50da40dce7e8d0bae619c02b690ad884dc454d433986db0373a28b42e6e249c1005118ca9b742810fff223c8a4780f428a1a0f5144e00cd50b4b192d0652627b228b8145e4506433a0f7787bba18380a24444f2280214f1e63d13c51c2e8e1b4387236781b4e0daa072381cc41bd479fa89e8853c535744f214bfa99d853d29ab8200b138d15b4856c46cf02a6c0de4082b421804dc85d3229ec2e9438fd1b3c06ce505f06ce0723a91d890c848a82e304988944026ee13dc21284cfd02c90da40db68885040161eab10680da40dc703788379c8164299c4248b119c26e5128c7af42c4e1eac225c40b438fd0e428d9e03690391c1ccc07304a5b05d642ef21825505235be13ee16110bd9a41c044123cea1ade99581ae5447c127706ba467b08e157c245742232c584413ee79fa0da429ce87870e4747252392d1b3c06d206d5036cc1b9c06d42b430a7b053b014f05064a73a12df0c8a2c40445c541c81b481c340e4a110ca9c089e201b390da88d9e06d5258b82893e17820022138a7d4189833744fdd7d7e51fe88ba0fcb5334219d0193ca81c072f2397d0e60873246cf01b400da40daa03670372c1c740e0b06e525eb949d43d88529a390831082e28335412c8096824ee1ffe09ba510481ea10f428a472c7305d645e982f5c4e5c175917ae05ea0a0543fc14cf040162330718120aef4ce13e6ace688c6a05c20e120dd102e08c991f9427dcef2c1d380ea2950e162f11661b9c0721039a2a5684fb83f2d0ce805127d7d0ada42b621371137484300210882b85d721b390da89bc446cf036a81c2e0e4b110c82b690ad88a9a030105e8845b04a7c463419d088740b5b1df50ceb2a290a6b029c3cc7833a1106d09a4673909a42d5c3bc42c4c45d6213386af0dce0705838ec0e42217012770f9e45ad0fb382c60144a190416b0765c924087c805882190214e8377486d20368c41d831f052282890f57a2020651853d243c870d05c521b5429dd18fc1b454e390fda873e8a77053d040190ce40ce7039a21b480da2040145d731025150c0a87218ec394a20330c7453b2a60e2c228bae14341e7a0d0c8d125188033ac19ec06c106c997b492ea2561869f21a8519d60cf306b78361d20141b392abe92a746cf012b106cc144413ee95860ec022591d8d0a3a234f0a4e02e304aa8328a6e161f2c1945206e43ac46438cab82c5299d90e804008200210a04cfc27cc1cbc873146cf0369c1c8e06f47e850cc6504f43d5436901b461e6c382c0e4210f745d521949503e9128466d95c89417a8318200a1b441bce0e1a0725092181056c338184e09b786e701c851ff41945877a8c530ac1c3ac8200217590ca2862e61d9040dc142c8cab45f9826790cd10e9209248651429501490149443a3093104924328a299d206e051a0655a12610b8c8dfa10a616863c1832ae15b4c3430ad9150509b5431d21cca3c390b190e6a2ede231a60103c9e08028bae61bca2a18150e239307bd227dc110c4de208840ad649bc2385d0e188e1a470da14e813ec0d9e036801b481b4e0dcb073301b601b6c0721087ba1b901754849144a313b5a192214e8866a858c86e7051102890efaa19706ee92e2806d203688386886b50daa18640a363c1f040143292a3c131b485cc05cb832dd0b84093b46e5a36781b5e0db30463a23192ef8a70e0802bc9c6194ae6483292a3c131b499ce02e602e5c0f3088b6065ba23190b84417a15b4856c61a3a108417d4a4520802c33f04db210c0415c1005866e2eba0800841829a70bae619c02b690ad889b6454f0301c2f4478d05d742ad911cc11e9b96414487cf4b89540ac2c4e196c3cb91f2684fa85a90c33334527eb507308b60b82aa3c12e2c231a0b820574044f04648535a2b5a86420f9e42c643208589b0b284fb822185064411a0bac865147ff81584856c863206330319c0c68065403a883a980ed80edb03c883dcc1f1c07dc07e303efd12de09f7216d2143014bc05302177210c885b642fe11d88fcaa17503bdd23ce890e0243033a90cec8fca4675833b816be0d5f06b301f6116568ac60b4142e26175b0b6e174c3bdd0b6c3f2a120c0fca45b302d7c16263a3c09d60fa7a16d90b7d14361eaa1deea7ec10b490b390fd419d07e5413e04c2642cd1f95061618bd048a53fc0a13858b8a4914e3c16d816be0ef75c8e87d88589bf2e8289108881deec2c8421942c7a16202c4c74aa8ed6162e5b722c2286ce4368a1b511b3c06d206d50e4741cbc0734072581f6120e00b5f47e505d64328a3ffc84388c1f030801844184c0caa03a703a7c1da60ed603c703db81f140fb603f101760176407de44b7813e084b614900799b0a2108644290211501de923ce8cea47e3a33ac0ce806c121328c5e8286014c025e886c14675833a823ce42790ef542764286014c014b412f44361233b81a360d2a213c81de9143c050e04e3aabd84c3509dc847709d60ce83f1e84e83f1e0883089e08008674211e01de984ca0c5e4360a361919d60678067501a181a140d4a08f5a418858382c28744007d25e403c758360a361919d606780675309584eb108e919bc052c0298029981f8ec2450289108ec0ef4c2472126027dc5df8ab06160e0c5e4360a33ac2822521274aa8b0755c70432211e01de923ce90c644fb81448160e3a20476b0a2604fbc222897a21b050d848ceb0677034aa117c2958143c0a1b04eda4bf84cfc27dc843e121503bd211040a224223121e06675160e0b0a1f0787d2833a016d8088240bd4c9d0a56052d0abd8a4243ffc7e800fbe03f003a681d360768076901e300f680f6a07c301f6809f009f707ff901a484121f86130c5d1a82260512840b049050b4b00987ff8135083b8895f025b0fd191de68dcb46e72373d1b3c06d206d381bc81c942b390bd9a41c00f508f3251048291c143607a145199079523ce8cea484fa52c119d60c5b2bfd41e315510a67869f21a8119d60678067501a181a1497b608028c4f20acb0699160e3d4d125b0a49c559e8db3436d236d97f068d9e036801b480d9c0ddf038101c481c8e0e530388839481cae0de703980ace43e8a90700e3025ecd836888b20269010c03e4e0c4e0529a12b82c141005175c86524415a4f94134e9685021081318180c064e5fcba465c198c15e21ffe419760d083cc93b1cace61ffe109f08610479c23d607a8450d897451a0ea439452f0fff0779b0649524e8b0f7a9b0fff205ea16c80fac84004200a1759175c8fff05878ab3d1b668db646cf01b480d9c0e4706f38ace46b9487a8479922648213e141e20b922ab80aac081642ef2105817a45d3a0bacc16549d7236391b1e8ceb06770351c1af60ace42a4042887708177a0baca4024360a361919d6067806bd03528159c85480f05842890ebc3ffc0fa2ae814585095e023ce0ef34579104580a8c412c432923ffc0c34412d07992ace5116c0528052781b480f508db606e70387c1c4e071e039a022fd12768ade065ba1128093c2169432e016c80fac8b9f0fb2a2a9c160c861e09a50c5ea0800400820023ffc798e853e42d901c111c1687d646cf01b481c8e0de70bd9a1ea1097c061a208a29f8d0ce0044c041709a94fb2c337a08a413482f441869365c3ffc14de0a720539814d0815e07d15740a2c284af011e70a9f0151808008fff0579103481e64861a1365a19c0275ca8ed06c72364919d60cf306a381aa0159c856e042582b99105c4aa608028a3f051d903850da406d106dd8371c1bce0e4a0fa2a9fc93b5205b4040b823adee8410051b9c06ec0b08224ed173c045a04af28c69463c047c04e7820ad0d9ca55f0da92b39445b01b481b640db6037b022fd128e40c644e7058410c4c8cae080088a6426f010584656a61b430f0212c30442b3a08029f90117907a1c42d20490449da11f012ac082b444f25e783688379c1c94fd0a161e40835567a36cd0db48db646cf01b400da406ce06e58377c0e240e470729839680e00071106f387d151934040145d721949189e24b60bd9ad7297e840c0602f42269d42ca098b05f5022c808604026432b01484189c0c96449da17382c1502044bccab3e496c2acf45d7219491b6686da46db236780da006d2072381c000e220e52072b8379c0e6010700bd9a1939140c05f4066385bc9fcbc2eb90ca48fff02190e2bc0fa2bf7c05878ffa808820873043d858450d9c8d9f4368a36990da8a0cd46cf01b400da40da706d5014480db80ddb0379037fc0e0807100717038d80e500e56072f01bc00e140e260395039c81b9c0734038b0392c7e8c29270838014f97fe63ffa601201939198e0cb76015017a10c48066e45cf024ed08a0051e7f2f0bae42f882f9c18f605224b793ffb83292313c0c9840184649019200b440b460627032dd0b04852120350bae43292163816dec009065ba3328147c0521047382cdd153e05e842640301826d42eb90ca48c8f066b0335c0bd0856004d382a7c0b0484da445d02f9821da894a0af10bae43292327d0ca08cc7065bafe6d41741144147e43b61ccc8e6b46cf036a80e0806e81fa3053e829a029a80a6c0a6e05d72110410e6087b0b08a1b391b3e86d146d321b511b3c06d003690369c1b540dd206ed81bc80e200e360394039581cbc0dbe0378038181c4c0e320395037380e2c0e4b1066a41c07f5288ba02288114012768a520257078497f6a05e85fd7218f00c9c8bff0301058285d72313c177c0c76061b0313847704f4e175c85e8426401369180e473a21da893208380fe4814a68652432b019b0193e864e5fcd819017f2e8b323cbf0bae45df017d0134e136a189e0640461d02cbc165c15e2175c86524529a336c0cd808fe064fa193918f6063e02f422c6c16de855e0b553f4a1de70db346dba36781b4e0e6603830a49c29f458450d9c8d9f4368a36780da006d206d981c101cbc0dd7037d0396c1b9c06f6039a0fd187ecc8a6a04d70fd211174b9a20ca48fff1fa4813787e9088ba0228024ed46568a4f027a226bc09a20626065bafd55524e1f860ca48fff029f2331c0fc2864e4328232590b4805a212bd0fff050d87a88228822d8161e118a12d4096612770fff028907e1826e2987c4dd425bc16263f131f8a8f1986d5e07be03ea01d900f1007b107d301f400f600e931f92a14487d545b40329416d842d2180f49a624119440a86d204ab81b450fa427dc1f5486741f8d09a34476a85b605af8e9b509f03f167059043202208e9b555828a1b1e9d073a1b578eca8200a2b7c7c1a850c1f80a1050105408cf023403b5c0edc09f7076fa19d07e0685b64bad0756450d875c9f7721d100f0807ae1f7aa3ddd0ce816114367236780e0809f74bff3ef31eef3d3b175d067404fb897fd0e08bd460e0d0bae43292fb2917940bcb0613818501854065a03a802f187dbe09f70bd82286c7a9c1f910ce809f70b08a21cc0d9c8d9f4368a36780da006d206d981c401c7e070a1f6683ebd16bea4ce0b38056011e1129a85d7219497d7485e605e7032c81d4e0fcb433a0faf00ef88a1b1ead17dc4bd8904482db0f3a0bee4faa50ce80672067383e480802865247dd832dd0e6886d203688faad111e0448613f3dea4793961183292fa3d16e40b7303a603c580f8205d4471fa1c850e448d9e03690369c0d9c0e4706f38f1b81de4850e07dda1e8120e009f70b08888244dd410057cbe89061f362209c111e0448044981030103c09f70220811891b6686da46dba36780da00da7070981c481ccc0708038881c882ba4865242d802d9c78b485c002e8032dd7af005604c413e651f3483e49f08416d852483e47120dbe618200a2eb9097817961e4f227b429c3ce19f2a01dc40eec073c1f2b02c7813ee3c755f0a0efa84fb8f045e584286c13ee3e3c1f218a49053aa2e7b43912369c1b6e126b5f2381e04b08c1005175c8a8702a23c908200a2098104e088f022403aa97b5c118a1e963e3903c0be258200a1949111e0448044981030103c0eaa423122d9816be0db3436d236780da00e130389039980e1007117afd38e01f0a0f57822201ce81cf60e86074583a5c1d3c07521f09a24180ea8867404fb8bbf14fe00b5f74790e775f0821105ef5427dc78a4292478ed04925ef421110125e073a073d83a181d160e97074f01d4809f03ded1efa039dd7bee2924120d8f7a878ea8538029d3ce184fb811047bd4f1ae120c3df05d2aa19d03aa4a4907a6496117bd504321ef50f425e85429e87a84401a0802bda31ebb21050105404640467811a011a40936049b81d781dae076e040d0207c12663dd14537029e80ce806720673af749ee70edf82888110448f413e07b9485b61d35075684fb813500a2425d603ab2f6c8532886d2072501cc03e8a90701494810c847f438d703b32aa8855ca308f19408d529155c08f3686105841e900479de5cc289848fc36cd1b6c8db746cf01b481b4e0e47073301cc00e441070299b040144138223c08900893024e024e80ea00ea7020602078613e09f77b210db346dba36781b4e0e66039115d28231236cd0db48db746cf01b401b4e0e130389039980e1007110391019492ba48eaa555182d9878b485c002e8032dd15fe856045cb818902c0c13e00ca4bd6945b902dcc1e2c07c10eef017511c7e8d9e036705845d43cf54d144e0f0707ad01ed81ee43d595eae01dd17abc86741eed3a6a14b6961184830906d78daa49213ee3c851ea1040182ba4ba6a78db3d2f4537029e80ce806720673bd3c8733239ad25a28d9e06d5036cc0dd0b9721b3c0da70367036dde9cc39991cd68d9e06d5036cc0dd049ae1eeef4e2131615eb13753a7b08030f921e9a21f9010f6bd9a0fc8b8c610bc269e524809f70b08bc7583292f42108643d091e91a28b8145e078403d703dbc0f743cc71eef040145d72f3bde8f47ba11866656a175cbd1b45e5bd0a8200a2eb97a148977025e01e480bc405e414c821b481bce0e4f0627827dc27c089b642890c1e84fbbc759d353bd99e7f23abc1d76076003b503b681dbcbcff5d353bdd84fbb0399e692241879b6f3ea08825ec279e685b607c903f2c1e4e07e404fbbc528200a2eb952da3ceb4543815101f160f8f79213ce9478f3c6f84fbbc76872f21cc11b3c06d2036701c844836a56e524829d508c6a906c08a02302127706524517028bc0f0807ae07b781ee81eee85b6798f06525e61a28b8145e078403d703dbc0f740eea47bbae9a813ee0512029f2584d808cf2607974ba6a077b01df00ee20efa45b302d7dde4cf2e1e5ace35de4d4f2d813eef2c655441dc613ee0bae5e55a2f2c78ea9611443981b45632a06d252d13ca143c901dc553aa2e7b43912369c1b6e126b458f2e2a9e3aaac350ef88fcb577eae2a8463a4b4973241001791e175a08028bae4543815101f160f8f03bb2e9a85ff6f22a0b082585195f896244ac02b4a53aa2966049da11680b982bfe1c7e872246cf0369c1b6ee3f65cf688b673a925ff5e3d21c112074906e4bfe87044705a9a4c3834906c51e0aacf4c6d217041b6685cc2265079253b1241b750f077442db0f769e320f198715e3a6d42db0faa92a1a2c2874941005175cbc58425e017880bc8077142db011040a22ed3a175cb0410aed3c5543be216d87e5cf0450b6c0f920200a2eb90ca4bbf41567a5b3445d60db3436d236dd1b3c06d006d381b381b5c0dcb06f581c081c260712072381ce00dac0dd3037c01c000e220e6e03830e680784605d45d9982e5c0b9805e8465ba24ed0a4204501df22245c091c08de029f220ad2b60294e175c865242e8017000b8239cf065ba24ed137c0a520915247502af8891a048b817a1113c3bdb0a7d0401432921dd871c03bf51c810ab3d2d9a22eb0b64036cd0db48d9e036801b381b960ddf038901ce01ba607111cd00efd916be0b930b0cab915d3c4e8f02dc4e77c77d4906d1236048c036721b451b3c06d206d9837481c7e0dce039a0ef8908b408ba049da1704627e252e0ca484624228024ed2eee4c9a1dbc85b61d5711ac098f852282190ef551cee85b60ea93bc842db02d9816be0ef603bb01df01de4077103ab03ba874da89f7747905d645d723dd877068f27076f01f901f240edf07e583ddc1f760efa49d722d9c0b600d8f436423ecd19dc067806bd835c813ee29e60288866851f548ac7056503158137e16cd0b6408bac559e8db3436d236d91b3c06d0036901b381b5c06de06e5837dc1c260712072381ce01ba606ee037f01c441cae0e6e06e38e680754c05de45f5817a17666b9cf03ce23d5d099806440bf9040145d7219491dbc3b5c45e502f2c184e0614061501968196c0ed705df82f181dec8b6702d8027dc53cc051107d32ab3d1b6686da46db236780da006d203670384c0e24070811972d929102e08b2021801549da5c1005175cbb4d425e03ac80f080f1602f1017900ee289f714f3014440f10926c465d0fcb07c93b4684632988169788db342e618b58200aeced1d7c0eea44fb8a7980a2207b152ffa1c1174fe1c1a1dbe0fbb077d22d9c0b600fb35d958dabc7d5419490ba88b9702e6032dd12768450189fb2c18329227dc0a2219a144df81610158e0aca0b6685b2045d62acf46d9a1b691b6c8db746cf01b400da40da70367036b80dbc0dcb06fb8384c0e240e47039c036e81ba606ee037f01c441cae0dc703830e680754c3af41d7c01e712e0ab9cf032b017510b98093b589f84c8d11bccb6275568ceb069f01b05d76c227808a01685449da11f0123c934011d705d65d5d817790d708d724677019e01acc0d6e036601b201eae865143292291c75a286411181832ad0cb80c33065ba18b9172e05d44deea170414a424ee0ca286525d6084c31194c065c028e032dd2ca00b9702d0a175108ec05c118a2214d0bc2c19450ca48c330629832ad74d819aa0ca286524310018b918660f57452381910099816b242fe217001af68cb74677019988f7417591ade169742ef219107abc100509248bae45e9018600bd0ba79425f0ea3d09fc0a3306398132117b69e4a440b820fc1aec846e048f233ac090486862c0f040147a322628105689fb09a0211f023e64ce20802865245b902dcc0ba889f7071fa1c891b3c0da70367036dc118c95e6118f0511235505c002e0832dd721a893b440b82948714091d4050f84064aab4dabc777c17100ccc5dd6120c3a55451381d780f040f0703d603d681ece0f6b03db01ee01ee40f5e47bb22d9816bee96208f4142213ee29e61d1e07b08200217597440840a025c025c812e604ba073d01d601e0c0f0a03c503c681e360f1f03c801e1913ee0f2645b302d7c74640efb5d1ca14487060daa60864daaa1e1e8b0a030d057f10ce0052e091615fd845b0e8941e1e8b0a13fd210c80a2408c64b64036cd1b3c06ce0723ab369cef0ab3d2d9a0db346cf39dd82eb2194573ea85da05db0307c0c20061103a703b4c1dac078e07b703e281f6c07e203e62e8287e3c1b05611e8ceb067511e785af83eb973fe14901d0001f4955828b0a08f3a9fb462f4e7e95904e7e1161407d25cfd027dd590410c813eedaaa18bc90c608f3b08f820021249729a888a0445811180e740e7b074303a2c1d2e0e9e03a881d484a868e8f458503a4913ee39bf43aa22d980a24e0c2116cc4be1b960deb06f98384c0e240e47073301ce0739ee7360e44ae5446d3822781b6e118a0ca485d0566705d442e6024ed08a00462436d236d90da006d206e981c200e220e6e039839688b6685b2045d62acf46d9a1b691b6c8d9e036801b480d9c06de06e5837ac1be60e1303890391c0e700dd3038401c441cdc07301cd221d5116cce5ce1cfe875445af8e6543a54100508b408b21566824ed105685c1189f8252d084011f40ba906525cc001751172e05cc065ba24ed0cb8052102280252d2dae88d306758341c0d28398104892296c0a24940e08f41d060802865242e001704196e893b4529048e572ea082b442f35ca8200a205c240c1949116c396842e8017000b820cb7449da294823a811b52473040145d7219490ba88b9702e6032dd1276852102280252d658205e846258e55c0af084200aa50bae4329219880c3804de196d227ad17fc0c060535064e82eb21945721e85dc03190319818ce063403b603b6c0f220f7307c701f701f8c0f9b47e522d7c0fb0b91d42190479d19d486764677a27dc0a240ceb0677019e01aa40d5f06b30353c15e436a90b66815b81f4e8b0a02a3018680ae48b2b45bb012100ba885c4167f040055728e450102c88f30557016810d64b27f1acd08da054902cad46b692831abf385d1c7c0f9e8200a19490d9c0dcb06eb0399871f2082b449da32dd08fc42d21c6c8e3746cf01b481b6c08c64463a227808a0175d080307e4079383ddc71c8843203e403e481dbe0fcb07dd827dc53cc0faa5567a36d90da40e371c72a16b9c51ce37c2dc4e2bc1f548ede03e438de82d7016f9c68c3e481dbe0fcb07dd8e2b90b5c05be71a904004201010597bf427ddc68c33ac096257aa08028bae43292bc1c2c2216cd11758ab3d0ba88db3436d21730172e0d9e0368032dd1b5c06de06e58391c1ba607110737024ed0a4204500991acb0411cc05e84415a2afc09a408b22db30adf5d032aa21c558ba047d542b7c13ee2e241c51816e11c6e86d206db2acf9c40229a8143e040145d7219492d9a22eb1567a2e4c1b6686da42ea236780da005c002e081b381b960712072381ce0245486d606dd032dd127688ea023f0255823a816850415a17a1098c4c7a08028bae432925b342d9022eb1567a2e4c1b668db642ea236780da405c002e081b381b960dd606ef81c481c8e0738071b832dd1276ae45022d0294812bc91d4023f017a1105689a7026309b38200212490ca28b6605af8e0b10812046404650232c119c0eaf075d81d801d9c076a076d0249c12540ec64765ae0dc4532a29d4683a1a110b080b0a0675833b80d6406b60358089c90ac405944929a32ec595c10c813ee051214f30daa43b24236846b4e0ba10e63195634308da054905948200217596fe68a7e053f815000a82054203b083c2c1eb607c003e201f180f788f7e5c07212c023d686864687233ac19dc0d4706b3035b80ad08ace44858161113941005700484321bfd24eb913ee051206c7233ac1a8e0ace458537f58249215a11a8e8d4b4675833cc0d0c0d0b507104014219027dc0a2437f41b540f7b858528949ad7a10c813ee04015beca3af80f0807ae07b781ee81ebea9e6028901ec54bfe87044705a1c191b3c06d206d381b381c8e0de706db8d6c9ae54100509248bae4328ade586eca8a860543815100f820f8b07c7810440bc20f7a47bfa479d10ce086b0437033a90cec8cef4679219e919d60cee033c033cc19ec29e602890341c1a7c06c10341034780d2c0d3a03660343c0d900d33035d01ef923d613ae1b098de640930847804892236c09f837a045258dde1bbac1e5908ac08b61a47a9881148c05c4273108d70489211e87a5c3b1d0ecc91e74675219d919de8cf24675833b80cf00cf30683834f81a740d0f0364034cc23d613ae1bc0a11e83ae412490ca28912446b8236c093084fc03ae2149014ce8a134643923a8954a292c14ce94b04249217590ca28c53065f8138413bc8cab4aca225480cd48bf6133f049242eb219456b9236ae02890dcc923ce88670435833a90cec8cef433d2a79819d60cee033c033d81f4c0f9f43c401f501a7c06c10341035981a1e06c8035d047ac275c36131b9b0299d146e051c024c232ad08f005c614a8a4e61158e045642d0a50b0a58429186d6c0f2f445b324587cd01f381e1c07ca47c9a1351b95410016df8124a080296c80b6688bac0c34370604632c3501b6686da46dba2b781b3c06d006d381b380dbc0ddf038101c481c8e0e5306e981c186b9497b355310987c1056848118a581078107e122a429f22528991c1001092488b607972db1c0f4c847a05238dba1275c8d8e46c7a1b211b268ceb0677019e019ec0d07069d034c81a240912446d0235c11b614d3424c213f0109454760800b6cd1b6e0244911b414d3442505294142c8508464381911b65410011a0e86844685233ac19dc06780a8a252d91a540d86020c020b80c5c89d709c904fe05198475d106c13f129c290cd1a65065145330296c096211eb51cf049780d0c8d124675833d80d8206ca06c9818b91956a7e52145065142930292c195690b3432e01278bb542c293f0cda901f3407ce078701448080296c80b6688bac6d00ab3e080291e74433821ac10dc0cea433b233bd19e4867a4675833b80cf00cf3067b0341c1a7c06c10341034e81a1e06c8069981ae823d613ae1b098d9a41f5e0f1307d905b3445d62acf428905b201b6686da46db236dd626a0d9e036801b481b4e06ce036f0372c0e04071207238394c1cb40dd3039801c1862b2082b44593617828901005175cb663440d8178993041005175c86525b22a309c0c280c2a05df82f18559e8db3436d236780da006ce070981c480e1007111b252205c1164055202c0a1740575c1005105685600abfa174057f41005175c86524b6405b3445d62acf46d9a1b691b6c8db746cf01b400da40da7036701b781b960deb06f981c081c2607120723839680e700dd3037f01c440e6007061b0c820ad2d0a36124635831b86c3a0912423d0f5684698236c0f44898a0a0d08b21aec36029af1aa98908a00ae7252d058452bf04014415ad839116cc56662b289d618afa1158148c0534052785e212a3485c009cc217102ea412490bac8bae4329214486bc68c6b06370d7b513ac0f56423d0244911ae08db024c213f00a4822dc4a8ea2ebca7bc3cdd1eac847a05238244914ce88d3046d828c814161e8a08028bae5ae5241c02f6684d2042f010c00bd0b1444f93b29e82280ab34118c8db346cf0372c127684a60859a235c12248476091ca2918956c1448e30410050ca48b7205b983c581f6e0fba07cb217511c7e87214391236780da40da714f3014480d9c0e4706f3836dc0fa09c6044632231d10b64b26080286525ac68d5d916e40b7302dd03b3c1e2c07c107cb23ead0ba8aaa215728d0d068740e3f439024ff11b3c06d0058501b380e2207d044fb8d529108c0aae0415a15a1113c0a8b0aed0401475f01e100f5c0f5f47b32ba1d55ca2aa204fb8d529108c051212ffa1c110e0c8d9e06d381b381b6e082b4b0882278463c2eb90ca4b53845e502f2c0c280c2a061583b5c178c0f9a47d7aab94611e32811a1a0d0e8554413fc458503e9913ee040042eb2d529080408f305570af6c0ad0854802ef2d545114e08b60215226683cd4d51c0f3490a21a198d1790c5c8ceb5ad30400440b210597a7c1005108c0aae02b422a2c6a7a889e0228020ad245a8cae6978846242b0236cd1b3c384e625809f715510d1816a5e0766078983ec81efec9460800840142eb22eb90ca48c4f15728c23c65022bdb1a1a02059108c08f305570a7980a24343a02b422a2c0a9005de45f58d3690bcc0bce0635818d80edc05e00657032bc0fa8add40b4285b20118e8db3436d236d91b6e8d9e036801b481b4e06ce036f037ac1be60e1303890394c0dac06f8072901cc00e0c082b42b00193969c888b61a75214d0149e1245461d2261c2c2898620a7c91af424081358247284a208450c4f079ba31382144099a0317210a90c2c08a7085d92458200a2eb968a28a8702a202f3c0ec4040e02f081ef9696607965a6502668697888a70855044a1a198d17919d6068608f0a510d23d629d0428e0235c16f406844a3e04a08231236cd0db48d9e036801c480e220aff42e805768329222d8691e8a46029a0293c0a50349546cf036cc1cbc08c6423124d80664a093b43cf21b991b9c86e8436801b481b540e5b119fa39ac192c09b2065ba18f03274372c0e24093b42c0213c813ceb6466908053e438221c191b3c0da7036f036dc0902046249b0122a86278d1ad1b3c0db3038801ca008c4b46309b00114418740aeb42e802bfd1c4c8e27438a21b400da40da70373036fc1bb4093b4240895e832921b780e240e66024085b7c24548521196f065242e001990575c1f381ef4d14619fe0d07068d01a501a8e229942452a74111ae08db052d8343d1134c9b2080084015935a1050119e08d2040d0207c12660ec743b32aa8855ca308f15ed8205911e60aae14f3014481d94b281195fb43086a3a352d19d60cf303430342d4e8452011c441249124c04b028f3065243ae2caf5650a337319cda2758677684511a09a391d0e488e4a46cf01b400da40704071f839780df406f6039a014f909bc09eb427a21898135e33d9196f0bae4329241c067f405e842688312c65b484f646cf01be91bb606f20382038fc1cbc06d0026d214f91cce04c859ec82818196e8c8f0c9d0bae432922ef867ce053e43822382d1b3c06d2070981c481cb40e66039801580673a0c96065ba31d83274cf851b3c0e1303890cf310ac0ce761bf60dff071f8397867b216f244c5831ec283419490b800a3e0663817511d6c864e42e20236c0c82091342d0a4188683c19491bd60df3073301378196e84f4451f026481d6c842a446d8cc95233e8524033c0341845742eb90ca4846246d9a1b691b6c8db746cf01b400da40da7070981c481c8e0e5a073301ce00e100711039801c1820e0053e59bd22ef80ac0339d065ba3258198e193a172e06260b050bae4759a291c132e042a422a0cd1c08c48db3436d236d91b6e8d9e036801b481b4e0ddf03890391c1ccc0738038401c441bce07300383041c00a7cb37a45df02f48134e32fc09b50bae4329217a10aa411a6065ba2e5c8ea41759175c86524523014d066620eb344cb810a908a8333f08380cd1c08c48db3436d236d91b3c06d003690377c0e040e1303890395c1bce073018a58294d09b48656033607c9d0c9c856042fa0190117d604fe0a8a2523819d605de46a3abc382250c9ed0a380c331992818b92a2884ec487706524723a1c911b3c06d006d9838fc1c0c0e2602312294d172e0cda11dc05d48329214a066408e474725236780da40dfb039a032dd664a1f771d6d08db05198467d0cf00d0f27090bae4329241c065b084511977a2ef817a4330b46cf039681ccc0c96065ba170018ec0c360665a19391cdc86d01cbf05d64379037ec1cbc32fc026d2141013240eb6446d8be10122685de4683a191109dc1759175c898b02fa03ad90c9c88db03208be10122685de4683a266d09dc2eb90ca485e842688312c65b48d9e06ed81bc81bf604da42642282d0c780cb74733a39a90da00da7037d037b906f437ac1be6837a175c86524231236cd0db48d9e0368037ac1be60e66038401c441cdc0cb742e00cb040bd0855202688312c0af089ea430e04de88e6830d82bc416104b0aac8a175cb2850463236cd0db48db646dba36780da006d206d38377c1bd60df3038101c481c8e0e5a073301bb81bce07300383041c038c097b3594e2c52d09a2052802f4232580be8193a175c8652429f2ca4d0988052002f4232dd180e4326175c84de1945017a1134e85f404f5a19390c4c325a175c8bbe060301321140c193a114e08b602152265c759c33e919f68ceb06770341c1a1ca742089411e146758341c1a34069406a388a650914a9d0446b8236c14b60d0f4a14019e0a33c1005175cb251440d817881e1caac1555102b7c5c54051209f021bc91bcc8de746cf01b400da40dcb038401c441b6c072102a90231957d0406a0800b1bc156081f291f26aaa215728c23c102c884604798144991b419492d9a22eb046325cc51b668d9e06e5838780e240ade0b6f832dd0a420cca252d065243d32c65463e29611443d81b391b3e86d1436a236780da006d206d5036bc1b6606f20382036f80de00e060713037381c3e073407258120415bc107018f903cb9132e32030876a11891264049e04538c424285005d444a5017080a7c8cb7466d051a915fc91eb455388724687422e863fe053e44a3932685d72c52c09b4b1f40453224ed098805cc02f4216050c002bfe126404a4629908b661870bae4b64018680c5c861e18efa22d861a808c6456f036cd1b3c0e1303890391c0b009c604603856087972c71d1b3c0db304632231d08b431ce46cfa4c210da004a404a3838180ba8940f45cb8a538200a20ad2b1e041e049da5ecd27a8373a0d9c0e4709f285ecd1e7c84be05198236c5f0810a242a52b3a820022b7c632607ca557282059108c05120200ac4d4632a31a11567a8bac1b6686da46dba36780da00da7036701b781b96070206e981c1862b220ae175c9611443d81b390da286d446cf01b481b540db3070781c4189ec38fd2c245b0e08028bae43292aa885c542acf4b6688bac1b6686da46db236dd1b3c06d003690369c0d9c06de06e5837ac1be60702070981c481c8e073806e981c440e60070602890c5701056968518aca22d862be8534052785e21127685c00991a1080248a8662061b018700bd084de16c8a41c181f4c51111fe85cc238f040044230c50840b41005102e089e02408c5110a68314e049da5e150b9805c00ba9093202e084f00529c2eb9134e86010603843240b0485cc14a7053e589f922a8a5e2ab9429863d3e0b8204a226470dce0725841c047c0ad240876aafa10be4154a116c312f0b6e25b200da406d1566f1611443d8b95173cc10010804041617bf01f381e1c0ec707bd0c2240f948f93446d0aa88152c308f17c2027dc0a240401588221168116408b60415a3cb90da286d206e7024ed093c144343d3233ac08f40d071227065245cb832dd0a420a530a7d0401586a02b78619c0f2e586621759189e1611443981b391b3e86d1436a236780da006d206d501bc81cbc070a071301ca80e680e4b08380c3940b008aff430f02e5d848c1759175c865242b022fac180e060003010177909b485814327230bc097c0b9706378431cb59c38791c3e8d9e0369036cc0da2592e0802b0c30b64023191b668d9e036701c481c8e0e531531082b8b08a21cc1b3e86d1436801b480df4070a071301bd80c3427760317218780b0089ea4268856084fb81448476e907047252392d0da40daa082321b50b08c2998275c8d8e4364233ac0cf00d07068f833bd40a429e8200ca61408c504300ad90b930bef2aa3872385e88329232cc110ca0460d0c0d0a0348047ad40a418b94198313a0d828d864675819e00d0c0d0a53a10652456f8bfe90ce8307045b902dcc0e980ecf078b01f041f6e0fba07cb2175116d40e3f4390a36780da406ce0723838685072221952350401582ca2098104e088f0224012700ea00ea703a42c19013ee118a1b668db646dba36780da40da70723839980e60072202891478981a03d7c1f3407ce078703b1c1ef409f7181ca2d7c0f9488da15510be100a24303d4b08a1b391b3c0db3071f8c0fd48be88ba5cf3055242f90aef97d70f2e8603064e8200abeb81e5ca5552db92990549201b482c2205123e8b0bae432922da86008302945e5832d81dae09f70443014494dcc100560328414049b01db813ee08860289018383e8a952f056d21b481b6c10f742ba214083292c041145c0a2f03c201ee813ee29da02891f429806222180a2409f75023292411288c0218034255c49dca7640a24543a50722219531f040145d722a18150e076203d703e2c1f1e295e5321045022190eaa07c903eec0fc80f77076f83f2c13ee2fb85551019450ca48fff046d0be101f3c8f2712118221853408b5e07d9abf5445328d074685233ac0cf00d8e06ad036185fac0cb7432e032ad2dbaa5460a50bf5208f43d5e08028bae444305b710da406d10725020ad2c0084580268036cd0db48d9e0368037ac1be606f8027a213d909bc8c4a10d5211440bd08a6f061b8131027543c9c11b42aa217c203e790f38888614d022d781f66865157ce0245928d48d07434223429146e08960675833b80cf00d8e034501a8009408a6745bd11a082eb219451ffe0a570258847ad28868d0e46892430919d60cee067b01ab00d8206cc06c982c2d188c062e430c030cc0bbca5de19570d6f46b9233ac0cf00d070687928182b08aa8813ee2f4f4537019d00ce40ce7174023ddc0802865247c90bda5111e0448049d01d401d4e0462530a0cb783f203eec1dbe0401432923c9c1f962e31465ba39991cce87344735a36780da006d206d5036cc1bae06d10374020ad1164085602312114099242eb90ca4af2d45e502f2c0c280c2a032d032d80ea00ed717a10ba047d342b7c11b40a9216f68b0580f348916445b0342d19e60d4b02b422a9c0b0087124713236780da00db306cf85845567c10055e1488270447811201126049c049d03a9c08c48db3436d236dd1b3c06d006d381c481ccc0708038881c885e2caf151d552e811d270adf03292574916cc2ded03a025b7c196e85c00577ab9982bb4bbe55df48adf582d06ce4368a36780da40db306e901c401c7e0dce039a29e282df2e7e9128841c11dbcba0560b4b9645d8aaef517408eca82eb22b7c1dbe88da054905045572e09164759a341d0d088d0a4685a22d819d60cee033c033cc0d0206860349034ac1a8c0d5b06b7835fc1b1c067c069501ac01ad60d8a06c30352c08ac05685765011891b6e8da703910aa8c57d41d9a0bac844a020e2ad8109844fe2080286525758a2dc816e605ba078b01f040ba88e3f4391236781b4e06ce0389036dc105688b20463210b057fc19495d0c8a2f028c01e100f5c07ba1743a2b7c5c888401446d0ae5c122c8f2b4683a22d819d60d6f174c020ad0d9c8d9e0382014492ffc10055d108db346dba36781b4e06ce06d701b781be60e470391013d15546085715a80f66843988c6974087b1973f8ba040f1007d403df2ab78585280794f30faa856fac1b85b302ead5ccaa3c2175695d952cf0652436721b451b3c06d206d9837380dec07340231294b008a004de049da8cad0b9806262eeb04f4422884de861b05528b090e3f85d5a49ed1c7e872246cf0369c1b960db704632231d115e47ce08008584114b896142c342b4e08028e3f5727a367810ac42be1c7e872246cf0369c1b960db702312114012768a4f24552b160b710b1e046d02a482822891645850341d0d088ceb067703e481eee0faa479383f2c1ab606b017150acb1567c19490ce80672067383c9c1f96167a196f2dd4079383f2c53ceb8920e6886d24b532dec03ce2b7b45bb40fb357020b3ad11b608730b08a3d190d9c8d9f4368aa491143e0d9e036801b48172612e306d981c401c7e0dd707130b6090ba8abe802e00a7b50a68784a0ca484b00258842cd108c0b930971858450d9c8d9f4368aa4915b048d9e036801b4812640e3f06eb838980e6805d442e029ef960b2b9796ed03ecd0ca49611436721b451b3c06d206d9838fc0dec073412960586509bc05c102e005795195c16702c2286ce5492236781c6c16e20800840142eb22eb90ce804d40289021ec10e62c1b165e8b5a155ca147f040b223cc155c048a4683a34291a16a2974675819e019e60584067d01a040d0c06b2035b01a801b0c0d4b02b422a2c0a9005de56b70b5e5094c2d820b08a25dc0978097a03c901df9116c2d91049da372d0dcca9d546cf01b400de406fa026d227a909e88c9b030f018980a68062e430b124f82280170408c48db3436d236dd1b3c06d006d3837cc0e22072204f524de50af817520d9c86d146cf01b481b660710071f8373857d024ee092485d64328a3ffc093088ae021522fd80b428b92466992ad8249251a9214409260317230cc8f0c10050ca2ad130415a1b390da286d446cf01b481b540db3071f839781b9c06f6039a0392c58a02a5616912236c11ae2c4e5693818580f30ad3c02452341d0d088d0a4675833b80cf0069206c701a001a360d2a06cb036181134062e4a37ac668200212495a5888ee0429012610d0c8d0f4675819e01a8e06c106b9015a10c5c8548214504004249242cd102c84a829612c4e445b0118908a00aea252d09165675834290f30867804df83618589c84de030b022d80c5c8462430f01141195c1005175c8977025e025e812f607920789a2d7c5320a95903690379c1bfc0e2b07198136916362cf603bf2aa8d116c0722427a2369c0a680db70b02a11402314b3ad11a608db166423bfd172c05ca028324ee5192e051e465f040042eb224591a0e868446852342d19d60cee033c033cc19d40d5b06b781ac01b0c0d4b040b22c68599e05de4851026680c5c9a270b412109808a847860800854802b428d6d109e0853031c168284698236c1dfe8506464b816a10f02847605238545124ca122a08028bae43292295c14b604b00258847ad2166868646872343d0d108d124675833b80cf00cf3067b033fc1a0e0d1a034a0351c1abe0d6a036501a581a740d6606b701b301a6406ae06b90349c1b26089a15910b10111a608db04838a80809f82c6644bb812f012f6079202f203c4d1dfe8b5f05c98aa8d532095d914b3038fd0da40d9e06f3837f81c2c0e2b0719839980e7004da49dca141916360534051f01478192e05a8465ba588d1276895608da818780f02877e44cb9b8a8200a20ad0d9c86d1436a236780da40daa06d98383c0e200e3f072f037381c962c50162721858139489cb44ddab1344c343ec916be5f7220e08f820bac865145e9018600aa4125e04e5aafa019568bda049da198516ec4a5608008fff08cf88a65163405c80a618214808500568456921520585209bb03c081005105686ce436a236781b540e5e0725ac28885112808328a88e813948cab4cdaa314c0cd48c6f0320832790c9c8b5f07d9107082002100811b40a921605212c423d686864687a33ac0cf00d0706a38357c1ad40cef03572bca848b25045572e0d074342234291a1685840675833b80cf00cf3034081a180d240d2b06a30356c1ade0d7f06c7019f01a5406b006b5836281b0c0d4b022b015a156c085d642ab0af8c2ef411400b821379423122be82ea412490ca284c20aee218600838862e444b2b63820022059578488f30258047ad0d0c8d0e4687a33ac19dc067806a3835981adc119f55912a028328a3ffc11b40a920489a5148163451260a9015a20800849255d182459091488d715d5088b5102c90b34675819e909500d1f069f01b0419ec0a6744d5a1ae809c4051c04bf8904831741001092484280477026a9093093d61a3f040042eb2341d1a168ceb0679833a81ade0691040b226ad28d826aa08008402046d02a482822891649478341d0d088d0a4685a33ac19dc0678067981a040d240d2b06a30356c1ade0d8e069501ac01ad60d8a06c30352c56f215a20cc0165a092485d64328a3ffc56d40ab3458d0ad8117e40b2b42ca222ad0c5c8cba04930b7b82eb2155828d485de451b82258098440220cd00cd209cc04988249217590ca28ab3458d02ebc17e40bf70595a16510c5c8cba0b23a18e9127e04c12067040142eb22eb9082c08da0549020ad122c84580685a33cc1a96056842ab0177917a405e844d307d7d189604f64527848086399e4a83688379c1c9417b348380987c26e417040b80093b465ba293c23a811b524550db646dba1b481b4e0e370391066fd0b70859c1311161982c202aac569417590ca286100308830980f1c07e202ec02ec809f0ac320ca488b605c9817510b8205c0049da32dd149e5b965248584655988cde0296014b814cc0fc75571214482c2286ce5411a367816be0db307d72ab9455e688da048b21a1119dc0d2a0200227291066271e080088164479812291a0e86844675833b829080d2a0799a22d808c4844a13950cea556e0cef94fb0c5e8b640ab3d1b668d9e03670391d56c433ac0cf00d070687a9d08289041c02f6684dc4ba6226484c3e06944aff8f338463a231911645a16080084924317288d80d828d864675819e019d40686068511f8955da2c284c02a7e14533014c511b41f480f1007d41551010051f548674154aa372d1b9c8d9e0369036bc1b6606f20368839282c2208c74ac785df0114c841e028917b385af907f82002124914cc13ae46c721b211b268ceb033c033d81a0e0cef068911f88200a3ea954e68817020b013e010f60512154482319118e889b20350db346db236780da406ce07238379c3e8a907009f285ecd16be04dc479fa3e7d4c3e08db05198a86042d6119f48ea8a678200a3ea954a886d203688379c1c94082b4b0884c9d1b668d9e070f01c481ca60ade045901005189e0512083805ecd09b8a61f0269010c04c40858045cb8c4e832922d7cb1bc36c81b6c0e0b0390826fc09f02a4208232231d118c8b5f045323e7d093c2a1811c4051a8116c3cbe0a241611436a236a81c96107011dba2d7c1f3eaa180a3f82bc8546808a621db0400424921278288c946a0683a34291e5e8ceb033c022d80d020686035001189093084a404a3817510a7c85c4052304e6114ce8f4e422b2213814666e1e080084b00258847ad0d0c8d0e4687a33ac19dc067805790341c1a8e0d5f06b5035981adc0cef0a2908a6511b408164557089c90b2215a20ca48b7205b983c581f769611433a01b39219617520d828d864675819e019d40686068525d1865ba294821da845a057382579168e2bfe4b98122a53c6584615be0b0a12a1a7e1938e06d182ea2173012768450023124c8d15f4059826f308861ebf08861e1d040145d7212f0984c1ba12bb28daa07359006858787d188f5a22586c3296f8329237380e42107a45b902dcc2e9422d8ac14a6f12de0160054ca976f82bf02299107c2b5a08028bae456d289842b6458012c8897952325060e0da0a9b5822802278805410050da20de7070d013710ad88ada42181e608463210b8415c194953408b7205b98a68c52fe8ba6453ba991853d829d85322174a533a8a7614c2907a94cd0bae84b7014442484a641531e86d2060b8306c974417045d5c1c840e6810062ba528320e430734530d292f5492040191ccc873446cf01b481c2e0e4a52351006520d0dcb549b0dce832921e101e2c079239b7065245b902dcc1e2c0fb707dd01f41174e858a071fa1c851b3c06d203670391c1c34a4760c62a9600ca306ce4368a36780da40e3f06e7107e883e0baa8389238991b3c06d0071f8399cae94a54490e45fc8c6c41b481c34060e0ad50bab42e097da86f9a1be91b3c06d0071f81b981cce90761c7e2eaa0bac86304318a30f8a15c1759528c05de42fb0236c18be91c9122d0d6f46b921ae919d60678067b0341c1a1e067a4bdb0efa45b58f9e853b829e8200c8e66439a236780da40e1750610dce0390889605d5c3869129c162844a22906549201b481c34a46a0b7c23894ae106524673019c465bc1b45254e86d206e701cd044f843de0a208c12175ca82f0f1a01005175c8ada42b622a68153622780bd106d14953a1b480b980dce1413a732c49dc1b45254e86d205cb817314124a3b87bdc37380e420734120e10f7947c210c851f291eb4343233ac1a8e08860a7d87bc82208eeb84fb8a3bd23d6868646758354847dc8b760589999c94708eeb84fba8e68328a35491aa68ceb0677036380d84434a51a20eeb42208a3850b6c1f22080287c851f4295e43e8222f203690124109228db6071d81c8437ae1c0c3f37058c11a021b5941d81ef1516693ae43e4236391b1e8d934675833b819ec0d4706a9035981a240b5b024922b39159e8c0a062b810c815cc8572449f82dd809308b130b668a2611dbc124916b607c8544a210c82c228acf436721b451a8e86a446cf01b4819d60cee071f837380d0c06b206a981ac050b227ee424c22dd8162623ff42ea22d7c0b88285a1efd2857058985b342d90288e0d048f7e9434012490ca2861a0318a317d181404dc44c90a1c819568d8e46c7a364d19d60cee067b035481abe0d66068908fb950b20b76024c2175108f005c4167d06514667033480cd0059e435a23d2919ec0a1b034f170d8249219450d8286c24675833b80d0c06b206c701ac01956a859024c211e0a34411e059f4235c0b7816520924865151d8a2d7c1efca82d45bb835491aa686aa4675833b80cf006860359034fc0d4806b10567a2c9d0b28865e04870121011ae0a67459f2254c24c41630484e1f22445c1006122c939f0915058814118a0bc504c86d2070d09218af4ca0ac200c323c2f4430c816ee15ca0878044010570ceb1afd061a18bf13bf0ca507210961a81f86e723fb8368a4a9d0da40b9711ab912884b7053a113bc38fd0e428d9e03690372c1b8e98560da40dce4c05221804d52a0344d5c3f2d2fb89b420e61058c484d040042452245908500836102d17f51277040042eb29fe914fe054003d602b4d1a8e8ceb06c704eb809f0061a25cf27f643c127f788cc0d07827c13dc87ff89f840ed007b44c2d06d10b08a55b9346a2d99308c15191f74486c360c906d0d9c86d146cf01b481c7e0dce47ff0b77031c0661829704d0c9d7412490ca284d4138ba289c0a280a2a0515814581d0e0eba03af03c1c1eb40f6703db03dc812560ca704b7827dc09f0274e07bb219d00a2427744b08a21ec0d9c86d146d321b514b9c0d9e03690369c1b540e0f071f837380dec0e1f039a037e80e2c0e4b02a30154415bc0b1b083802b4d1f9e8fd746a3a3fe819d60ff7035301ad81fe60fef03fb02bc80ca48fff02b702e48162623ff43f423f490fe80fe603f883f7c4eec07e647ed23f6d0fdc0fde47e721fc113f487f247f3a3fa91fd60fee47e9a1fe11fe407fa47fb01ff11fac8ffb45cb817400ffc8cb743f523ff80c780b1f0fd909be538d04de93a4a96311a8e8d4a46a5a33ac0cf00cf30675036181a16130b4298029980914a759079521001162608b60a0882319102c8db6447981b484c8e1eca08008d4746a5a33ac19e60cea06958342c091492c80a088816821903dd90ce8051213a4099383ba4479d10ce086b0675219d90cf48ceb0677033d80d280d47036081a080d2c0d3a036001b180d74130b429809ca52516899202a302b3924c48c2f058985b20136684be138f054602eb22b394e3c05de4a7b830bc18bc8c4742aa0322938dc155834121eca2788401a14243d1e162608b64c2125ce2c230400424929b3108c808ca0465823381cec0eaf075d81d801d9c076a076d09b49120c229a04b7827dc09f005d6514ea95b808641b6f45d782f48185e0a8e0bfe018c5159c86c14361233ac19dc06a606b78354c0d600ede4328a1949189e0674028908b6916be0ecb42ca28b544d308b7605bb81d69089409bf0655a2c4c45d608c7433301b69196e86d0051f039481cdc0c3b27cd0eab44b70144413ee044113270ede9360261692b7018c50d828ceb0353015184d0c056e020022b394d4c798e0800a646429904eb94af00d8e46c7a1b211b2491e70675833b80cf00cf306a3835480d820d5706b901aa04d48056e030d0151815cc8ace44170212d30dc10010bac981b02ef22aa8187e0ace462f22a3c0ae0261b4423a44282eb215500aac056e123b85de86cf01b481b4e06ce06e3836dcace42d991dac2c4c269897950b0f0231908b45ae6080085d64328a13e00c34256e11cb22b390d8286c2442582aa819d60cee130da5ff00d0c0d160349035181ab60d6f06c58365c1a54082f0417010600bbc902a32df0652465903f2d0ce805b60bee239791cbe87304399236780da006d206d501b381b960dba071d0382c0e420dca0deb812453e3e9dc1025088eb833a016d847d09f41117907e404bf8969e16be7d16080085d64328a98740a8c04f8030d095b80c628ace4360a1b0910960ceb06770986d0d0c0d160349035180d4c0d5b06b78362c1b1c0d970695020bc105c041808150798d1956856e4555065b82ef42dd81634165225382bfe0802a35d175d11e7427c25788200221bd29a0205a130e044e09d104f84b8d0b67487b12be1b67100652d587348977961183672367d0da28d9e036801b481b660e2606e70387c08c48ade044f85b7d18cc1c851ffc15184b482b4e0ca48a2e0517853e832922dc816e6074c078b01f041f6e0fba05d3a38fd0e428d9e036901b382c227d160914a5da122d040142482124537ae8fb6117e91103e8b05d64328a31cc18e405de4655a30fc171406420cd50efa4220a56182002124911ac046c243104410f43891f91f427e4045e496a24b90122a0c9005ca169d06d149e2259282002124911e647ee23f2205a0800a59a0925040042eb295e04b6a93ae46c721b2119d6067806a3835c815a68ad2454702a3c0bbc8aaf102d256e4b1906524517028bc1ecc8f77429f22e4c16be0b132c0306d21175a1b44b08c7d040da40e3b0390a5988200212491a8e8d4b4675833cc19d40686068581229122c9411243304014ae8095e442d204904deba27a836721b511b3c0daa072f0392d2b841518569c39781c9694b64b0c9ee84617195a88f3a57d86a3a352930448ceb033c035bc1b1c0d862fe504004569a2b4915264e3a0b6c7a1e32b48c320328a33bd3f3898d8433c030f8ccf42d9820e08fc20bac865146a3a352930448ceb033c035bc1b1c0d860318a30bc18645ffa42d287ea1554416e1b3c0daa03790392cbd9c10050da20de70725020ad130e5ece0da406d106f383928105690702b0904015295a14a00a7c8a3f049da22cc0b98095e445fa8c78139c46de0800849247ff81018101c080f022202228111604460447024bc0e740e7b074303a2c1d2e0e9a474f01d48100c04f84a4b107047e5045148bf0652465ba58410a400a4f11c2093b826a025bc490424ff466f019c00a58052e09d721d511b1c8d8f4289033ac19dc069406a901a5813ee0b13121383a3d2d9025030463a2319116c08b2073fa5a142e168e92462904358944436cd1b3c0e470ceb09c6924e8927d16ac24f90747a2da83aa49278487819a145af81d2945d60b130b6405b34497c86c143612361919d60cee033c035bc1a360d2a06a98352849ac24d9486b03a49488004e44b6b812f81cfe97b349ea16dc84e5213911466261a0bac8616030c017790aac18c9056723a49151624ca073fa9100b6bc1949116c24b54463218980db48cb74368017000e2205d442be0aeb8318a18c10c2c061e125a839fd0c30141e21451c4a2b270bae445b023191b6686da4e25036780da00deb06f98391c1cdc061a026f03a4913d689ea429a013442f1085e8463b1246924a214483aa427cc1cfea4400b6ba8b9c19d620f1436081860318c27dc4878075444fba3b1853b829e8200c8e66439a236780da40e170af4a1620175ca2bf460d82fa856d410c848ec1611436721b451b3c06d2071f837380e68100647ff0c2f15cd0b56123424eb90ea88d8e436422da816be0ceb033c03a3d0e948d4706b913fc83aa219d013ee245e43aa22da81d1e8548030c1292845b046283aa214480bac8b6a05af83a3d0e94a42e521b818580c608b130b08a1b511b540e4b0838091180bbc8d6f46758351c15a68546488705d645f90632447c03a4a187e0aaa0af5051c111d230ccae248ba8248c8bac803433ac0d28272a19d60d8e275d05d64360a361919d6067806b7835280bbc855615a505d64318a4b9d0d828556234506d20368a41b85b5088c02a5e225420890401439a256a90da4043e021d126785d5a89f05d54100510e4087a10570ad24569a245909148837042908168249217590ca285de461f02fcc13548d1f4348233ac0cf00d8e0350032ad0a280a2a14cf063143182186085142c4c17548b9702e608d5c49dc2e4c17548e3f4390a36780da40e6603980327d47d81942193ea3e60ca1061a0ae5047044f50bae4329219201924883e0da215d03e8b0bae4329231e818ee05e846478cb783292584510e606ce46cfa1b4529968d9e036801b4816be0db30388038fc0e140e2606e701cd04784093b4876a173008b405d451dea170015ce0cb7457fa18902b04170408a005d44577a2be8231417510b82093b4876a116815ce16062996161108239f4591d8a58451626532e3e8a86d22093040042492203c1114044603a701d441d24861a04e521a511a548ceb0677035bc0d8413f70c63049246b7a35c919d60678069f0343c23d64ab20c62863046191e4682c60f7a85f705de88f1142a832927d040a7c8521065ba399945e01cd221982eae0d749428467b019e88f3c1005113e8d9218de063c077f2236c280c19a946f692651b2f04004249219a90d988d9a46cda33b80cf00cf6033b034380d300d3b03460126111de04aa450b2243d45bc884e027e211b040b47941117e89872bc306514310819a008ac12aa09a004d144150b2b448b2574c358423bc245457283294194926e81714065ba17080a420bab429f238fd0e448d9e06d381c081b6e137514a706864687a33ac0cf00d1f0677835c918bc5e549a6436ec0df80dfe118e227ec0c7c04740a090652449da23ad0dd08daa0735832dd18ee0b7e166d230c12770c4f06f38393c9c2c37381bec093b4527822cc4f5c39790e648d9e06d501b381b960dca386320dd200d1c4a022708bf837e037f880f4712845fc5841149e24ee0baca21804d525fb1080089aa49782237834328b9519d60c2f2b97065246e5a1ba11b3c0daa072f039ac42aa327a3b821246190e3ece0b98045a097fa41dc08f804914200a2c4c175492a70391220ad1b4e083b06db8460827e22de86e5a37391b3c06d20379039791744554849dc2c4cb3d45f4408e024ee1c9479fa20d092842daf05d643432343d19d606780360835c8bfa42928509c367872f4284d2c68673245b009f736df0bd2114702c4d16a431cc595c8ac4459886d206f3839280e6009f70f3f0ede86e701c840e6810f745d522dd844f807644617815280b288d5f49e486b08200a2eb90da20de7070d039280bd09562460b815b115760c070415a10844dbc1005086422a90763211000878082b4a740ede914ea57410da292a74369037380e6810f7513e015200ec8a24425290eab514ca8a5d0a60897609108a5f12270d0746852342d19d606780679835bc1b0c0d4b3cdd0b071143222181d8c8b0a03b22576444ec584645000ec6513ea1b481c3422531dbd0b0a03b2227dccdfc27dcddd4891c329485a50e7424ed08f820ae157620ae44b289b60da29153036904c2849dc19451ffe05a0459f2333c5c9454ec2a5e22534248a12410da40dce0390843dd175489460256093b82ae02ae80bd08a9e10570a6609d72363924ca5c3244ac1006175485c125890877043f882b8369039280e6088920ca48e474725236780da40e3f06e701cd021ee8baa42e08170021f024ee275c8ede46c72289819d60d5f02ca22cad16ec0c6f221d0c33139505e8454f1ada84c988168328a32a80e9c0ed3097a24f548f5c100529d0043a4451040046750205911b4097e2c8b043e10570ceb0683847a0a2342eb944321bb94328215b115b4860205f385e8846d833ac1a0e244a28e62eba0800886604350816820021ae928fe8cf60433021a8a48c17a118ec32de1e7c87a6446d96fd8e4785e885d72262813161f5e0bd117da089421b480da20dc70248a5fa043eca1fb4ac497c18f22893b90d2887c9160e21b32251053e4ab99608849da5de46e5c3b781eec0fca079301f2043b2a1d610ef824ed1b968dce46cf01b481b6606e203688124509208b132b3508fa05cb0124125fe86e246cf21c7909a013e0e66417f02ef46de443a28dc7436902c4c89444198200c10901094285a162e11284c07a4d31232471be19dc0cfb08550dcb06eb024ed175c88fa05cb012413c0686e246cf038a80e300e5a058d82d3d0c040af6085a8c9382c606ee92698980f436901b441b8e159a4bb9836cd2ae644ca175c8de70725057a541805b460b101128436901b441b8e0e12070d039280e5c0491424828660431c85da080284720be8820ad1276885f06e5a2b591b3c0b332dd504014d3485764127684ac04ab811f02ae68baa4415a38fd0e40883b0210046501b3c06d00ab382b590c94071105772469815ee588e08029c7b0200a2eb91056885f421f0a4f02e6014f9174e9bcd0ca50f4e45238f2f84992154825102528128e8586175c85ee05f309ba826088168248a37191b8e86d003690374c0e4215c21297065244a50148426ca2e9e0c7832de0ca4a1394251025280a42049143712371d0dc88dca46cf01b481b4e0daa0723839980e4206f40399084fc65bc2c58463c84f01ffe1e7e0fc30b97174f1198142d17b7175d1f965049883e8419aa13207d9a2d5c7cf484a5128c049143712371d1b3c06d207330382d091416203c3e0bab429f238fd1b3c0e664243053e4200a83ec09228490446f0237c128c04700fbb2217c10b40bae50860162021ee86d20709038680ad88ad645ef8aa682c5043dd175686d2071fa1c811c240e1a072501cb01b3c06d006f5837cc0e04071207371e5b82c41e27906e883d841dc14fa116c22fe1c16a0bd4369023781b8e12460ca28cab494415ef9074a82fd11bc04914f37a0cd832923ffc196ea0d8446f012451b8e86d2039087e103f0c27bc799413784f543999376c8d9e047d81b88248419494196049043712371d1b3c06d2073301c84196e9f8407ff87e185f590488200a3ffc11f6082b4367236780dc40e3f0248a251827961f8609a241420ca4866c4175040143822413c705c10050ca4a0ac024821b891b8e8d9e036901b380e300e0b0415a14f919b64a3208028fff047d820ad0d9c9b7906cf082790dc40e3f05a501245128c0ba70fc3040143292819d1b3c06e20382012410a7c88fb066d881f0415c1005175c86524fca07e543f3a2053502e081b840ea865603240327d193c8bde02f4277e80bfc053e466d881f0105688fb340f0d9f46d326de40da00da7071901c589e642eb93f2ea060064fa327917bc1c2e0bd10401472f21cc91b3c0daa036703728825c10050d9c0e2a038c020ad163608fb16a50bae464907b34400617a21c8e8e4a4725a36780da40daa0371037380da870c608028bae47ff81f593fd01f975007a2ef8406c8e5e472fa1cc50e648d9e03680369c1b5406ce03840386c1b94082b4248a124110be047005ab83e5d0c147b96175c8fff0fc8a7e4c16ae0f9743050327d17fe06020603080911b8c86e443680369c0e100e1b3dcb0401424827dd910b420100f3f27d790de48dea46d3836781b540e3e070f01c480e1c0b9f02b62161815bc2c1a2752391e175c8fff10008800c0bd0872443680396c192c0b57064fa18387cbc31d83eb0327a08028bae47ff839791cbe87314f66836780da00da70e0286ff81c8e0e6e070d81241105685e848e68217c18ec0ccb45ab817b815ae3e5e08028bae432923ffc0cac1fc9472f21cc10e62873246cf01b481b4e0daa03670391c1c1606f406e5020ad0a7c8490442f0217c0cd80cda05ab83e5d3d8805e8430604dc8fd101005175c865247ff87e9c09228490446f811c016ae0f974fd8a1830193e8650433602f9c0a7c9f764705a217c0da40e1a15af0bae4329217a11c8e8d9e0382039580a7c864003360c9e83292371d380a86d20336111c87ff8323c193e860a05ab8f9784a31e888a7905d68200a20ad374e7cf216ae1eca3f067e2a3e8679da11bc7a2216267d3218ee063e3f1510f0175d06ce436a236781b5406f2072f1f37832927afd196e8470073326810248c17089e5c194911be04914371237191b3c06d006fb839980dfc09fb065ba18f0505c10051056926e090504924328a1a181a8c06b206c70365c09308cab4292017180cd485a143108ab28328a2b392f288d474c11219a0950c2afcad7410051b4c06f40415a134826e41284f4c47b3421740ccb49e981cd91cdc8d9e03680372c1cb40dc60f6784918f0f814f93c4e049144a3043dd0da40de707251ee68f9b014f90e088e0b46cf01b481c8e7b9e0d9c86d446cf036a80de40e4b3cfd04014f442237811be09460238012843e488e474725a36781b540db3037101b50f8ac194919b60cda0b0506524f62a19583dbc9f033e270401472f21cc10e648d9e0369036a80d9c0db606e5020ad22f422fe20e00c9f472f21cc50e648d9e06d3836a80d9c06de06e581bd01b9404904def8783826e41005175c8c9205ff87bdc105686ce46cfa36780da006e206df1e2b8f73a1b480dec0df6070387bb0092086e446e52369c1b547a020802885a0f15226fc26f47b88328c379c0e6079fa0ad88ad742c30aa68677a63610cf00621333d0bae42f4231d83d409ecd085d0332d27a607364737236780da00dcb072d0371809209bdf192d0401472f21cc91b3c0daa0367039681b947a2a3d6a7afe0c140c9f4302239791b3c1c9a175c8652465ba7a5d1ccc873445df036780da40e562ae9040145d7219490cd81ea045df0785d0da40db6045fa7a8c0920885a0415a1b391b3c0e56072f171786e5279e11b541cca08029afa4e0286ff80da404904415a36d810b422fe08028652465ba39991cce873446cf01b400da406e2072d81b4435f484904d910c968248a1b890dc88dca46cf0369c1b540e47037a01cc8175c90700cf68327d09b88c060bd10652433610b18f2e812451b8e86d20705814f91e4c79b61626789e333618c61ffe0ede07bb03f280fc287c80f13a2c1c09f0058839990631457324a4036142a6c415c1148170c252e1ffe1e510fc30bae432922b590ad89e3b45ef82a9909bc89be429419548589979586db037c81c1608bf4274213c429f42f6d0a0486bc46798d378c02865183292372d0dd08d9e06d5038fc1cd60baa45d5a2e5c88ec2eb915ac856c45ef817a121920bfa3c550c1b258b0652437101c701c7e0e5e0248a2e9d3c32327a090412420802885e04f50a53832921b891b8e907746cf01b4819b60e662b930e0b470721b481b540dc7072317b28663016685c3c371c0e5807300248a779864f419491c1607342c150c722db10401442f048285bd0661832923ffc0c8205110de6077910cb41de51f7d04904371236781b960e2a038c024ed16360b960b5104014382238291c168d9e036801b480d9c0dcb072b8371c0e600491424823279385a082b423e024ed11be04700c810b132f611d894ec603ffc37d81ddb43ed219d07ddc1241340a16a21ffe1dd743c6219d0793c17590ca29da60edfa19d0200c8e66439a239ad1b3c06d206d501b880da206e80248a124137be0fb347aba6ef00c8874c62b1208df12770fff03f0a19491ffe0ce60338832dd1ccc87344735a36780da40daa037101b440dd00491424826f7c0fac9d70432207a88200a5ecd20e05fae0bac865147ff875750bac8651433a0401916d605d103aa03e793ab0840042eb217e00bf41c590c1102b39102c8546042304b447d542c3c0da45b721ffe07e0433a0fcb82eb22eb90ca2865247ff875ad179c0cb203f0275b839a69d7c0bee0fcb872f21cc91b3c0daa03670372c1b940491424826f7c1f6486441ead05d64eac065185b5816d833421f3a1ffe1d304e9a075891cf6078c45b5816d8333a3c3a0bac865147ff86fb03a6c0e9a03f0a2db81f2e9d5202ef26fdd1ade9bbc067585730655c1001080285d645d723ffc17d605f802fd0716430440ace440b21518108c07d1458785a14118e8db346db236780da406ce07238379c105685e8426317b385b5816d8e6643ffc0fb485b61f771c331957065247ff8749116e40b73078b01f69174e8721436901cc038683eee08028bae4328a3ffc39b284bc03c6210400f029bbc0793a32ad0cb81d12024821b911b4e06f427c105d64329273cc1e1c9cfb02ef26e411ade859c067581b040c60861e09f021bc91b3c06de073301ce009048cb744ab812b0337417590bf005fa0c1102b3921d48b1702a3078882b08739c39d686440789a23e8127697071b971b904df381e210b14543a12641cdd0dc82167037ce048243c4236fd0b82058a221b06440dcc8f13865ba5c1c73343ffc38ee07e142eb21945399005de46b7a33ac0d820631431823338e64c66847cf417080b1043de2438194608028bae4328a194917d619a107aba32180c880cab47cf23ecd0cb81ca1447d023ec391c1bb60248a32dd0dc48dc646e3a17281b3c06d0036901b381b960e47036b01c841056893b42f422e9d098c0a9e025204228200a2eb90ca48490437121b911b3c0da7036701c601c8e0e66037a017a1196e8c1b0e3c826e9098c20ae08028652447d023ec38fe1bb60415a32dd0d9c86d142e5036780da40e3f06e71c7a8200a20fc11bc11722bd3083f2bd314ce174f05ca055d0b538328a707d37780cab432e070e4385e9c6d38a506d20368959a8e23271a8384a12420802885e023e024ed128c04a20e2fa1b481bce0e4a083804dc83292382c0e420734029f2440c5d3c10010bac85f802fd06088159c883215a50fff0e25a2fac0c881bfe0e02870c03eb470cc2eb436cd2eb68d9e072390708200a2eb9374e0c9f464f22f78182c10704dff0391d10568d9e072b1c2d86e5a37391b3c06d2072f070b8d7d417792b9a35be09229bdf09211c2509230c16193f0472023886408200a24ed090488de06df25c8c415c1b891b948d9e06d50391c0e6442c637ee8beb0d7d21b481b6c0dce0705838ec0e421bfe0e02812450920840147ff8703410569c080f510401442d011f0127684a1117f1bd7446f02c5c89442eb90dc48dca46cf036a81c8e073235ef0bae436721b511b3c0daa072f0392cd7bc17590ca285de46b7a1ae119d60cee036081b180c608cce191705d6433d2636119ec05f8284305d64328a6ef00c880cab42ef230c8262a35be080288fb37550651432921878199c066e08638cab83292124509208472046f024ed12ae04ac029f22e9d19942e1e0bac8d8e4364233ac0cf006c106b90561431842eb90d9c86d446cf036a81cbc0e4b0a398c9f864383218dc84163082341cc035f4860a193f0401473321cd11cd68d9e0369036a80dc406d10374012450920882b447d0237849dc10051cbc87314399236781b4e0daa03670391c0de80dca0415a5ecd107e12460ca4858c09a625c50301e9795065ba23e80b94589a0bac865142ef26df51ade8cce2bdd04004523849f0284423d80a4852da09248a36081ba31c8141c05240280211b824c417590bbc8c8a495006b8836721b451b3c06d2037103738092284904238023e849dc100109248fff04650232c08cc08ce024b03abc1d9c076843b503b68100e092704950693c1d8c9b5a0daca144876f42da876f46d59200c85882cf505d64d75018c10d828d864675819e00d3806b2035b035bc1b160d0a02ef22fac36281b400755a66f4344868220b1806d2208905880d9ba69a90bac865142d022cfd17ee0cd3334d0fff076f253a02a5e1b2f05c906bd0167e3b2e365805a00d908ecb8553815601d9684014a97854ec15ac84904248a108011f620ae1dbc952f0a9d86c69092085a60307056c8d7d254ec0da40491487ba2518894417590c8205fa05fb06c350b101b0734d50eab4cde867300b181b02032322cf91dbc85c40d7d243ec5d5419490ccc0ede4d7d21b480e6810f7498c912885d7239280e6005e8464fa2f7864f42eb90ab40b93056b215b117548bdf071fa17a11b3c391e0bac8651430f06a3835b285f80667017791ade8d724675819e01abe06c1036406694318c2adc415c6a640c629ab502c4017590ca29abf02ef22fac187c0bf20655a363d19dc0d6602d003b2d1726055a0d5282ea91c7e8d9e070f01c4815bc2bfa0ca286b846b9233b80cf00d660364032ad0cd00b3f339f05d6461901d910b141aae02ef26a9c6b7c175917d60bf20d5283b2d0b4086b246758357cd13c2eb91726055a05d5238fd0e428d9e03690391c1c3405e8454d0ad682eb21b051b0c8ceb033c01a701ade0d0a02ef266f417e6669a0bac9a840318a1b0519d606b206b78177917e405f834f105d64d2d069d034ec8d8f4364233b80cf00d6606b90177917e405a002c41a6a8328a69a0655c17590ca28c3e0334017790d708588067703598167e0ecb45c99a03861901d910b141a2742eb2357d19d606b206b78177917e405a00aec867fc765c17590ca285f80667017791ade8d724675819e01abe06c8334b05d64328a3b790ce81a2102ef235bd0d708d724675833b80cf00d0706af81b041a740d660364018c50c6085120d17068c13444061a0328a1d91334a8651433402cfcd0143aad337a689a0ca28b5f0765a689c19568cce03340b3f8cd206518d120688cd044286c75bc1945199c669617d6051202eb2672c0c6286c143612361919d60cee033c01a981aac06b2035b036380d000d2a06a5067e917e405f802d003b2d16be673a14263ade16a68490438c2367837145894cffc3b2d161c15d905c984bfd11f608fa0ade893b85d7267540ec88adb044d02c5c33d2104443690379c1c94073002f422eb92f66907002fa06508328a3ffc16be0ecb42ab02cf933680b924655a15e9114e08c646d9a36d91b3c06d208152391c1bce04be2f6719d145af83b2d0aac6736339a85560765a2e4cc6d415185674286c28441945186619b2031821b0519d606b2035b036381b2e0cab4cda19bb8b8a05b34ae94295814ae5c321ffe0eb74525032180cd48af20b910fff2c4f0556032105a082eb21945187c0bf302fc032ad1b1e8cee069d0669c0a143ade14ac0a171d6f0cab465f032e859541998655c3ddc0ea80f92333b06c819570fc7333516cd175718010c61040042eb23c9c0fc80fcb0ca522ebc0a9019520569a2b39109606180cad02059105c082f020c066051b1c8ceb034a01b040c62852e1397065149d7018c50d8286c24675833b80d0c0d160349035181ab60d8b06cb834a81aee0bdb431c032ad0924963844e5a26ed14b6052a051b818880930980d03352656c24a6934a42aa022a8191c84aa45079682859d0b1a8675233bd19d6067803608543c318c32dd18fe46561a8e8d4a4675819e01b1c0d8609d706048318c10010bac86514c42a185831d405de46b7a1ae11ae48d73435d233ac19dc06780679833d819fc0d07034a0351c0d820682068f01a581a740d660687834980d900d33033d04eb80c609913056922b3923ce153e02a302a481df4886f47d522c5c186608460212032ad0ccc0668066704c0d0b4205b01f6704004c7f82b4d28080546054903ecd1f548816442302148161c12d10b66857490b600efa47aba47ac1436122a0800865148f3854f81096086f4619820b808300cab4944033480c420cce022b026ec133c0f5744e3240cc14b454f2080085d64c6b22fc8155e05560c1103ecd172618d8040b22a4815a691e7077d216c0162616cd17550cea4c130cef8328a63241f5498ca05692351d30448ceb061f036381956865c302318a1318b0c3202a302b393016608a162e18b34310060450f38865c02e005b34116c180b42ea22319151605cc06d9a49151b3c045020f104004328a60880c608ace4360a2a4819d60cea06bd0363823ce0816477d230cc108c084a0c1f8cab8200214b0275c8c5206c7a1b2130440cee033c02b390d2c0cef05458151815240faa440b22c5c108c084704250277c0f3897054b6685a140b801295248b040042eb261a10ce0052c029804eb91b1c8d8f4364233ac19dc067806a381b041a740cef06b9031790bbc8bf202fc02fcc30168ad245490205908480a161eaf040042eb219450c6286c143612361919d60cee033c033a80d4c0d6f06bd036381aa60d4a02ef260a923ce0efa4c1c82b390a8c0a9207d522059162e0846042504b44307e0cab432e060440bf896cd0ae9216c01eae86441f670666061f04c0d0bf885b003210fb3820022b18155e0aaa02ab020590adc0fb3441702b981626167a0b66816c02ba43eaa080092e7494922abc933433ac0cf006c10364181c86a3a352919d6067806c703618275c18c208008c2f054703179159c8af3042582b99105c205a29f0175a0c4018030f39104448aa049082e302e38559c17590ca28bf2061f02b3927b032ae187e062130050b132e0b17fc195705d64569a4ff856941779187c32ae0bac8d8e4364233ac0cf006c106b9113482e60ba782ef230f8318417590ca28621061f832ad20d4177a0994177a09b88987042f082b8be8824ed1b9686e846cf036a81c7e0e6b05d5a5f745d544e9871fc5e6832942eb92f96194a1cbc97c922650bae432921941193c8bfb031b0335c64b410050da20dc702482124508f8418e18d60636193d0730439921b481b54072106e502ea909581242080291284369036ec1b8e0de707250124511d6883f2f670c9e464fa2f7832045dd0655c41c04dd44144248c1b4839842eb917940bcb03f223bd90ce805b6082221b480da20dc70248212452b34979506d9a36dd1b3c0da706e581c882ac624ee16fc059a065ba335c64f416d887541284b5dc12490ca28ace46a3a33ac0d0c06b206c701261195688f7064385a18329256a8221e5cc60ca48db346dba36781b4e0dcb073301c182c1424ee080288c64aaa926886cf036ccacd4173014a413000ba90c320c63134c4248212882b34865246dba446d1b4e0cca231d06524b3d05b34196e8b9702ea22e1d0e388e3a46cf01b401b9606da203706ce06e5900a8200a2eb91b668db646cf01b480d9c0e4706f381371137484c404c3817a109a420ae138e89ca425f0112813749264118f040042492272d138e888a1377172b451f856b50da406d10af2236cd0db4911b46cf01b4016cc0dcb071d024ed170e48762bc0053e4a07a1c1908b00da72d93137546d9a36781bd60df3026f022d80c4c27ae0da0367e0b800bab471fa1c891b3c0da706e5836dc118c88c7445991f383200c9e86d9a4170b71c39991cd68d9e06d5036cc1c7e06e82083047a142d163d1d57040042492222c088c277a1b3c06f227c108b60463236cd1b3c0712073301ce0200c5ba608f4244a186609ca44e3a130421ba226a080088db0281216590830153208a204500a450e3f4391236781b4e0dcb06db95a1871f8bab8329232dd172e0528031304750b37c19490b840cca0af0093b85cb818982c0c2bc8585c36d82b5a8450118f048008630b770cc3065146958363819568622029309de826205e885d5a2ea916fc44a60e4496c346d3822c81b6e231a1bce96814369011681b6c231a1c7e872246cf0369c1b6e08c64463a1168996425182b24231e08e0093b46e5a367827408e3f2c0d13130ca305d64328a5a940bbc855602fe235ed0d7c8cee033c0363c1a5c0d9a2d3b0651435c235c919dc0678034b01b300d9009df4655a229c0cd488c642e212d582eb22eb9189e0d6f06bd0177921440beb02ab017f1132409b3426e217c00bd08c1e4723a367872741005113c0450265b13bc0ca306f246f3a36780da406ce06e5836d8ac8439990e688e6b46cf01b481b540db3036881ba0118c958f203508b6032925971118c8b9306d9a36dd1b3c0da70389039980e70072202c124018196e8baa45a3014a033741949116c08c646d9a36781cb40e66039c01928200c0cb7429415ab824923ffc1724894e04a98a678b0888c687ff812a90b402e3e1ffe057116f7147b13571600436d246490da005c1022815c684250816820021249119408cb12250a3314cf061809c90baa45d5a2e58a59c10010bac8bf60507817791ade86b84675833b81a0e0d1e04cf2212824542dec595424ed175490cb1b970652473301ce0aed4551d172c4a9e1b6e911b46d382df88c7420dc48b42e4c2ea412490d0c069c0a8e8498827809b38382240e821b010060ca48e0b039a0574429f433b81a54546e196e8a520a7d11320e0904a609310b7e1757114b049da293c227e55b62ad62eaa2be4100623e4276e1a7c299e2bea19460ca295f3430d014700c6286c14675834ac1b1c56560c3457b6118c88c7422c12c986c724a10318418c52566271e17bc282a1a0e122a175c8de7072512e6845912c983130cb78200a23192aaa045810570a4f0459814f92ad2231a0ca28c472749066e196f0dcb4374236781b540e3f073595d28677068489b5065282900cb78200a21f810ec20ae19d60c3303608631839a04c6487bc252829f4571429f4374c4a5c5708241434a920be18c60ca4894a029084dac5d3c22cc4af410050ca485b00aa3820ad11bc04914aaa21b8920ee85c206cf017289e1c2afc134c08b708630db606e7138785cb866e873321cd11cd68d9e0369036a81b6606d1037401005118c88c7422c022cc994c12410922840144632231d10b4083b10570cab431110b7822888c786dba4b4c5d5c24ed08028b1304632231d1164089b1057040142482124508f840d60bf0177a09a0137214944872118c89eb48770db3844f02bbd2478231e080288c646d9a36780d9c0dd60415a11f04af4190087a444a10da40dc70248212b012ae0baa429f239191b54383a0e0c8da71b6f0bae456d255880bdc17a209582eaa175c8ad642ff0ada836721b451b3c06d20371038fc1b9c04914a670bab84d389b3822708c78248a455087bc19491b9686e646cf01b400e080e3f0703014f917548cdb14a706524368a4a9d0da405ca06e701cd021ee931912770400421b14d5827e0a1283712371d1b948d9e0369036a81c8e0e66039081cc8a3c4299d149432ae1c2e8e1a470da36780da40da70723839980e42073128f10d2b034e0362c13b68a1242842188808f4322a11de05240a110c33138f040143670372c1056893b420b14d48200233a8102c8997047914b6836413ae87872183808028bae44bb812f01e1c89b745b501bc91bce86f446cf01b481b4e0e660390843dd0e62533216b62b3e0bac8bef133d061823470400440b226790cec8cee1a3d0cea4677a19e919d60678067b01b040d9006ba09d7113485d721b5129968daa0306018281c9617a20ca28cab428e0299d1a7c8ceb06978362c296c84fc023d148f86770d3a821a0816824f10b382002205908708cea46758cfe84a3093b85d5a4da45d541b390da292a746cf01b481cbc073409b490f78200223c811de08164859a33a9096251f619d48cef4675819e01a0e0d0f24350d2f034e013f0284424ed0b944c66132e205a0ca28cea4677a33ac0cf00d3e03608343c0d9011eb09d71471834e2528919d634fa09248651469d234ed19dc067806870363c1a5c11eb09d70299d146e051c024c232ad08a840b20cf4205a09f43cce1914284a080086b846b9a1ae919dc0cf3067b034e81a66067a2907146e08010816427e023c8284412c41ade9428467592aa8677068a848b24e6c348c50a0a3542eb916d40bab45d524da50c14060c0bd10a674317214708f1c33a825fa205a132c097f0bbd14434932944682e30b3e8200217590ca28cef033f0359c102c8aae02b421520164c059102ef226180b40899a08150190808548cab422a13838200219451ffe08f304838205915240568459d8165116568cbb16f7048a448b211e09cd412490bac86514343036381b2e049848f584eb808f00a4b0245234290cf006a006c30299d0a380cab42e3018880cd4862e4321018602ef417590c0c4f2a09248d6f46b9233ac0cf00d0706879408835d05de88f3a41649fbc19451ade8d724675819e00d8206c808340487086ac17590ca2861003088c5f846d02a489cec14f90e08870646cf0369c26580db7118f049848f5811e02454254859f4100115a68ad249fe22a48155c416a0bd80bf20bbd05d64569a2b490a9005560bbd05d646070302c2ef412491ade8d72435d233ac0cf00cf606838343c0cf4049848f58479c08f012220c78332e080293e00415a41c0131426ea08028bae44bb812f04d9c151827588ad349d7248586a3c351d19d61a1a25081a1a0da4392a0ca486ce4368a36780da40736039a12ae858d8b4e85c98ba7860785de8675833b81b1c06c209d706318369073487330cb782db02da877742e5c2ea41cd0196e872125870d2b06c7040b0655c1005175c897704bd85048329224ed12b60b9a0230232dd0b80229a0ca28cdf21470b0a030d01518949413711b3c1bca1b3c4e8e1b3c071215ff121c0c5d065146d981bc89c6c44c43294235c08f0126215a691cb122d0cf31a1708f3046d10b38258011e009548d16468ba33ac19dc0d07033b0479c24542aac40b42319118e84dc44dd2229c08944d92127688b3118d0c1e09b906a024ab049246c72364d19d60cf6068983448093091eb046b84a082280576882322b590da4386a116c231a0e0887064707236781b4e0daa06e5836dc1c8c41060b9432de22b62eaa0ca48650464fa331819ae32de097c09920816040a8655c112808a007be427c01868161405460318a1b050d848d864675833b80cf006a606a98352815cc8ace42aa056e8248a455082341b050d848ceb067701a981aa6056e26290d8e44e5a33ac34a4247911be093b4915217300a6811d1080c90288200a2178122e047c04d9a24ed1316051e0991a282d0b8431fa261020ae080286ce06e5820ad113624ee1164231a1b9c06ec089a893b83292252d0ba885212253098f02a80422865ba1985172e0b760ba905c2196f04924328a1458803c4a10318c151857342f6d1aec8d774675833b81b1c06c223c912b20bad061a0c6305c121ef051121d506ce4368a36780da40db320390652493da4b440b8032de20ee124225ea1002080085d64328a34ac1ade05de48510309824c6277a0bac8651430801844317413004d5c1b45254e86d202e60373821ee8b7f12770e4a0bd111380c6309ba48d50306c2f4410051074082b436721b451b3c06d2071f81cd0200c09f702ea217040ae843b61b6e85d446d3872282e091928200a39990e688d9e0369036cc0da208c7444f082b8200210a0084c40d2182e17a2172c24ee172e2eaa12768cb74374236a8735c3678733410010bac8973025d039e81016122548f5a311821a0343a20be34aa251005de431724a106b7c332c65bc28dc533c12611496299e1a0e47a2080090c6102d06ce4368a36780da40e3f039a1071890b0cab867706c687ff82c4c16243e5e118c92540e250dce0713824ed08b41602210017520b98175216140c2f0569a44dc318c33b86a9c161023e0913715a70abe16a709da44eda3118455c19450c4410a248670cab867586c1867581a188f5c47ac48b41001122c8913452b810984efc100521ee86d20368820ad113c08c746d9a36dd1b3c0da7073301c8887ac367d0da036fa0da44186118c88c7422d11f38459082b8368882b8549081686758d07886f0db6842709db82eb2177921440bf713b705260311018b90d828d874675833cc0d0c06a108f58a6786cf0db387ff81ac01ad60b7b0b29065246e5a1ba11b3c0daa039b039ac200c0cb742e00ccb8463a36cd0db48d9e03680372c0e22093b42e08578888206da8523899f828e0cab8200a48a91b3c0db30463a2319113c045a0459024ed10568dce436906d1867581a504e3c372c1bac093b42e6011684af4295c096011eb4687233b80d0406960455903485cd05d486198cab86758cea88f5848a846b8205911dc126219d6363a092485d64328a18400c220c2603a703b4c1e66862e4360a361919d60678067501a181a560d0a08f3847ac09148916446b812610950094f13bd0816423c011a824c41229122c88d708f68498857d05768228093b86758d2b86770d668623016103184363c655c23b811b4205a092484b102580498846b891682002219c10d6205a0c5c8622195706781ae504924328a1a181b1c04984655a12c4146e052602452299d1a1486780d410bae4864a18908cd42eb9157e04314300858285d7217c88e44342d19e6352e2332361a17ce332e175c853e48e0a312c0b048c0709ed040145d7219490bd091b5065ba46990a400550026f020ad10bc13d20802862602c1219b910be05a60ac109b3427a2139826f430dc131c274a175c89ba45ff09b385bd04a08329217000cc815e21ade177a0bbc8ceb1adf052619570400467783428102c88f3122706020cdd06781a150ceb0d390652462790ca830e0ccb854d82ad856b436dd22368da702e001c885d5c100522f285c1087ba2ead0da40720439121b441b8e06d006d38374c1b6e094b446f020ad10e40460442d04908200a45c110e4087a0415a1b4522a606d206e7093b88b2041dc17548490471fa1c891b3c0da706e5836dc1276895608c1065248ac824ed1b9686e846cf036a81c7e0e6b05d5a1700894c256c095804604248236d90da4371e0ca486ce4368a36780da40e3f039a043e887bc19491b9686e846cf036a80e080e3f0735814f917568baa42e011038257044090a7c85c0070722ead1b54391a15a48d86433c0d4a82e6095e82ef230bc318c417049dc24ed1b9686e846cf036a81c7e0e6b05d522e5c65bc19491b9c0e0b039081cd021ee893b45d5212b81734053e46650cb78705853e8329236cd1b6e8d9e06d38372c1ccc0722049da32dd17342eaa0da436da0a5032de21e886d221ef040145d722a180a8807be42e082ead21a215da0da01c4619b632de0ca48b9a0257032dd0a7c8e6646cf07048369072185d521700173432de0e42073408030bab85d7239280e6005e8464f22fec328436786f9c36d81b9c101a08c5040145d7225dc1cfc0eb203c203c580ee289f7022084119136686d21bcf0492449f024fc330c291c1436284e10e6087b10570a8e15cd065148340428c318c41a0655c42c0388c33b80d2c276e1ae486780d910e6646cf0e3f83310c3a85cb818902c14197065bc17590ca28cea485f109f82eb219450d0c90944675818400c2240e20b98160a175c85ee02f88650829309db883410ae847d029484af41001200a124a20e0327e0da01c820d9c20ae0bac86514854218442144906a195705d64328a31790c60861003380cab82eb219450c2242120bac86514675233bd0cf48ceb033c033d80d8206c8035d108982eb219450d0c8d0f4689233ac0cf00cf60360835c81b2610680655a19c020d40630431005de824923ffc0f6812620b9824ee17262eaa17548bab42e60170449dc259c12d624ee1b9624ee0dc48dc746cf01b481ccc072108030baa85d723068182c17a20924865144970cab8338030b8318c337c0c4418c209208491447d811c8415c33ac359436d82072231e19dc1b0a12768db346cf0dcb82ef220590d748cf60cf5040145d72134817fc082b441f89ba84a30bab860b84dc86cf01b480d9c0dc70415a23ec24842c4c822430bc2ef41b480e68100606db037380e4208c7446322ea91756895b0252093b86758d5286cf06ce8228101d83608c5e851b02868533c11c4415c27bc4ed4194509f0102a0519832ad138c89bb4293018884efc30cc0a38272e175c8de7037e037f81c9409b344dd22ff80bd08bde04fd8a0a86db03738118c845a1277040145d722628131605e84723a39291c968d9e0369036a81b660dce036a02319127688af10570618139704f8138d10040ca51002102d067206738cb78677a19e01a1e1262

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19287 23382 == pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19287 23382 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.conC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 5 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 120, 145, 155, 169, 182, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b72 b77 b84 b91 b96 b103

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583))) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))) (.fork (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323))) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217805837) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))))) (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 79724190736521)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114910844559497))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 118209782210711)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 18143619768341)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 18143619768329))) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88859811120685952419553314))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 1384489))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 101716168335497) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (leaf 128104447385737) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 105015105904783) (leaf 105015105872015)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 134702859460787)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375)))))) (.fork (.fork (.fork (.fork (leaf 105015642742935) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 106115288719529) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)))) (.fork (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 40136939708425))) (.fork (leaf 44535120453641) (.fork (leaf 57729259986953) (leaf 44535120437257)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668906183))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 59929625501773))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 112713566560397))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121509793849485) (leaf 121509793800333)) (.fork (leaf 130306960629901) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (leaf 1695823) (.fork (leaf 61028197556295) (leaf 100949364581849158054887438))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843418185)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 114912858317001) (leaf 123709085573325)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (leaf 64327135158293) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007239381)))) (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 121510330671253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896928613806145684) (leaf 1761367))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 47834326425623)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653084887))) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804653068439)))))) (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 48934106603545) (.fork (leaf 48934106505241) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))) (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397276985583665217688)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 123710025212121) (.fork (leaf 123710025179345) (leaf 141302345441489))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 59930162520133)))) (.fork (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482311))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))))) (.fork (.fork (.fork (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593)))) (.fork (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084202577)))) (.fork (.fork (leaf 70926084186217) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 64328208916533)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69826975162455))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 136905641238745) (leaf 152334099125940578825339064))) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 17114816755) (.fork (leaf 16846315755) (leaf 16846315739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 141304224768237) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333)))) (.fork (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4260103))) (.fork (leaf 4276487) (.fork (leaf 4309255) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227353)))) (.fork (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243763) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4260199))))) (.fork (.fork (.fork (leaf 4276583) (leaf 4227433)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101))))) (.fork (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4440491) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4555183)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))))) (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4506063) (leaf 4538831))) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4424149))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153)))) (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456959) (leaf 4489727)) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))))) (.fork (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))) (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11677319203) (leaf 11678277678))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 123156980039726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 12080078900)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 136351522422836) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 136352864600136) (.fork (leaf 117661435084876) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 1794163)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38656098346))) (.fork (leaf 38790381618) (.fork (leaf 38924746820) (leaf 39193231434))))) (.fork (.fork (.fork (leaf 39327498320) (leaf 39461732434)) (.fork (leaf 39730249820) (.fork (leaf 39864483934) (leaf 39998783592)))) (.fork (.fork (leaf 40401535092) (.fork (leaf 5538369) (leaf 5620389))) (.fork (leaf 46176444995) (.fork (leaf 46847615557) (leaf 46981849669)))))) (.fork (.fork (.fork (.fork (leaf 5800635) (leaf 5817021)) (.fork (leaf 48324190793) (.fork (leaf 48458424905) (leaf 49129595467)))) (.fork (.fork (leaf 49263829579) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6095583) (.fork (leaf 6161127) (leaf 6177513))))) (.fork (.fork (.fork (leaf 6243057) (.fork (leaf 51277341265) (leaf 6259443))) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6349397) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fc98618828c415a235f093e4c300410a217911dc48559413920bbb0fdd8536c3db61e3b0b6d830c47d9314d10aa04bb262db615409b64c232418123b889d64c7d542d012ac98af987a2a659332e10a9d48b263e4217b89e64c2f743a7a38a10b0185ee27193166506518758c3d361d9b0af98302c171616ab15a4cbbc41829334984e4856547c220bba96a4c536c3c7535498fff873ac2fd6171d04164c52629a60bbb063d8536c17b615e704f38b0042c662249854e856ca78930a310f1d824ec29b60adb05dd8731c1392169d0e864be267a22093a9bc4c7e942f31278984528274a77130c011d448536c3c760a31061885e4415a214d104e4855043f763e898f6d85b6a5d1315f30f65854e24d132c010aca4ea261776157b04e488a2616ba0ad10fd44b22639ca0869177885e2c17e6168b05e58754467012f0984118274a6e1315f304f949c2611520c149d84c5ac456131681047887d22461315f3062d4f42614920bdd046987d0c11860cc30bab829dc105e1d630f4d8566c2be61ff304f982e2c3b96158b11788bbc4151216890b5887d2411521f29043c4dfc62d021cf11df8c32c43e912bf1854485a242d623df190f887d225be3168d0f064d7c610a209c892f8c57cc3b9539f18551821343ec531f1852d8274a43e308f104d885a025de30a490634821a43e913af18fa4831a465e316b10b4448bc61002096105b085a0269e31d631278c328c13a538f184e48fa842c6530f185248234c17160c5b0fa48274c18d21f250b3282a247ae30c150ac587fcc155525718bee8a1843d462eb098b8c5f742d6a0a611738c220c2f1936718bee853f464e13a718ec58302c2f553271857e856ca44e315410fd0825e258e30c010ed185e3416e60861043687ad240e308990f8c82e925f6316230f8c87ae24f6317dd05ec82c0c2db133b1858e87f2247630c1b0e9e4f6c63f3216d896d8c74f42be60c1a92d8c599413a539b1840085fcc2b1616810b78832225d630c8305b94dac629a617a31c304eac63a762e910aed82a7479630ca70eee4b2c6180229310b4e8a8443bba1edb0f938329c2db609bb056d8576c2cf61d3b0a9485ec42a821ce10be88e4c63b4208489498c300464621ce10ef0855042db626d11d18c7b6c3f7609c89918cdf44678215dd042485c9c194e14db0aed82eec3a7609c904d485f426fa314d314e88272417760c7b0a6d82f6c2e4e09e712e8c7774153a2f9094e8c2ea43b5217d10424854ec6da31edb04dd49b4629a608db0b6d8536c3db617270b738d844542124d18bee8540c12060b729868c534c17760c7b0a6d82f6c2b0e172704f3856543bba15dd054e8b4426aa317a91a8885654153a1f870eee82f6c154d2e5184ba8d9462b361ff305d54e94616ba1fa89528c74f4178608e29128c7fcc2b353c5193a08272258a309c905dd831ec29b60bdb0b938279c2bba2f918eae858ca6f2314d30fdd82e1c114e16e71508827242bba17a90bae856541366163298c8c7b6c43230b870aca4fa46512215949748c534c3c761d3b0a6d8576c17761ce70653827242c66175d0aee4e2463db6153a9448c5d942c6530919e0887b6c54213f11860085f7418aa16550af785a743bba2a610f064f44615b61cc69688c75cc2c6535118a6985d742f5216330aca8739c7c2314db0ac34b8463db608a69b08c5774153a3a118bae858ca542308a70b738884658021ddc9e08c5f74134e1f67043e82d4c2a061f529808c536c180d20118a9d87eec4e0208309bf0c3214160e1f070a6d87b6c13f60807041c82ae26bc30c010bee87ba43e2e0c3705478313c39ee1ef905088a5042db232e18f6d85bea45c30c010bee877742e4e1f2704538536c15b61edb0b538209c3ece1f5305a98540c10fa0c550f2a82cb25ac30a4905e485f243e6539618fd2823142b093161857082f842a813e618eaa85fd25cc308d315608928411c53a6195608274a54c33aa10e634c98617e60bcb0bdc4f1862c361ff30b2d4d18639ce24618a6d85c9a70c30cb304914a1863aba1ea30bc6481863c6616329fd0c2f7411a609f31ed08828277430bdd046982e2c6a423da18af987d0c1186378092d0c2d742f1939a18bee875f411fa1f5290d0c59942f713ea18fb287ea25d4308011a00829224d4329c10ba94ea8615b61f269550c236c2a8132a1840087ffc126a0aa1062e87aa2494308f304e94e28617ba08d304618d08241430bdd0469827cc2fe60a0b0af987fcc2c161e9b0b2d8246c5441352185ee8234c17161f8b0625857cc3fe6160b0f4d8586c12b62a2195608274c11e626c10fb18d0863e461d3c9210c2d741391382194e087b6250431e5d0aee4c0862bba1ddd1fe0c2d742d3a09c89be0c79a43ad209c89de0ca7043ea52bc185dd82722678316bb04dd8536c3db61ce704538e706580215dc94e0c5f7412860a43043e4fb06149208d305a48274a4d8308f30ee18238a55831f73065187d8a45830849062487fc469830a710aa0493063e3a1e4d0eee4a3062be61eea9860c54ec5f020a309fa0c2fcc13352f4184e4878ec4e8314db05dd4ed061236160b05054cd0614521ddc91a0c590c3bb13d418aa087fc41091354185a68e9024a830bc30e9e4e5063db629418b738b00474812141860085b6c137636418aa085fc410913a418a9d87eec114e22418518830c42bba1ddd05d4878a4139128418af9829aa60831f911020c559413913f818a6d8236a5f0308511f804de063d360b6293c0c5c943e8a0c1495c0c31c42a8133818fbc82ee2470308d3047c8fa043a4a09d3049c85f64630316650651831e27d030823045285ce26d030c010bee85b6c2df61f0704d385b6417b20b03043e82df4190a0c711040c29642a813f018a9d8bc063f763701861889c0615a209c89d80c30042fba1d19058c821f42d4e09a70ad38536c3db60bdb0f1d87eec3bb60c311300c27243ea215409500c5f0c2e7132018fd2853942bf217f89600c900429a53401940085a0248031cf30b79858ca500317f30ff987e2c3e91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e8b0ef988bc415113ad585248234c2b9216a5112a828c42d2208510af78308c189a08e31dd087a6c3b362ef10fa4857cc18160a6504b587e6c18b60b5b0b5583054114a09d306518889410ba088d0539830d4146a1e92912ac534c3c76093b0e9d8536c15b615db0e738731c3bce17870653856543aca16330f4e8584c3bba21e50ad9855b42bde15c30626855547f4222f112544da562f460c310f1d874ec29b615db05dd85b1c14ce178704e485a942b2a09650eb28bc5617461d8c9b8ac559415a20c310f1d8536c2af616c70e738fa943b52158c9c8ac77b47dc929158618828c43bb20bd90b2885a445949261584e48734418612a1585a187762642b09c905dd85eec29b60adb0e7d832ec190e16d90504858143c892fe58bd18731c10ce3fc49df2c2aac56912be585248316c12b615f30b058292c18961f49177885ac43f9121e58428878327dcb29410bba87b6c168d26e5857c8c4e418612ae58ac385e1c3f0e14db0aed82f6c17761d3b05538890261cb14d305dd831ec29b60bdb0ac385c9c13ce15950aee87a9412ba16329ab2c7be472c9256592e88577272cb30a51cd2877c413920bbb063d8536c17b6158705b38279c580220a50f448e1943e3d24658f528be4270cb2fa50aca8a7a4148a161305a94be9629a61ea50a82858cc3b260b5299d2c534c3ea6175305598d6963ce6163292d2c7f243e9139a591028536c2d763f2504244fa9629a60c310fd4874ec2eba15db0b1985e1c3d4a15949652c2fa4153231811f408274a514b159d04ee4c2963f6220a595128fc962fda1f1e9792c5a4410a215ef047c8308c189a1555047187a6c1336159b0af982fcc3fe61fab0b3582eac2fea0a75061a85bd2544b0c491b688a502444b1e9b04cd857cc17e61fab0b3585bd46c7130258aef8bf12404b0b19043e4ff161246160c97e2c30043d8a1ef90557878fc2a7e0aef1b4289d6465723cf90f6d85a4453f220850fdd82e1c114e16e7061882b44139227050ec885a9410a21e290a6d855042d761cfb05838776c2f122b451da2c2f6c2b4d2b458bee8534c5802159504ee875cc170a08450b1982c143e0a1dd90f1982fa416321de304c1821f413fa2b850b8f824fc299e1cef0b1f82e7c2c5e095f0fbc8555418462bd91bac4ae1611a61f7304f287f94127e1cef0b1f8257c13a60c2310c2c316c7d0b17390af987b2a6d0b17f10a68830c4620a0caf180248a162f121fb104e48ea2416ba0a1518b88ec046d012085860082f043f623705962c855024e0b0c01046d82eec660b15410ec8827227a0b17f10a688296418621d451e2c878ea620b1e3b0a9d8536c3db60bbb04dd85e243f623c049902c53441861220585dd8f01640823a889602c55642d6a0a609202c7eec16f628059d2882722600b1ef9052c830c43c7614db0fed8241c110e1d670530877e43c8a1d450b5a8759414a529f98600878ec2a7614db0f6d8236c177609bb0aa087644178225389e7cc300414621e3b049d874ec29b60adb0aed8236c1776157b0e73859ec2f0e0ca70aa08b00452f209c90ab2877c4451129798a6985ec474f23e79849487a746cf31595133cc75942c653a798a69854a413ba1da517c84f1e611321dd50b104d1e6180214d30518878ec1276153b0e9d8536c15b61edb0aed8236c17761ce70b3d826ec2f0e15411600831c42f121df104e485a942b2a15290eb28aae63d3a1632995cc300415f216d104b2830c43c76153b0e9d8536c3db615db046d82eec39ce09bb0bc38550458021595063885a944a7317890ef882722527316f50bfa4c4e639a2096504e48b8e62d4a15949b1cc55542fe92639860085f742f461ea50aca85594139208510ec8878a42a8215b3046d8548c29b60b190ebe873ec17b12bd9860085f7411a614d30ec885a942a821595046d8776c3aca14db05ed858cc39f615a70f19821f44f620be90be18d3662afa151b0e8d857cc17e60c5b04cd8d3c25eb30ca30eb14dd666ed20bdc93acc30042fba17a30b6d826ec2df61f070bd3855043a320c7105ec89ec42db2178905a187e1416fa0884952cc308c11c532598b4e8a84244b31dc51af04f16629b60886962cc236c2db614db0f6d878ec5e0130598ab2877c475113f998a698d8a450322799854e858ca77331e5d04048ce666782084891cccfa6410013d99840082f7411a61dcb060d874f471420cc31f4cc8b2410f12e9985ee8234c3e8608c30eb14aa662db628690f6d82d743f762a11064e82722713309a7043e4a2665ca208e2984cc2f644f621543043e4bc6618021dc10aa08236c2db614db0f6d85c9c2dce2c010f7c827742d3a0c0d1008484663a7609dd170cc576c194d36198b4e8eac24c330b0d0ea84e8663c7614c70b93828c4186209dd0bc888ea42d1a160c940cc300439ce16e70a6d87b6c3c7616db05188afa62f22154099f4c20041942172119c04b7a668c216329af4c590c10f925e98aae8272273d31d5d0aee4a7a629a615650eb2827242c660c7b05ed8279a75d314db0e734aba610020bdd0e7482ba43a2e1d0116448bbc4154632610bc5483a62e721d6317b4cfd04139537699d94874f43ac63d29060d4cda6160e17070a6d82b6c17761ce70ec38df044d1131698ad9858ca42d325f104554f9a614920c5b04ad857cc2c1608ab06258f1a244d31f25060a4f1a63e920a65060a4d1a63d1632f09234c20047f4216809434c236c2db614db0f6d85c9c2dce39c093d4c8c2413a53ba98fff82d343a9a169e91d4c300410a21ff5135487b6c2db615410a6882b843b1a2ea986188b5242d8d26a98fdd8271c13920ad10ec648aa6484209dc9e54c2d7413b92ca9862682f0c495315751b288238a51530bf30b354c2a6109a39f11b28855d25e530bb90bdc82a8c3aa13b2984698328c71423c6104e94f4a62be61e9a9694c57cc17162ef09294cbbc42d113929840085a2419121ce50b90831e25c5315651b644d8a618022a110f6d85b6c2a8217910518878ec3a7614db0aed8739c194e22109014c7b6c6181) (ReplayFast.packedGroup 6 0x1ddd1a11cce942bb92423846d85b6c50d214db0f6d82d9c2dce33a5150849f0e3f960b2b04fc82612678709c904ae8aae27b871e990b404b70e11a609f30bf9857cc3fe608ab0f4d87e2c2cb62ef1146e8c90a75870a490472829943e9216b104c887f2269870a0b0b404930e15f2082e9c61cd10c100128c386348c30e18362ffd0af98d1a25e870bf30b254dd0e2d1223350a654ed0e5ffa204295a1c5f743bda1ddd0aee8ce946a870c430f21821f272870913043e4a50e180217dd0a6987ba413d21de90b82825142c26303c9921c30543ac63c438452893c25887387d0b194d10e13e63d990b404e10e2d321fe90e9e4c10e2f26087c9021ccc0c5592270297c1c7e742d593783840082f7411a617f30585857ac2d0209350f3a85d542f9a1dcd0e9e85864135a15991f4087c4c3d4209d30f288af9245070801046987ffc2de21e090b4087d543cea0cad1f81c20b4145a15330b8e49c0e151216890e788df5266070a4905ee8234c17160c5b05ad87d245de228dd0e78829941512158b0ff982aac2b360c1504528274c3f3a0ca305398758c50071f131801c5f0c3a79200385ee8760c52792ffd85248306c2c3615f30ff987a2c3f163f7c9efec8bc47682257c9afec234c1836161b0af987fcc3d36165b15608bc245cc126fd85ee8234c3e8608c30bb148bf613621f55159a4b3f62b2a15870bc38536c2bb627050e9d828c27efb1f491778873c41511277d855485ab276fb1e7d0ffe874f266fb0bdd0aba825d42eaa357d8f1a874f24afb0bdd05c18560c3a79317d85248306c2c36091b0af987fcc2c161e8b0fc58282c3e922ef11178873c43e11387d8b09856ca50fb0c011bde8550453821d1905ec4def6180217dd0f74827a42db133bd8aaa883742aea28dd1adec8c242b5525bd8ad58e6f62be60b8a94decf4a4171531bd8bee8534c3b2617930b19821f42dce2abd8f6d8269a657b0c0105b385d9c29b60adb046d85c1c2a821671189e482f629a608db0b6d8536c3db615e70b738c5a2667b088710ee87e4c12892d3d8a6d82c1c2e09253d8566831b2727b1e5d0f6e4a4f62f061d3c989ec22641909213d8af982fcc18b6099b146e8238a747b1edb0b734a8f639ce1632991ec5fb43bda1df69e1ec5b9c2c6608a71cf4490f615760a87050485512607b1d930b19480f63b960c5b18c08274a6fbb0c010bee8534c11321f7d0e7e855043aa615b30b6d8764c3db631dd8b73858ca43bb08bb0443828243c8936dd860085f743dd21de905824cb7629a609c905d485d742fa21633054e8294251bb08d30fb98928241bb0c4d0611855544951375d84008292417ba08d30a698e4543dde08f90fb6883343dda14ed05f78ebb4583a15950bd28559412ca1d651b4a8573c2ca2231d04c182e0c2b061d3d060d8286c2c36091b0af982fcc3fe6160b0f4587b2c3a16094b05e58206c3f16165b05058bbc445e23b1d0ae487d2439e21ea90f8485e743f3a09b104e985a043c6632a10f50858cc15321ce70eec89c7629b61cfa9d8ec27241776331d8a6d8a0b2463b204d05f285b9463da09c905dd85eec29b60adb0f1d82cec160e15e70f638599c14621d710b488d072583b0a1517364d07611a617a30aca825943aca29e90ae782e8c3c66161304c68321411ba0be90ad98570c41d21739065189ea43d9531ed8b528bc942b2a0a3104b2889542b9d3aed8ac385e1c29b615db05dd874ec18620a310b4889c0410a215ef06268308c2aaa336d102682f945e49336d85ee82e0c2b061d3d060d8586c2be61ff30535821ac161a29389736c534c2a4a16a5055287a945e5a204d05f285394495a16330ed98aeb4186236950f1d85d7429b616c70ac64eeb63f32097895d6c234c2ca20ad104e48c8542f763ff5054c82b6c2b9e1ec70eae826343a460c790ee582f2c2be60bf30f4d8296c695b2f090eb1492b639ce09e70a6d82f6c3c760c7b1b804bcb617ba14d304c182e0c2b061d3d060d8286c2c3615f305f987fcc3d96155b05e58596c685a16330e738536c3c7615871416830c45a1a15ce9a16c234c3b6624a11fe64a0b611a61e3b0e7d8a4527f9b08d30ed98764c13a6082319668754c16ce1f6704738536c3db615db05dd8221c2a761efb04e4830c417b209a90b0285512659b1de3048287ccc17b2091d0a8e82bec2bde0adb17f24833652822ae50f6d87cec2df61f070fb38dc34142a09650eb28573c6c9a3e4d04c185d4c188a1dd89f26c813417ca224c9b26ca7a42c263f0d0eb88227445c1224d8a6988954146208290f148fc343bba161316f44813611a63e0d0fb9823cc102a09d3062d8596c12b615f30ff98582c3d1617f3062588bc410020a490b4482a241162250d14a08ab943db61f070fb38dc34142a3f0d0b098a7a42b923df09f86c2d4c2f0a1f049b86c56542d4a1ea51748830c415a23d0d96288534a5a1b1cd11ffa89b924a1b0a490a7682fbc621b16b10e7887d227c1b37151b4a859444dea09651ffa827246272178715728576c2ada14ed0e9d82fbc5e4a0a309ffac534c177617bb063d8536c15b60bdb0ac3832ec190e09e70aca87a942c661d931b7a828243f320b449b7ac53b461c926f58a6985e8c2b9e3ad504e482eec2f760c7b0a6d82b6c17b60c3b0f1d82cec160e15870a6385c9c3f4e0cbb064387b1c2cce081704f3828c42d2232b50a9282854154a1ea50528858cc12461db30ec9875742c1a0b730aee824743a46156d0a7682824168a0a991eda8299410d20c1510b4831e27b6b0a4904698af9413a608230eb187a6c2b3615f30ff9827cc1716158b11788ebc2656b17a30aca85e943aca29e905d1878cc2c26098d0ece8797417de176d1aea830e47a692b358aba8e9c42d11233586058762a7a6b0a49046982944153a30d10b0687bb42b861d71064282fa477aa24350af982e2c18b61f4904e987c94719124358f4587b2c2e721ee50f9282a242d1237d58b78826c45d413bd585b08258445e22ea104f987c947d0935d58434873c43d521e4b04a5857cc17e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x379b05f485b644f620a99052c8a0ac79f229f9063e830c476521651063c4de6e10020a4905ee85fe43ff20bb10ed88c06c179a1fe30b4087d2419523b290e9e824d43ca209ad0501831e25537171f0a6789c6a45370c0105ec8776414b23cf914fc8a3ac2f820c31162c82b442c5239e2938dc2f7411a633eb0b89873bc5d960b9f0a6f8edac76523c1b190d8257c189a1f630f4d857cc18360c5b1bc54c86e689617f113e44f06e14623cf90f1d8f41429b609070efc4c06e10020a4905d8876c42d021f490f28827c43d5133eb8e778bb2c29be08d317b58e3ac173e202b0af9858ac13ae1f7710b58239439ca166504e98596c7cd21ff30ed8830ac640138eb9db582e7a51d70c0105ec877642f82208097b5c5394173e216b1db5c7f8c2eaa17c311b5cd36411a53d6b85188f3e43c7617f10a688536c3fb62c0490b5c5f747652202b0af987a6c3ac61f630ae18313412be0a9d1ed582a642db21dd90fbe8a0ac3a0615031d0c8536c120e1df91e8288eae68963cf89ed5c2f7411a62aab0e9e878d43c061f1b044d82fcc3fe60a5b0be587d6c51552aab84698286c2c360bf30ff982f2c2eb6165b1455c31e413a616510539830c43b3a21189395c534c2c661d650eae8e8ac14b23cf914fc8d12c18620ad1167e89c142c5214db0a9385c9c51493a2b8bee85b643bb21f7d14158214c49a230730f6d8305a505717dd0bd18a72a40570bdd0bee85e8c1836171b0e9e8e28413fa1e350f0182a642db21dd90fbe8a72e10fa0b430b538536c174d2ecb8a6985e8c17d216d913d882f6415320a5904c18f3e453f20c310b2882b444e0a14db0b5d8549c2e4e0ba705a1831f46896264b0f19858cc4b161d650eae8591459fa09dd0bc4830a42b39264b9d948a12c2be61e9b0fb182e7c189a095e9a25c30042f2208511b824a12e407a08d29825c73ec771614db04648c1626f171d3d0f898274a77171cfb0b7d8536c3db608db05dd854ec4325258b8a69858cc3aca1d5d05b98f5cc102e14db056d878ec39b617bb10c948a2e18022a2514a087b6c42821e8105e08f3e261171ce70b738279c29b61edb05ed878ec2db60c7b1185c30c47d2627009685c76e42da21f9904b282de4180e14db0f1d830c4142215f7057b873dc6015320b85248234c144a15f89605c29243ffe165d0b9485aa41829300b84b289fca40170a111a3c828c46fe717f1188249fce2da21f9905bc8301c140e14db056d878ec39b639f39639830c253e70a49059489c2243e71fff0f54826b418b936f38fff877d42e393af39ba185d6255e725b3049d8eac415b6169d04288cb4a49e708010524878c4126208889079c749418293f738be1874e25ee715dd0eee8557467853b738b8e830b256e70a35052e4cdce2bba246105dd4f5ce29a61ce70ff38ff4a4ae737630aae8a1a252e71d3b17488576c113a3cb09739c5b042d1136738f4e856ca4ce71e5d04ee4e9ce14f216d89539c5654426622738ac38f1ce7f022c7398b08300268e714d305c385b9c50e731d30aca4c1ce2a0e0a870efc825125f6709cb1a314dece2c661f650aca4eece18461d6295d9c22743bb933b398688272416ca355110894d6ce5c2615dc92d9caccc180139b38fcc82512536725f10bdc4c6ce5e6608d290d9c2eec3f76087b0a6d87b6c2bb61cfb0bfd8269c17f6083913994d2ce11a63b3306118229411c61e9b0af98bcce3b960c5b1ac949cce646617dc9d99c308c6a652b338618828c411a22be89e99c316c7a521f629a99c238c5ed215389c99c2a943c3209651099c5654170e1edb0b7d8f6c24c6717dd0b7d8269c613132338f0c8984a446714d115f44f0ce3b4616329619c23442a81343385b2873442b2a321306184c0ce11a616a31a564ff4e16e6163297e9c2eec18f614db05ed85c9c13ce29d291e9c7c942d62093904448272c73a70bf304c54a74e4aca14d298e9c56942c6521d3860087f843dc215409b69c7a6c11c526d38b738eb4e55722a109569c24a42b2932d38b3d854a245a709cb1fa08238a59a717f10bd88550249a70c010a69873b46ec615410bd8831246bc616bb19e087a7429b6095d151e4f54e2a761fbb130a4d54e2b2a1ea50b194e54e12ca159494a9c739c2dce09e70a6d87b6c17b61e3b0b6d831ec44a5325385f9878aa44a70c010618828c411a21cd119824e14e10920c491829c300418620a310ed082f042a812793846985e2c18960bf30b0582f2c12b6359384e98964e194621a09cc9c2c942ff129938e9d8b8643bb9219384e48fa4e18020b4d0618828c429a21d910aa04ca4e180208490624857c457013493842c87762492730110f1d4e24e2f22150d17c4828c241270c010618878ec29b608db0abd855042be21fa89189ce68416263c109689cde443db609bb0424876a42b5221138aee856545c270aa705ed87e1a4c2727b105ec8f04c2d7132138bc38576c3a753c138ebe821f258271da90aee4d04e2fba17750e81873d2502708db0b6d8536c3db616bb0b9387eec18923c230eee4cf8e157215290f0c82dc25bc70b9105184d78e189236d115084e78e18021541046d8736c7c4620e30a6d82b6c13da0bf90f1d82cec69c62d230bb84d38e3d761d870bc4821142b2930e3856d82bea41c73e2305f68bd8e39da2fc49bb1c534c2db628690f6d825743f7616e715088aae4139125639c508758a72c708010bb08d48a62c7154705a385d1c29b61edb0aed85a9c39ce08a704738ad0a78c714f104328261268c708230a9c4918e100209f30b4087a6415e227c29fd1c596c51b92fa38ac78750c180217dd0f74827a42b1e15d90ef68d68e39f616fb0f7d8536c3db615db0e738229c542208e71a114ea8e3eda16749551c2f7417fa0b989151c5f0c47613ca384f985fcc141615f30ff98582c3d36165b048d8a37454a137238bee8776c48460bdb0f218310c2b4e087c9691c20a4146135238ab085a024a4708010b4085384624709f30af987c2a7c4708db0b6d8536c3db616bb0fdd8a84418923c238514827225847) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x254f8a72873946d0d294f8fff8edca629f0c231a278ee627c9f1e350f89826b26c9f1d230f918eddc146d2a4f84e98c93e1666093306164f13e3ffe1e3515b94d13e3c9a09b69227c5a4417a1384f8ed98274a509f0aef04eb87c7c5f1d3f8f8b2d8274a5f1f163f15c74de3e41f61ddc93c7cd79c3ec53b8f858e87d22571f080105ee8733c3c7e153f137b87f742eaa25f70aba829d4164217c315fb85a04168217410fa08c23c18b615f30f6587a6c11c609e50b9c4c23e11a628dd047187a6c133615f305f982e2c3c961ccb04d585dac3f360b5b04e58746c2afa0be31f07c274c5c1f0a491fb985ce42fb21ee5047287c9419461f49140b829cc77ee35491112830d412a21e930f5487a1450953bf784568733257ef09f30bf9857cc3fe61e9b1fd18238a4bef15ab05d5857cc3fe60c5b0acd8a374782e08e2937bc2f746bae15c315bb874f41836161b0af987fcc3d36165b146e87d8c3a4608231d94858bc76ef0b4d18054adde10020bdd163b87ff42a6a1e35194b8537c3cba22770b4087d542aea22f10487873b454ef0b4d107d8577244ef09f31b4b85fca58ef08d319db8257c576e09750ad58ca5c2be60b23062d8274c3c662c1695dbcc4dc6b6d33b78fe18555414ea2017194b4d6de119a38b70f918b05c2c5e1e33054e883ec2da2201704ee830c412aa0b5d0f1d8f124696f14db04288af02716f080104698ca5c3ec60a750f4d87d542be609f30b8d8316c45e2168104878208c3c421d21162b8274a626f080105728a37410c60a5b0b2d8ca5c17e61ff3053a82f2c2fe609550aaa87d5412be168104668788412421d21063c858bc590e20fb1a2582a7479523c489aebc2f7441ae08f3146e8316c2cb615f30ff987a6c2c360b630e9e8748c3ffa3b29100b88b1c2c5e155504af823345a1520d7840082f7411c61e9b04cd8566c2be60bf30ff9827cc3f560c1b0b3582eac3a7a319711788243c40ae0a750aaa87d5412be168104668788447552c578ed982c8c7f321e030e7687c4c29bd20578400876d42a6a0a350f1a85a042dea14df05a085fd4169a308b107d873b453a6095e98cbc2004513224a90a9a8eb226d2f15f30ff987a6c2cb63896994bc56ac175615f30ff98316c2b363897946e87d8a512f080105e18755416c60a750b8682c842fea0b410b404cc5e14621e3b049d874ec29b60adb0aed82eec39ce167b0e638329c3a1a09dd0eee82d742a5a3a7904e44f05e45460bdc960bc7c8c7bce162e920bce9046da20848940bc7e7410ba1d34900bc2f7411a61ffd0591829d46b7a09d295f3c5c8c11462de691f3c7aa43e913de785a68b21a5bcf21e704e94d79e17ba15751dbe825d253cf1d3d05918274a43cf0bdd062d8596c2be61ff30f4d8586c54a132e785ae87b7245cf1d3d059187d8a59cf0bdd04698228c2e4609d31360874f241cf1dd9048c87e842a8137678430876324ecf17dd14b38534a56cf0b6710b38f14246cf0c010b6d826ec10920c490af88d30252cf1ee304f182d4a42cf1f670a7387b6c17b608a70edd857743b5208489133c2d4c2ea60b7d05894d19e5a4e09d29233ca70417b1386799a08312250cf1edb0fb34c19e2fba15bd0ede878fc141e1ef30bf68e9043db616db04dd82124189230531953878ec3a7614db0aed82eec194e2c1304e44ea9e29da1f930f364ca9e105238ba9153c534c52a6289118634d29e29a61e3b0e9d8536c2bb60bbb0e7385e1c6f6609c89393c300418622de31f644cc9e16ba1f651e93c9e6413b92d278fe18238a6a4f2a250424830a460a631278a69874ec5d2215db04d98f2c24c4f14d31845883ec2c661d5d04ee856742a4e1d270a6d82b6c1776093b1b804ff1e11b60bbb13004df1e180217dd0f1d854ec29b61edb046d85a9c2df61dd905ec854641232087d0f2c855025d8f1539059c82fa42d220bd91964828c2458f0c5b0b2d857cc3fe615ab0bf988bc412e930c79a198565459fa178704688576c4ef53b478b938fe047c0d33478a69858cc2eca1595132387c9c194e0adb0aed87a1c3a760ba50b14828c24c8f1ddd0aee824a42eba27869123c2a743bba172706538536c2bb60bbb0e9d830c414621cd11af84de1e16260b5293c3c861c13913b878e738279c29b60bdb0f1d85c9c18f6224092c3c534c12ca1d9314394c61e3de21d8490c3c2eec174a14db0b434da1e49e61dd69343c200414920b110b88821e2450f14db0e7d8def2590f0c010bee8534c2da20c310f1d874ec29b615db060387d1c2d8e1ce70bc38329c580222069683c208c16721539040c8b5842b21310786288214417493e078b938329c29b615db05dd874ec44a532078b9387772440f16331a03859547bf534078a69858cc3aba17650ed18f7ec13ba3d730aca82de44bf61ef50b22824a477113dfb8eae8768c171935fb8ed28d9ca4bf70c010bee827a42bd21d0f0b68830c449261578937dc2c3414993afb8a9d8f54c10a20a30917dc54743e653cfb84698772c18b609d306518599410f130fb8a8c821f241f70ca716bd8576c29a2277b8e9d830c276f716fb1dc587b6c15a2153b06184b5ee2e4e0ca70a6d8576c3a760c31051882b444e092e7b84f48d7842fda1cce9d3dc30042fba33db0eca8315414aa1d97045b85a3c3d5e1e1f0e8f82e046aca092f129d87c7c3de639150bf687bbc544a2941157287b6c3e7609bb0b7d87d9c109208090ef882fbc76761dd904c18c2ec2ee21d6d17928e2ee1452299305184c2ee10e209c905dd8536c7a1a172715d94ecee29a608450b228565416a60c290b598f4324a77177304f282f9451ba1f1f062d8596c2fda15f30ff98a8945282162b0615822c43db615f90bfc82014137616fb0fb382fa43bc608490b6c8591416a533db984588a2c5802156d0bf682fb439da09ed17b182fe46096272b0f1988a6c1306163f0e77824fc55360ae504f282f94102a09d70a6787ddc2e3e0b9f0a6f8a37418b60a5b0b2d8256c2be60bf30ff98582c2c56094b05e5827ac2fe60c2b0b0d8312c2bf2) (ReplayFast.packedGroup 6 0x2190b790c7ffc132617530621875b42d3d4721851498502f6433ca305ee56c861802154110bf94082e6431d6d043754c86c8427c40b190c5ec4c28143218bee85e4c2ea66d218581875129a430b4d29105d48611b61ddb0a6d82f6c39f60b6737e05a4863d3a393ca490c58cc2c261f04a890c300413b61efb0aa0879643bb16e21be608e6842b6615e70ef382f9c29b60adb0f6d82eec3d766300a910dba042b2a69810624828a454221edb3a10c5bec134e56c0b210d3f04884315953c10c561c170e14db0f6d85a9ced815021846d8776c29b60bdb0e7d9bf062b4e7a40a7e0c3004c28217b10fd8828a410e2082936e085a9c2b4e14db05ed878ec2d761ddb20e05b70689825ac10bc997b02ab830c0105b387d9c29ce14db0f6d82f6c11b6153b0edd907062a82393105e857b0653820c012e6085d4aed8316fb2b60c7d9cf48166c18a7a823d42c9a1fd4ad60c5f7410fa0c133e608e6842b664b8105f35f30618025cc185b38539c29b60bdb046d876ec6c8144c1a86092502f1830c430ba987a0c16ce14db0ed354306180217dd0a69825ccda820b3d354087b6c2a760bd121a0821243b421541046d8536c3cce0b671bc350d063b76624105ed8539ada830c01126f960047ffe1edb0424855042a761da105e85250629a6163325c085b9ac2830c4920a0c5aec2b761dbb0a6d8576c17b616a70f7d8539cf48317dd14e08ecbc2ea61dd90541821f2c48314d304b989a82f8835b810624826ec3db60b870aca8533cf081444193c78238af0831fff0fbb873bc127e083f0b8f9a6043f1a08f90aa69c402df0308e30bfa8a2a4133557818b6a85502cf030a310618853444e095b818fff9ce04107d4b818f6d88502e7030b4d195354e062a76080705c382f44157216790aca536062afa0a05058d8302c2a55458195f38234af30351010b19566062a8635e8b4c0c534c2d7609bb19e08536c3db61d730e738eb4add030b870fc387b6c17b609bb05538e19af5030c2904948d78ad50309bb0ab387d9c18927b0105a950a0615b61d86be40c534c170e16e71bd9532062fc622faba40c30042b0e1d8705c38536c15b61edb046d82eec12ce09bb0fb38312410920b532600855042be209c90fd89ec0610e20b12ad80c2d3460cd6b018bf6878fa96031ef30aef5cc0665261fb104e458c06189208493e80c8ffc42815d0186008919c538220e6ba80c9d9c2a7d55018f0c82a942e0945018b1988a1c39cd59018f6d82e1c2dce3678b880ca13c173d51018f4e855345421410185528786416095e018b8c85502dc0308211319538063db616db18295580653821dd8b300c534c170e08a70b73856545a221edcb900c78ec6f8e14db0b538a702f8030c491eff82122d8030a430ba95300614e20c710589550063b4215f104e4820a417a158018bee85aec3b7614db05ed85a9c29ce30de9fffc5f7411b61ddb0a6d82f6c16ce15a7186f48ffe3be2297e9effc30043fe2257e9affc234c29a61d2305d982dcc40c209d29f7fc534c18920849053885ec4139215a90ed4856543dba34ff84d98567249ff14cd14a04e3fe3ece24df062185d4a41ff0c010e7385b9c13ce14db0f6d82f6c2d7616db063d831241092257f8aa082fc452ff17b104e44c5fe2dfa087c90bfc300416ce08e70a738536c2bb60bdb046d85a9c3df61dbb0aa08919c10420c48943fc29242e4a27810bf185a1410ca08050ed887d22577f08db0b6d8536c3db616bb0fdd831241092087105f882722437f0801052487ffc3c6209310a98874c43a921fd70bdb821dc2cee1d770f00854043c92094918f785adc567e333f05e287dda567f1ded0fbb4ccfe5a7e2c010aa68c22a5a7f0bdd1baf87d8c3d36159b0af987fcc16561eeb060d87e6c2b161d3d04fe8bf7c707e1db70f568767454ed383f8fbb87e4c49be203f8a668ff7e3db63a4097efc2f742e260c0305018f77c2a9a31df1cf74f77e3bae254f15e7853344dbe169318efc5ab43eee1d9d126f8b8442bb926df8a69876cc3eee24df0f6d85b9c54222ab91bc84937e2fba09a70fb38c37e10fa175305be82d4a5ebf14db0b534dd7e17ba08d30e918d97c2ffa0bb30e9e8306c2c3615f30ff9853ac3d36165b15278238a5cbf1f350aa04d97e6c3e08e3194f8553417ba08d31ccf874f413fa0b230ffe8274c14b60bf304f5826b43b6e1e5d059a8cc7c2bba17270a6d87d1c2d8e1ef504c64e67e11a60a1b0b0d82fcc3fe609eb0b2d8274c3f661ead1be74ca7e17ba1fc304db85d34513e1d3d1d8f8306a513f0bdd04fe87ff4663e1db704d687bac763f15f30a758b5ba663f17dd0f2e82cd42bba172704538536c3db616a705a3821f415aa17749b0fc2f7411a614d30f4d857cc3dd60c1b062d874f471420b230ffe828dc13a609ad0aa6878cc3b6e09650f2e857742e4e14db0e738f5cc18a616329cf7c76dc3cba2eae98f7c2f743eee1ef31d37874f418360a1b0b0d857cc17e61ff30a7587a6c13d6165b047187d8c178a376f05a68d5ba6edf08d30a76876dc5ade09d305d987ecc3d592d6f99278234a6adf3a410f6d8e5be2fba16fb04d387d9c765e29c1043e899be2f2617529d37c27f4178a0bdd19e78238c3d36099b0acd857cc17e61ff30fd5825ac3dd61feb062d8322c13960bab115787ff42ffa09ad0edb8e6be29da27ce94d7c25b410920c270a6d85aea5d5f33730f2e8ce643fe20bf1126982722455f17dd1c17826dc15ea159104668f4bc74821edb0b7d8269c3ece087d1d97c5f7448ce29c10b7e87d4a7a5f08d30fff853b43b6e1e350b568f93c2cba09d30f868594418621e3b0a9d8536c3db63e810b5385bec485f0be912334e0be7f9e14ed0edb878d4779d3fcf9de7878d46f9f1db713e7c797454ed3bcf8aaa829d2579f08c504c24cf3e17ba08d304118d93c3ec61e9b0acd857cc3fe60a8b0fd5825ac3dd61feb062d82d6c2b1609d31f27876dc29da314f12a78ed3c180633b704db823346e9f3b87107d8a74a769f1fff05398f13c14ba33b7057a898643e19)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44099ca09d082f0134809163982d3448454809ba1087b6c6a81500985248306c2c3615f30ff9822ac3f162ef11e3455fc611c61f630fe191602f7e314cd0f7756fc63ee274b0b5f8cd1843bb94bf18bc987512e7e344d10eec54fc63a7a0bc31f3050fc612362ffd2ef8c582cdbe30a0b1178537c618021f912cf8557c63bc616130587856c4180959f1a9c082f4412322c32b8f8c216418b248d0b0f8c28b483e316891ce9873aabde326d30a695bbc6654e2a24a778c5e8c2df617a7150a59bc63f76160704e482d9439a21d78a578c2d9c29ce14db05ed8236c17761dbb3e005b3c6c3c22c00a678c776c768a087caa78dc80417220bd0a278dc80417a178f19a3982d94139168f185c5919c42be60bc31b69583c6112614dea078c76846ecd7f7185ae82b44673233c10af88312418020b4d0aee8a1a4194e15410aed82f043a7617d0a1b8c27e4c4e17d7185dd87eec29b61edb0e7d82d9cb2e1657185a68c22a8ae32367043882722b2e309a73d205a5c655823d291e7d5c5c612ca4a910aca821246da20b86af38c200417ba1ce905748c6caace341412e38821228ce30bdd05c587e2c2be61ff30f4d8586c45cd627186328561284e309650f225f1c629b60b66ae38c77c47462396ea638d51c43df221beaa38c31f481620b4d2c385e1c63fc60a2cac38dc6c4bf621edb0b7d8269c3ece1ef93d2087ddabf631fbb045385b9c542215dd048e974c4136e0bc3046a820b429d6213d0e7558ec6180217dd0b6d85bec168e09a7043e8d04c2c8614f5055a85a0c2a820a210aec5c6c6180216613b5885adc182215e10aa08dc8c3eed76b1be588874c2db628690f6d87eec2dce2a112e9885d54136e703116545f2c63bae74b13258932c617ca4e30ba58c7c243bca0c88b258c7a2c2b161d8b0af987fcc18160c1b0acd85eac888140b18fc691cc43c2216b70626826dc5fa66531163951cc6a66216b73e9887b6c168e52310fbb54cc6189a09b70f7c8dd3afa631ef9127f574c6b06214d2b698d7c44e4a14d3184e4857c42a815531855a85502ca6316db136887b6c64b209c8b498c234c3ffe09ad0b5685ecc2cb94131845a832d410fa09d50aa0538c6102a28dd062d8ab246d0d4631b51883002f46315dd0b4e897a2d46309e1040885502e4631edb2918c269c3ece49d0a118c534c2d4e09a70a6d87b6c2e4e1fbb0b738a8442bba58318b4e82a74742209c8b818ca3743eee0c5b0be2857cc29d6082d0516824743bc63090b3e8c208c167147d1843e827545cbd5bd1846987b4c2eae0a77174c8a6f45de143d186008dc8cbba316e122e85b746100209f30b40826c42fd23af2a2e8c5f842a8179d18af987a2cd3a332f11381527462fba4ed11c7f87d4c29ea1cf5064182bf410f94ed19aa185f72eda308010f30875842d0146d184008246c6186160b0f3087584698552d18bee8534c2f261d932e68c21f418261632a668c29243b5e16b70fcb87d2289a30c010bee8596414b248d1af00821f2e1a317dd0e8c82c64a242087cbfa8d0e44eea21f8d2fc88de42eea31f770e77824fc299e171f28a8999448aa209c905dd87eec29b61edb0f1d85aec2db60c49042482d3460a5455185f885574109233990b5d8536cb8a15151b708823e4e2014151852487a6c133615f305f982e2c2c9625a4b328caefc94a209bb0f6d82d346f214a51916083002e4a308cd1bc88905c544a3ab12700571461776157b04e482fc42aba08490b5d8536c178e0c270566829b4191a15650fd450146299a24ff2fc8ca894482e1edb0b6d826ec60a635270f1d8b44c78a16b918bee85bec134e26333b708c3ea8723154d1bc887b6c2db609bb052382d1c1892084934c89da44ad2169918600829c446ce154104e482184177617750a6d874b4640d769197e998c02ad230c013700830042fba154104309e04295231df104b28cd22a5230b6505ae856543dba5c919a7f8534ad92308190b4053246149208d304e98296c12b60bf30b058252c189623e6b848c534c12521da51ad287b72fe2316130b1957c4629a651110614824a43b4a0c490b5d826ec2b761dbb0a6d87b6c2bb60bdb0b538739c114e1efb0a73994442c6555118fa6828c2ca2349110fff9e904107d5911857e85df43ea549118eae87b72e22322670bee54446a64256e13ff09c784ec226e118a6f938463ada0b9ebb08d484414520c490b5d826ec29b61edb0e7382e1ce82152118aa69ba043bba15950b938536c39ce5410ba08c5654a8234011062485ec4902178118a7a85dd42efa1fd4a408c534c42821d650f6d9e6028023154d34c05ff86c3c208092bf05bf8611a609d31d948f4caafc314d3042485aec137614db0f6d82f1c184e0b87045385654e3c259e124f08534c2ba61d733300859b4193a0accacf0c534c12e649e1b490858cae3c31fff041f547863fb21578b0f0c739c41fe14db0ff89bb862d760848a770c27f44a8176e1862c88d02adc30c010bee8534c9a426321239094584eac26b6127b08574c2b26175305a982df410fa74810e81856543ae670e10aa087fc4535d70e18e6d8276c577e0adb0aed8289c2f8e253ca7b0c5f7492825d610ba982d4c16fa6c01043e5ad8618020b670a738536c17b608db0edd8f502bac317dd05c99ee8410f975618b538269c2b4e14db0f6d82f6c2d761fbb0eed9f002a2c30c010bee87ffc3abe5ba124a098184167a686105b385d9c11ce14e70a6d82b6c2bb60bdb046d8311c2e8e1dbb0aa083124109208610438875b42d3e0c4333605a1863ffe1d6d0b4f8310c4cdd6061860085f74f742087d0b538569c29b60bdb0b5d8776c6c817ba186099b882b7430c010bee8534c3ffe15d33d5082d9c3ece08e70a738536c3db615db05ed8236c2d4e0b870f7d876ec2a821595042487e8410c209730ab9875b42d3e78c1043e8790c3bb17aa1b79087ffca1420c490fd8821c43ada169f26508790cd9431d930ba9532862fba14d3043e85a9c29b615870f33856541626097305a95428629a609bb2c0087b6c12e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57d937c0528e6100256590ff28a374d1d20c5b052d8596c3cb622f10af982fcc3fe60c0b0ad5829ac3d36156b0b0d831ac8fb216f50611855542fea0a752becc2d0416427d98a3ecc200417ba28970e9e828d42e460a7505b182d542bea7d990490909229bb30bdd061a878d42dea68c90e9e5e76629b61edb0aed8236c13761d3b1c29587663dda4408a0ecc2d34544a32a714b9830c415a230baab6cc200417ba08d3047c8308caed257f1053a87a6c13360b21051a857cc17e67d9910f382e2c3c961ccb04d585dac18361f9b05ad8272c2e820b410fa0874f47d023e0ea7acc534c3fa6153f0f7985fb44ece0b670bb387d9c29ce14db056d87b6c17b608db05dd85cec3a4e0b870453876ec7dfe0c492ae09cc0410521770a8acc7bcc2fda77093c109f5c4ea4254992df45d96629da7420ab2cc200417ba08d331cc8555411f20c232bb48238c14ea1e9b04cd82c842be60bf33ecc82e2c3c961ccb04d587eac2ed60c1b0fcd8316c16b609cb0ba082d043e823e8137c08274c2dea0a351707874f2b733091d0e66820b297332ea90ac65ce66180271f10bee58e6645e208f934745f666100208e1189185a029b33091905c882ae2ab3308f9350c5966613da7448a2ccceba43c757999960095fa42dcd6999954c8b1ca933308db0e6d85b6c29b60adb0f6d878ec3d8e1fbb0463820c43dea1f911efd9e3c2b5330b670fb38536c3db608db16398e902853308a729445f2662aaa73e90aba5b26629a61e25049285652a93314d3050e858742aae0c4f0ff785b7c13be1edd0b938229c29b61edb046d8b1cce841771985449e4642d11671986008212418923eff20445ac6617a238913a105cc6617ba08d30ff185f8c3a7a09d30b9193466173a1f130539554663f324270b28cc243c14226d68bc8cc200414920ab10f588ac22e2330a1120a087e22c23377093a909f5c4f7d15e19bd0c82a22dc3316db1d1e987a2ec330801052485bc46fe146199df885a02f433080132f482922d433080105ee9a3a4903228dd062d8596c2be61ff30ad58586c2aea09750eaa82d543a7a15350b4052066aed276e8b80cc534c3c4a0925063782bbc2b2a1e5d0a7682d346b6557e98f6d995c48fd316db16395efa6f0425be98f6d82c9c114e79e8b9f4c2004149215ab0bd5857cc181609f305c58762c151265e98b4488bf4761179e986008874c85d25f1104248fbfc9a6161e9846d8776c29b60bdb05b38569c9ed176e98aaa855d2add30b670ad395ea28dd315ab05d58ca5c2be61ff3060d8316c2b362ce6a174c5fb482817ce985ee827cc3be60a0b0af982fcc2c160a6b0ab58246cded168e995fb87f0c11a617f33d90889dc3fe60b231fc75bda6849253f0a7b4c7bb453827088abb4c2f7411a615ab05d58ca5c2be61ff3060d8316c2b3608e305e187f0c53cd6d69af889fd429ad314db05ed873ec2b4e2466a2b4c30042db616fb04d38550412322466a8b4c7b6c2db616fb04d38550453823492a734c30048f5217650aca8269413921cd105ae87ea417a254f1045c889c284d30801052487ffc160217010f80854443a220b110b8887c442e921617058b85a5c3b2e09570eab87d5c15ae1601047c94ea2af5329c1344459ea618a26d48a3d4c534c2c6634730ad282d949be209c8a9d4c75643ed242c9265485dcc11e60ae504f28a37413ae0c5b052d82f142be60bf30f65829ac17961ef905a699e243f2e3b7b2154828c4186216d10a688225c68962687062b8218c7cc23b28a154c78ec29b616a71217824e2995375c936e4855b4b1521f970ef68275ab15316c52a248a13c29da165732b882d3476f620fb3a1487a6c1336159b0af982fcc3fe60c1b0ea58272c2cd60bab3894964a47cc20c572e24874e479f60be9044b8919c557a3afaac94c2ce43a721d250b0c5c4a617ba15c30be1874f43c6a33b7053a8315c12aa7a29044b9712479f57a298a6985b44e0520c310ed1824ec2c660adb054e8731c13ba0a8d0b065d0a611c61f630ae18748ce05208970be18d7f4714170298bee85b4418621e3b049d9c80429b60adb04fd8301c2d4e1de7061187f6418ae1d790abc8285418b222a7043e8304c44916dc9a8e482f1413ad75c98e7c8225cb8923cfb34b8857ccdfc21e9b0be18238aa3931ef92a248275c3df24808af64c2a543d2a2c010e7385b9c29b61edb0aa3898cc2a9a4ac98bee98ec42a861efd0e7a50b262cc248c92e64cb1cc11b616db0a6d87b6c2e4e1fbb0b738b004a51168c985e185fd29193156d2da48a37413ae0c5b0b2d877b429da15f30ff987e5c2cae15ab0b0d8cdf2b69309d70f7987be49a9209d70ef687e5c2eaa17c312545b5262da20830a6a4c275c178a0bdd0ef6853b43f2e16572024991242b861f6305a68b1cc3bb60bdb0ad38a70494921d3d060d857cc2b5615750aaa9892294930bdd0ffe8cedcc4937309062b509262e460a350f8657126114a67d1041188b4ae8934571062455126cae22c00b224c2f743d36159b0af987fcc18360bab0e9e878d412e9404985ee8238c51321e9b0f1a8b6c2ef131edb0b6d9d622cf131ded23c4d0f4462c672311d205ae26180216e714a987b6c2fc216e117645f6263bba5d89ae9885772db1314db0a6382432eb130c010e70877842a81458984ba855d42d120a890b6082a842d015189852482f7411a61d3d05918200c16b21f4b0465857cc3fe60c5b05558274c104a0c25060a54a26169a62898aee8757416ba5c89af7882722d9131e5d0aee85c9c114e14db0f6d8739c3ece68898ba99fc243ea570898ba999c243ea56089861182fd28113087126985fc262fba14d30ac982e4cb9a177098b6d8874ce84167098bee8534c3c260a13043e8264c2c6573098a698b1cc15c208db0e6d85b6c484614db056d87b6c29da1e3b0a6385c9c3c8e1ec70fdd85b9cd41209c9100882d7415a209dd210482a74101a16330ac687a8c3d696a098b4e8214413ba150d0b46820c2841309dd0b4e8272440220ad13a04c20341719540992119902658e6) (ReplayFast.packedGroup 6 0x85eb90acbbc4d3a152158a6987eec114e37c1050e8587415b94c15b00a8f81c4b6679e51893510563d1a0a510fe085dd2d02b0c010bee873d4826214f4b00ac96cc55e632a71d5857f963a863fdf060085b6c2df60b470eec853d439ea0c612bc052f96186217a10aa054f96fbca0c952d728df02fbcb4de50bee577962ed21dc5042453796a3ca41e50f6d8590c2a863898bcf2c5a743bb959e5a07883002d3cb08a70b738b00453a551e58b739eb92c3cb4cf10aa050796f4ca746516008739c2dce14db0f6d8551c134e4864bd72cb004fb495ae585dd979943f754ae58a6982a3c189e08cf228050b9611c660e504695739611b616db0a6d87b6c2e4e64e58fdd8c08289cb3fc10aee5e3962d8e1ec70a6d82b6c2e4e0ae714e958396a6ca2f08a072cb39c44ed7f659ca187d4abecb1edb05a393d963a860b74bbb2c77742d3a2b66b3b2c301c140e14db056d85c9c2f760ae73ec454d9617ba1f63047182c8c60055d65860d8586c123615f30ff98582c3d161f8b05059dc62d2cb090f05f682e7ae2cb0a9528b2c7a5458021ce70b739799629b61edb0aa398512eccb1fbb04539e8c43bb9466585a3948c2f4cb174d21189f694e8ca1edb05a392192c4cb1f1d35f893da2f8cb14d30579853cc2c654c6599298262ae8cb16db143487b6c3f7616e72e988a842d0cb1ec5318052196180217dd0e7a853d415aa16d52fd2d54c410f96fa58b6d8a1a43db60b5d0fdd96914a20209c8add2c5b6c50d21edb0eae82d74e48963a5bd52827ba874b17931ca15f6963f7608a70b7397624542175a5b0d285984a34a2ef105c5857cc2b561e111d5185bbaa34b0a1104fb586963df246a5177882e2c2be60a6b304482474cd4b0b4d1bc751a96a94a09f6bd52c7be4f9495aa58469829ac2cd615f305f98316c13363a60be52d5c9413ee0a112a5285fb42e3d54a5860085c7cee1242e93c109f5c43db608490624854ec164e08a71f7f95004b6414f258a669bbc480a15725bea285bbc9c4a28dd0b8f8316c14b6095b0af982fcc2c1615ab0535827ac18961f6d0524829d42cea098304b1859842fea0bf50be4824743e920b4d107d98094a8114e25852487db42e3e6fc50b308b1cc2cea08db0b6d856ac3b5614db0f6d857cc17e617270fdd82e2c3dd6166b0e7597314890a1f49048e82d34a512602584ee853b43b3a7cc50ef75bf16998a4fc585a6883ec8f8a39af0ef751f16dd8a0a4904698308c2ec61d233f628274c18b60a5b04ad857cc17e6160b0535853ac13d60c4b304497314123a1f4904ee873c43b3a16acbf62c328c601609ceb762c292411a61e9b04cd857cc17e60b8b0f758316c39d609d32e6287d2439e22f82be62c73c42d595cc58b588747410594cc585248234c901214ed0ef79f9142a3a0a6b0b35879ac2be60bf30ff982e2c3dd60cab0ed582bac2cea1fcd0416874cc2e1209090b58830542d5a16a90fa450d163a461762bea2c5334cf12171eb6a2d774418014d458b448c434151155458469830547cd225b0bca2c5534a48a414535229c5163db6514585a39851695922632a0a2db91418017e458fe18547417e96e458af0830442a8176458af98326aac8b0ca30bb15991618461762a322c7864154a5684ad22cf0f429a56a4584538e7a4b88972458fdd97222a48b16db143487b6c3aba5c45af788de42d88b172704538536c3db60bbb04dd99662f08b1edb2c22c7eec85316845bb6882d64bf0a1758a822c54fc4ece203f0fb35fe16299a4788afc2c200415121689065082b042d0167859973827228f0b080105ee9d614172a17950b57855d42b5615f3062d8a37411f20c23144c5d616850a1f0f314259616180217dd0b6d85bec134e246714e087b6414b216590aa0821f4138215c104898df82ad0b1f9904b2856542b0e0b870a6d87b6c2d4e16fb1c1058a1611f233bca142c7ffc9e0a08770b3795662990b16db1639915a2a90b61d90f769a662890b155530445e2166e121e9aac42c236c2db614db0f6d85c9c3f765288a042c547417c61f32af82c2794430a28dca782c292411a61d5926dc87f14104a0c250512858943d2e1537059b8323c3d5e0a6f0ab787dbc2a920ad30fb487be411f245790e7787bcc178a7cf9163982f8411b616db04ed8776cdc3214db0f6d8576c17b608470b9387eec3bf608c70b738741c2f8e15a70aaa82f543dea0acd14e0855d42e7e1ebf0ad5857fc2be61eff0fd587fac39fe1f7f05bf82c3429a61fff0b7a85974169a52890f9f822fc12fe167f063f87efcc5f21d3f0adf876fc177e17bf059f821fc3bf20a7f0f3f855fc3afe177f065f823fc29fe0aff0b7f827fc2d7e1dff0eae8237417fe1633055f85ffc2c2609cd04df58be610727db90fec5f3e6e2f276e90ad582eac2f5615f30ff98302c13e6159b0ec58a96417ca0815054492de42d9e080105a685b4445fa0c310b40854ec2de21edb3b2c821ba96f308010ad585eac2be60c0b04f98772c3b160a8919f488bf42d016579987185c1a8af316610e7787bcc178a517938bcd45642ded517991788258413e61df30505857cc17e6160b0f65856ac3d36168b05e585a6c12364479179482a642aaa0a751e6482f0c169a3b7b0b6c82fa42a7144798b67855442aaa0bdd053a94ee43a7a0bc305b185a8c186a170d04379f3a429da16910a9c9ac64f0427d71060c8c4e43c5d53b98f1a8e6bc10dd43b99d1e8b002fb730b4d0b6892662db736e191639536e610020a49309c858c43c6209310e988785c3fae1d37045b85edc2cee1d773c9c8582499621f690f7c823e417ba7cb12bb485984437e1fdd063e82f0c3aaa21e70471829d43d36099b0af982fcc3f560c1b0b35873ac3eee08d30a6985e8c3de60bc52638853b43b6e082d3c3893764123a151d0f1b85a44187209d305a6995c414621db3049d858cc15b61ea504338779c2a46387cbc9cc775c2ed21dc50f7c82844a2b21f76b09cd28e4ab314139abb48238c3d3615f30fd585554adb216f53d1c518e612420c78bd1cc200414ea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0fa485d443d420a030ad68597418e62268b0d6c2924408638a10b248758c9d5b082318785dab6180208d32c168550411b616db0eed8536c3db60bdb0f1d85c9c16ce1fbb0efd85b9c2b4e738d2a2a9a8b42b6216b131c6958b42b8617cf3e9682a243d16098b0ac5857cc17e61ff30e658316c19161d4b04e58756c2b3615910eb18f10cc8997d2d840082924fc5a08f1055087d2417161f8b0af987fcc2b561e9b0b0d879d43ac617551c505f8b610020a49175085a0411522dc2ab16d8e342da208313d16c2144141a22a8b516c5a24ab9a158b0be787fcc1872159b31c687f642b8616d10eb1820c43a4608513378560b6180217dd0f74827a42bd21de9046787e3c29da51e533b287b6c2df61f07054387b64eb9a1d0f2c6a85b44194e09790aed828543a7633b30428820c2eb9b78cd2ae6c200417ba16890f458262c2b161d8b0af982fcc3fe60c0b04f985dac18361ceb0acd85eac2d021ccd2e66874f4714215990eb18b5bc509617210f288c3c2b99b08010baa879d4c3e208a10b5082f8c509578cd8458856c4d89a170ea466c30042fba1ce50f72821a418d22ef1175082e2c2f161f8b04258312c2be60bf30ff98302c2c16088b0f458552c3d9615ab0a7582fac2ab60bcb04f58206c2eb61f6b0b0d85b2c12b615913f9a9c634116215b10f0497254c89a1ee904f4877a4119e1f8f0b87853b4a3ca1edb0b7d87c1c150e1ed93626cdb74110a0a150b2982512c89b0c010aa08236c2db61ddb0a6d87b6c17b61e3b04238531c2e4e0b670fdd8569ce71a638d0ae182ce42e7217d921c685862e71b08df0a7689d9ac71b29c1398450e3617ba08d3063e85f0c2faa38c90b9c9803413a6097d04e487ccc123a3ca8b8c6c20043ffe39b13a588733414ba0aa10650879d412ea1755284685f64a91a0c010bee827a42bd208cf0e8787e3c2da214ed04b299d9412f1548d86008550411b61ddb0a6d82f6c16ce15a730465423671423928b046c234ccfa20b3904e98a53c18c60a730ef185c4c16a61d530a768237c53814b0d84008280413621f5538869f43618d22ef105c587e2c2be61ff30f45856ac29d60beb0bf987dace3e9710d8b4488bf4c6ea1e8b04c58562c3b16084d0af982fcc3fe60c0b054582e2c39961dcb04d585dac18360a9b062d8242c13961ceb0bf585e6c2b3617ab05a8879d4ef6a0bdd3806c78d49fea1d3cb006c21442d3a21e5041885a3413b94ff585248234c143230330be187b043ac61e912fda52fd610021681277a85bc410d22ef105c585e2c3f1615f305f987fcc2b5609eb040d8e6c4fe6a5c94b8fac234c3ffe09b10faa8322445061ccd1f8153bd610020a4937ba85a24151216b1247a9b7442d022ea10af98282c11521f4b045587a6c2c160c150bac8246c3c7208a50ff4946243ac548f5840082924194208f105ac87d24737a1f4ab7bac200417ba1e8b0ec5857cc181609f3060d8532c2d0217591c2182d62c6eb08010500826c43eaa22fd0b448c2a43d16098b0ac58762c2be60bf30ff98302c15161ccb0ee5826ac2ed60c1b062d8272c39d617eb0bcd8566c2f561e75052482f7411a61fff343a874d4399a77b50ffe828b4105a1d510eb1824cc2c92171cb43ac2f743c6a20430e9e87c943d220a19150057ed63f6608731aea87d22ef6b0a4905ee8234c3a6a1ccd0fee87ff42c060a2d04168758c126636f3040985f2410322380badac300417ba17dd0ea0826c43eaa15410b44823443b160c0b0bd5879d43c6a1d3d063e821f412b215a304b282de2f56b1fe326c056ad62db616fb04d39cad648ce29c139cc87762856b169d054e827242c660b6512b88b1c4751164b58a9d874ec3db615db04938329c6e9e0c1d0f9696e644ce57f358426858d412e96f3585ee8234c3e8608c306618553c187e083d061e823e4ba6973358f2e827742d3a4335971482722fa6b74651639574d6bbaa1773057282794102a163f241a82f1458e608db29228536c29da1e3b05af9e0d4d46a09b10b448262c17e609cb231ac2004167208c10a9c5a8d6100216810b7882a243d16098b0af982fcc718609cb041785b4410621691059c5e0d613e65fd50bf95a0d6a12a0b62a41acedecc7aa1e3b0a6d8236c2d4e57d4afeac57cc3fe61e8b0fc59c852afab0bc514e08919c3bb22ec7054c9ce643d9629b3041758f5614620c313eeac534468955dd58400829243ac65bd10f4d8566c2be61ff304f982e2c2b162bf0b8eadbb54189a7c992782820542fca5bd0b76ac317c171e1e5f2b6ac300412be1ef323aa82eec3f7614db0f6d830ec3c761cfb0b6d8269c58e60a311f4989c9c14a217c105e28919ab1ab14ed14105a35610020a49040a8a37418b6165b04ad857cc3fe6160b0f4585fcc18962bf0a3aac257cf2aa0be105e290d5418620a310ec889c0286ab1e3b0a9d8536c3db608db0b5385beccaab29c139f88919af2ab0c0104af911543db616db0b7d8269c2a822c731902878ec29b61f470b638299c3dea14d12d2ac30042f460bc514e08919c3bb273990f2c8318497324c558ec687574174554558a69853b45ee544558b1d854ec170e0c39047c9ee5452820a310618853b414a2179f0ae49265487e220430b6882f3af72b0bc516398776c17b615a714e09502429da179f24ca8c30cab2a0a511008556562b92204305e785b44106216291ca9526561002086906348bbc41716178b0fc5857cc17e61ff3058687a2c2b5614eb05f5827ac103617f311419d2c4136216812e4ac24d4d2621dcd0f3a5d25629a60a1d0b0e8313c2bbe2c730f798236c48c209dca84ac7a6c2b3615f30ff9827cc1716158b2f0c5dc562c661f65338ac804415a2080d0fd485eb42b194b15bb0c82a22e62b7915163954c562cb6095b0af987fcc2c161e8b0bf98312cee31551584fa8313484d24f04bc8ad0ee42db5591584ee82d741392085104188e9e42d1a152d10f2578563c220baeb70ac78442b1d4e158fec825e2ec2b0c010bee827a444b14615863d8bf4c17b609e7160052856129a) (ReplayFast.packedGroup 6 0x53433ba1cedec18621e3b0a6d8236c2d8e16a70533969542a815343963982b8439b616db056d87b6c140e1e470f63877ec184662f90eb18748c3b1a1579062c87ad2c2871ef905e295024538209a70ad387b6c17b629410eed8b1caf4871e9516009166410614a438630853d2e48716a7043e5490e29a608330f0894112f8870b8b0ac58232c5de26844ba21c758c9dc20ba2b221c7a6c2b3615f30ff982e2c2b167214b821c534c13ea6bfd0f799560c143a161d0aab87edc189e1fef0b6f8277c153e09dd0ef685c9c114e14db0f6d8236c2d4e0b4736a293b4490c9558386009ca0c148216410448832442d9214d70f6b8215cbd061ef9041857a0e3c76153b0e9d8536c3db615db0b538739c3ece0ca705e28ad0ae5077d0305d78267c3b3e158f0f5b87bbc3df24b030a768327c136268d535de82f148e062c73046d8536c3c76172733819b5243da24d9cbb81c5f5429fa150cb381df9f43b9d470386009f9f43b9e51691d7d52c0ea3ca74650f6d8b1cc178a7420be81c5f7429a61ded3ffe9240c3b7a0a3304bb87be43c220bc52ff25240e18024a030f20873242eee1ef90f0882f143a86742118b1873d43db6153b150883034aa214a038a699d00c3c4a09250547853bc3df25e152601c2f1488417403bc0187844178a1ef928225e00ee8ca423138019800a900715a904e45c00edc2a0bc517d15800eda8a4ed120f25fff6180217dd062a82954156e15af048f82c7cbeca51e4adfec21447e216bfd8aeb87c7c2bbe1e3f0577823dc2a7e1ef932be9a354180208d30a6987ffc13626bbd05cf8733cd7121e1129f28ebec3db616db041d85bec2a8208d1042c993f4e9621e8b0ac5857cc3fe60c5b05b58566ca9fa16330f198274c4df65364aa7ec5d94d1f964fd8fb8829843aea16c50eec5a3f6180217dd0f088ebec3db616db04d3855044b6608d1042c878ec127614db056d827ec180e1ffb04bc82de43fb209a335c88314410fa1d150b11854642b71657d8e67826c4d1aa6bbd05cf858bc3c2253e504768537cfcfb08d3363e85a2440861e8b04c58562c3e4a1e910af982fcc3fe60c5b0b2582aac3f920c15058e896c2d8fb0bdd046987ffc39ca0c6917788cc0c2f160c4b1dd0857cc17e6160b0eb587a6c2eb6095b052682a8c3ac617c30411874f49a3209d2b5dec306c2c3615f30ff987a2c3f162528bedec26d4d1aa1ef9205e854543de61cf30b7999e7415de69bd86008534c3e3e56bd0448832443d9214d70f6b820c48b321632ab5ec78fc2bbe08f73d5ec300429a61ccf0a9f924742c661ce7057385b9c13ce14db056d87b6c17b61e3b0ebd85b6c18f615410a6882684106208511402502f62fba14d32f1e856f43b7a16c30f61830cc146614d704bb9ccf4af3a0a5eb99ec27d413621f5520f69f434185e16890b688762c181617ab0f3a820d43b1a16c70f638536c15b61e3b0e6d8b1ccc7a95e3d86009df742c820891064882a442d921ec90f6b820c43c76093b0e9d8536c15b615db0b638739c188e1cc706539e0f4b07a15d6bc1ed5e7414ad583d84fa8534c53a61eed20f68325c7bf61633054e854348d3a1e0cbbeed5774ebba09f53e8651f7611b616db0a6d87b6c3c760a7b0a6385c9c3f7616e72c8a577763e3a639cb6eed08c453825408baeed5e74fa1955ddba4e96d74b3ba579d0adb5677617ba09f5047b826c43eaa22fd31ba85a242c6e1e8b04c58562c3b1616d10af982fcc3fe60c0b054582e2c39961dcb04d585dac18360a9b062d8242c13961ceb0bf585e6c2b3617ab05a8879d4eeba08310e9d8576c194e58d5380682edaeebb0bdd0b4887b04ef6a0a191abe56d76180214d328ae828742c3a1e1d062787fbc13ba172706538536c2bb608db0b63874ec2a8214d10618856842b19515dbfce82a3c2b5e14ef202e827d4f63a0c0104d898dd42d121ecf0f4585b442be60c1b262e8550411b614db0ac382f14d9314c5db02e878ec3a7614db0aed8236c180e16a7065396354eb6a0c6eb02ec2b841861405dabce87ebaff3b479d2bce82e3c3cbe15ef2b6a55e76189a4784b3ced545412bd479d84fa92c32f73b0c51049156e762da2097904188285410a233b2b1cec7bb43bba7a9d3352576763bba2fd322725367629a608db0b6d8536c3db61e3b0fdd877ec2dce083133d4821443fb209c9337882d743b463d26bb4ec20c412f20c510fec51a76144617d4bd4ecf1cc2e4d5a9d8eee8d8a42e4e0ca70a6d8576c17761d3b2e4ec30c414621f511af85d2761002084d325891ba45ce61574ac4ec30042e4e609d0a6d826845541609d8b938329c29b615db05dd874ec1062085104e482d9475117b1d8f66826c43eaa22fd0b44831343d16098b0af982fcc3e3e0aef04af8733c2a7e176b0e759b874c96a63d4a48ec534c3de61cf30b798733c2a7e308b0b195b876f1da1ccf0a9f9cc54f439661d8b73918763db647e8bd0edfbb42c5e41ed36768537cf7da55cd0ad882b8458e60aaf046d8736c2db674650ae28536c15b61edb0f2e8bc643c7614c70b93875ec3d8e6bad04ee98034153a6715050a9f202f7db14d30434831a45d421e210f2e8bc6458e608db0e6d85b6ce8ca6bad0a6d82b6c3db608c90b93875ec3d8e16e704ee82a74ee2941edbe8698dd2fddb6ced0a6f8534c58e608db0b6d8536c3db61e3b0b93877ec2dce67a9133987f642d3a0a9d1e1999bc2d9db1f2d16398236ce8ca14db0f1383072f1db0801060082f742fba1ef30eac82f1417c20ae1258692334ed5a7835186185a042de20935054487a2c2b161d8b3258857cc3fe60c0b04268542c15160b8b0f7587fac1556159b0bd5879d412aa17550e9e986b49b5a1d2935d68b1cc3dd209e90af48233c3a1e16d1243682724177617bb230a8536c15b61cfb050387b642af209790aa98748c3b460a150eb18570c6291486d842885a7410621e3b049d874ec29b60adb0aed8301c398e0ca70abc88794151a09dcb5d6c236c2db614db0f6d878ec298e17270fdd9803413914dad852482f7411a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbdd2305828042de2093525fa879d42eaa1d3d3f05859442da21ea10acc830bafc176a0b06178e284886669b30eb1857cc9d59460b840085a043a8240bcb505c30043c4209350f3a82554e81617910428855047d1266f0ba05d39cc10621eb50f1d8536c2c8d580bb05187be4d1aa79b337f982edc3f1e08df05f79ac4adfe70801060082f742fba14d30bd19e0d4c886579325fa92ccc2d021e210b78824d4aa2a0bc52b99879d412aa17550e9e827f4cee60bbd0bde8278c2bc617770f9e8774c17a61e5f3c768d12c76f60a310f1d824ec29b60adb046d8221c2c8e16c7053387fec10ce15410f5a9c3cc73660a1505b28f124124609191d3993662e1e717a3051782e8c714215990eb187a842b86165112d08f122cee70c010bee91acc14aa16550fde82adc117a15ef39398573caae615992739859443d4155738b48910ccd36615f305c58c3c466062ef1390a822942d620b1d04c58bd0c3f914e738418878ec127614db056d85b1c398e158d046e87832e4e716d104b2989ce3f325db30aca9c1cc18a209a505528804410621edb0f1d8c1cc29b61ce712c35c1ce2f4643b30a6d8531c3f4e73b304918583411ba158d0f638771c15b60bdb0afd8781c9c2973b38a6982a743d66160ca1d9c27ec180e4e14aed9c561c2f0e14db0aed827ec180e1d3b3b4e5e6ce3b3e1eef23595a6ce11161e8b0aa587b2c2b5674b105449c8542d6215b10f7287e2c2b225e92a359c200418020bdd3e4987904166217310f9887adc176e68d53c1a92fd42d0216f1049a95454178a15b72bc99cccc2ca216d10f50858dc2b324b330e9e85d543cea57338ad585eac2be60c0b05c58762ce4294b33946190fc2e66717dd0a6990f4cd06617a504b2875942c6e76330418878ec127614db056d8221c2d4e1ce70e638779c2c660a9d27c99b8ce10fa165925f85d8ce29a65653049b910ccdb261e330b198739c15ce14db056d878ec160e0c87061882c143e0a1f590f298751288670a490b24821a4768568338a6995d4c2b2a16370ac385e1c3f0e14db0aed82f6c110e1ce70e9d82a9c2a8a083137498764c3ca216330f199b64a87a714d3050a95d4c2c6e7f533769820c43c76153b0e9d8536c3db615db04438739c3ece0ca70aa29e54c60796ed38a6990b4c29b608870e73855143c8a1d93054c858cc3d421e330f289b64a85a717dd0e7d85a1c2e4e0b673ea99e54c637a31070aa28754c190e0905056d87b643d4e1659043e5fd4e538209530f538551415b60c86aba9c7e643c8a0887064382a1c29b60adb0f6d878ec2bf616073b4e5f54e160e16870b9382d9cf2a6310732a9c2c6412260884bca9c534c153a1ea50b5982774126e1d530ece856c42e260c890ad68a3043d1556538ad88749473621ff30fc58ef92d4a709fb060394782e4a717dd0a69820c43c76093b0a6d82b6c13f60c070e738311c398e1de70b1982a749f26087d0bea831642b461d0d0abc8788c3fb14f939b388288c3a1957938a858742c8f2715f305f987a2c2f167214a5c9c5f74538256011233831142cb2317f0ea95b64e2d2230f10af987a2c2a961ecb0ad59d2c4151272150b58856c43dca1f8b17fe97a4e3fe63782b749c534c2a8a1e450b898764c153216330f5082a742e1609dd0605876743bd615acbe49c30042fba6b130ec0832f42b1e71d5346a827d4dc3a0bc52449cdef439f60afb0b7d8536c15b61edb05dd8311c398e153b045385f541862600d13805ac4e100248e338ea8327c113e68d53c1a9910c2d021e2105e29d84aaa2714d3107d995c4186230c70f1d8536c17761f470b6387bd47bf616330ed2826cc45517613ad319e84c60161d231dd95e84e3b9e5fe31dbd8308c3ac67ce30a6d878ec18620a31056885a44b5c61ddb162c82f6c2b9215a717fe8cc0c408624670af9821a417d22434aff1cb1cc17c208db0b6d8776c29b61edb05ed82cec14f617fb05838561c2a4e1fa705b38579c3f761dfb046385b9c2b4e62f90f7a8a7048dc61ed137718272416ba156504ee972442b296ee38ae48bff4db860c23046a8958a8dc714d3261188042b5c70c010aa08fa4c2f8209c912338aaf43f757ce3846d85a9c50fa24670a9782fa43a4a15b135de8e28411aa7ab4a471c200413ea4a63064f9e0d42d021e2105e283004b4c6516331ea8edeccae21e3b049d854ec3a7614db056d87b6c2bb608db045d82eec120e08870b6385a9c3fce167b0f4387d9c2f0e7ba2a8b1c5f7458e60be1046d85b6c3bb614db0f6d82f6c3c7608470a639328ab4c717271e398b5ea94c70c01346a9b874c4c763d51dbd883eccae21e3b049d854ec3a7614db056d87b6c2bb608db045d82eec120e08870b6385a9c3fce167b0f4387d9c2f0e0bc523d1d6e8cf7476ba30aa056e8e14b25600b5d1c30042fba14d30f4085e44e346159521519728c14120ad105ae82774153a163312b8821f440e22466b8d1c30042fba14d30ab28759413920a090b1985a7474f216710610877e478920cb30511821f42f266d210ea950a8e2b2a3a892e51c5a7418523a78a651c7eec2b4e29c139849e8b44022600d0a7e85f5291472c7305f0962749b3960a38400828043a827dbd0ecf8563c3d6e1eef38218327c113e09b1346a85354c8866bbd0f7c82f14180214d339e182b4429a216d10aa08773c11b616db0eed8536c3db60bdb0f1d82cec14f61cfb0bfd82c1c2b0e17270fd382d9c2bce1fbb0efd85b9c2b4e09c9041c8a7042b9257c30f689308ea8463e7904ee5508e29a617a30eae823742c663a790ed282dc42b2a33e31c3e8584c2a461d530bc28df742e0957c385188919c2d220be9198187b042be61e0ab9e1c3004e1861ef537a18773cee866dc385ee85e8c58e60ae1046d8736c2db61ddb0a6d82b6c3db60bdb0e7d82d9c3c8e1ec70b3385b9c2b4e29c12561876342b1a1d230eae9d10a95870bdd0bee8534c3d6a09fd0b4187c0c19061d3d0f6c82e343aa60bc305f4875743bc6206111b55c30e3e8e08c70a6d87b6c3c7616db1cf95bd0e1802) (ReplayFast.packedGroup 6 0xaef213d859842e3e1f1f047b854fc2bbe1ef92a8a8257cc7aa153b0f6d8249cb5764c7b060e509eea376095f0fbb85c7ce8f54c7b8f8e921eae8f71f1f047b854fc2bbe61bb0f8e87be490f717dd0a6991f7458e620fb1dbd995c4c7aa09dd0f1d824ec16ba1d5d0a6d82b6c2c660bbb0b53859ec11f61cc70ef3827243b4a08511d3c8cc5c9f261e7104b88788c10fa0c990b6289ec2a37709f52bce586eed1aa5ebb2bce8257abd7709f50f7c9e874ed775abb060e8249c3db6153b31ea56aee41f663d50f2e878ec13ba14db0b4e82eec86695cbb84008292411a61eed0a769b8ec190216310f18824c43a621fd70e9b822dc2f6e16770ebb87924129216b70edb914ece9627cb10f458262c109a0c4d0af982fcc3dd61feb0e759a4c42b6a082d1aa4854cc1459453b8b3087be4178a55152655826dae27709b120f89f8eac2770ae12d319458afc7709b10faa820b2dc77080105ee9276c3b2a0b950bca87e5410aa0cb70f47826bc2fde161f0a8f85bbc3bde7fdb04348bbc41716178b0af982fcc2b5609eb040d879d414ea1d0904269a4c2ffb70c0139ed85984ebb628dd0f7c82f1418b615f30ad5829d4189a59dab9edc29243cea15ab0bd5857cc18160b8b0ec593512ebb70c010b3087be4178a69db2ceddd2ac13dd69db86269bf1293b76f8b0b3087be4180254db0b9b82a3c2b5e0b6f0a7782ebcaa2a0bc50fd79b2642b0e0b870bc38536c3db615db046d85a9c2df61d3b20259192aa9b70c01052485f7411a6585b3e8d8315414aa16550fde87fbc123e0b1f045e87bbc17de22f104b082d843ec209f30ef985fcc10160a0b0af982fcc3fe60c0b0b0595454178a1e8b0455853ac3d36168b0ba582f2c2e56175b0fc58596c1456091b0af78bbc451ba74cb322d87d2439e208890ad8827e484b60a652c4d9fc6a84b715cf05a885b44c4e64b990bd2876746ba9645b8b5895a6cf0b772730ae75616e18020a490f2085cc43e6209770f5b82edc45e2096105b087d8413e61df30bf98202c141615f305f987fcc1816160b2a8a82f143d1608ab0a7587a6c2e960bcb0b9585d6c3f16165b05158246c2b6e2ef1146e9f26c12121cf10fa49426cad3708d3123487ed444d2166504e982c741046162d0eb182f8c71417c9b85248234c111216b10ad887d2413f2709b04329626e182a1585044989e22e1377f1b284dc58dc2da209652ba95fc6e48d20a65060a8b70c14920bdd04698318c2e661639043c8274c4b260aa905398280c2f317d1b852482f7411a67a4b315582f149fd622f104b082d8413e61df30bf98282caa2a15f305f987fcc2c160a5f0bcf82e3c3cbe08ab0f4d85a2c13d61f8b0b2d8246c5de228dd3a659006c182a1f25045287d2413a61cf10fce94d946baa0bb505a8856b450062dc2a00dc5e94cd560bcf0b689544a9fd7099f0ecf8563c113e1d5935f55efae100251eb05245afae161a3b7b107d995c4184645eb0618878ec29b608db0b539192c89a22466a2f5c594429a216d105688773c91d65ceaa8f5c316c14b6165b04ad857cc17e61ff30b0587a2c2e560c2b062582224136216b10ad88948c3e9209f90e908f18ab9d70801060082a14ff5615410ea08948c2a421d2105909cdaa91d708d3040a87b9418d22ef128048e32417160c4b0af98582c3d36155b04ad8758c13a640851c505cdae14926c6b0fb9823cc15ca28dd14258296c2cb61e5b04ad857cc17e61ff306058582c3d160a6b04a582f2c13d6081b042d8586c18d60c4b0444831e42dea16b10f3187c8c71421f4905498235443e615cd30445b1aee7561e8b04c58562c2be60bf30ff982e2c5096164b0555822942a3a3ac3060a5feae11b61ddb162c8536c17b61e3b0ac382d9c2b4e0a3125c9858a42b2973ab8400854843a4208890b58856c42a5e79ab04e48b1643f762abd143e5e6ae29a616a5167e85e943aca16330f1987a74509609dd0af9876743d362f59264859aae11a6166505328274c5d421e330ae48989aa5570c4d278258aaef156099f0ecf8563cd9570bc52655c3004e9573b7b107d995c4d65663d4bc55c300445e2096105b0827cc2fe615f30ff987a2c11561f8b0b2d8bbc451ba612b0baf87e3c11be6262b595c78ec1276153b0e9d8536c15b61edb0aed8236c11760bbb04838221c2d8e16a70ff3859ec3d0e1f670bc391e8ac2570bc5060085f74ec561d81065e9224aec570c010bee8534cdf960ac30b6187b0c2e7a0abd31ea878ec127614db056d8236c2c8e16c706238731ca0561e810a6885f54171a08dd0b06540ae180215410f5a8e24c11ba098cb7e5c30042fba14d31dbd883eccae263d50f1d824ec2a761d3b0a6d82b6c3db615db046d822ec177609fb04838221c2d8e16a70ff385cec2cf61ffb0b8387a1c188e08670fb385e1c999615411a259532c3dc609e30af198b2c11121f713c6585512c59708b10ad8832bc3a320884b665c7e64a6954ccbaca59932ae997084d20725532ef7460c00b265c30043d026f4abc65c2924142a156504e4857242d3a1f490a94873c411620888b7a5c5f7429a60bc53ca58278c2bc61f3d0ee985f54c696085929a5c25941289634b8bd1820e414b20945050a8559413923c490b4e8cf8c1245794b852c9192ab29708513eea830c43c7614db05dd827243a522ea10b58822243ee23b890bd2889a28c970bc52b005e92e180214d3050e85874189e16df04ef82a7c13ba172704538329c29b61edb0aed95454178a08db0b5385bec3a761f9f2b009012e18620a3105d08afa2df170c010a699da2c91160a1d0b0e878743f6e0c4f0ff782a7c2abe09dd346a9e0d4966657330b9387c9c66fa14db056d8313411b61cc70fcf87be48c161e21049a855043cea179104aa87832ed170c010b9b82a3c2b5e0baf063790174f06a68d50f7c9182c3c420bc5364c8561c2f0e14db0aed8236c3a761541163985e441461488b8bee8534cb01615bd0ede85b0c3d8609c304bb82af4133e175f3c1a9910caf264b332b999a35466fa0c4d052f87be41002))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb873cec85e1af7af75892debd9a94c7aa2a770b4e878ec16ba3c50a1ebc233cec297dd7bac49249abbaf16f70bf6873ba9baf69d73ceb946ecd44e17ed04af5e75e84d20c4d062b5a75e180217dd336b827a4197a09bd0e7b85fb414221dc53b735db5e2fba77030f0659b5eb5ae1e0f0bf6854fab5af5e570bf687c7ce5af17dd3c2b98f5441f665710f1d824ec3a7614db056d8576c11b60bbb04fd8591c2d8e16a70ff385f6c2cf61ffb0f438731c3bce1787344390d5c13ba40e705ae821f4139208513dcb82e247ad543578bee8534c11ba0a9d0b4e9de1c2c6609c9041c87d94751225711049856243d12087d0bc89665c2b295e578afb931ece4ae6d7b31ea883ec8caf1e3b0a6d82eece66a4a57b4e383072e4af744704875495e29a608dd054e9b11c3d8e15c7056d8576c2f760ae70bbd8e3c2f0af75890ec48262411b616db0a6d87b6c3c760a7b0b9387eec2dce6b97056887b4413927b978b4e9728c2a516b978a69820c410a209c9199389012872f14db0f6d878ec108e14c70b93880442faa600ca2cbc7ddc2fda1dd6accbcbec478f20ba4a4cbc5984832e5197848b85fb413ad4197b94b85fb43dda14ed0507857dc3c1e1ff70e7b82f5c3dee6a27254bc7be4d38d729785ee85f7439de42170e6787ddc3c7e1f1f047b854fc15de15df04878a37413da1ced052d8596c29be0bf30ff987c6c2c361ef92a8a87714509e095f05da8798c187220fb1dbd995c4c7aa1e3b049d854ec29b60adb0f6d8236c3fb60bbb0b2385b1c2d4e0a670ff385cec2cf608fb0e638779c137668872e939219c3a7a09fd043e9039cef0e162f33938266419261e02a10bc30042fba14d30fbb9979c2b7a1dbd056185b0c3d860c330519825dc2e7a0abd0507827b439da1ef92a8a8771414be63d50f1d824ec2a7614db056d87b6c11b616470b638311c9de2502b0f408534418c217d523735979e180217dd2b73827a4186e0a8f0627832f4137a1cf70f7c954543b8a0b8f3b73c80a49de156e78a9f87c7ce5cd46e7861892e649ce61e3b05ae8d2dae5cf0c01227385cdc3dee1ef92a8a877143f5e6c990ac39389c2f0d44e7847b8577c121e09ed0e768537c8ece52ab04af5039e29a609dd0eae82d742c6609c904289728c9f2547678a6987be43b8a284f061c82134176a20fb1dbd995c4c7aa1e3b049d854ec3a7614db056d87b6c2bb608db0fed82eec2c8e16c70b538299c3fce173b0b3d823ec398e09bb0bc39a21cba4e48673233858bc590e77870ae98277416ba09c92e518e9e42f627252b233c76e4e64e15f3045587a6cdf4d48678bc882144689609c90af885e24450a1770b7d3c2f74a94e1d3d050d8586c17e61ff304f58206c2eb6165b21d38f5acce4d43a784698534c3f4a41a70b89983c413a61e330411858cc3ac61d5d04ee8d7fc2d3a1f6504e45069e11a614d321538dd6439a61e330452858cc58161d5d0ad6827743ee2169d215182854694d42a784698534c10460c6304e99289c14e554a784698534c13fa1f230eb18208cce4e1fa50649826647b561e03054e87c6c2c660bf30ed98c7c2ce4f14d30bd18e9ec40160ba30b398f06ae64f202b0b898c86c783637f313ac5749e180217dd063e821f4b44e302505fc832643d0217911e7c5249e180214d3050e8587413ba1ef90b938329c9c4f14db0aed8236c3a7646278618888cc14615a278ee289ec2d44f52ab05fb5289e3b3a1db31e935489e2c125fc70fe282cdc3e1e0c8f0b5787abc14de096f0ab785dbc3ede1daf0e7787bb429da1ef92a8a9a71c2f5d5fc7840082f74a98e0a810474853a439d20ae90e8b820dc111e168f04278793c129e0b4f0ba78263c3df214cf0f76853b49d8e150f38e39a71e178a613b26555c71e3b1e0c4d06118d2cc11e609e517448c6ca9d8f16d13e638763c189a75850b3082f1418623b7b0f1d8536c11b616a7395a5f31ea88e63d5107d878ec29b66446aa63c2f7411a67147051e858f42e861f43046185d5c14ee1e770aa7875bc3c3e0adf061f87a7c2c7e14ed05af9b51c49865d47062f9c754189a22f13c4282d8aba8f4547379a5b51eb28e0c4d062f9151c3df26f34a2a3c59843df26caaaca3c2d8c7f4222f132215c51e10020a4936fd87444162217110b0b82c5c2d2e1d9704ab87d5c39ae0ad7213487e5c189a0c570f7c9d61c13ae1eed3a235b11e11ba080d0ac65d11e178a613aaa23c5b449145644785dd827ec180e16470b6385a9c39ce1fe73bc399e1a808f0ca72c4e8576c2f221d3b04185de1e29a608dd215a59e1e13ba0b5d04e4821441062093b0a9d82b6c3db6167b06238731c3bce1f6722035d61e41f63b7b32b898f543c76093b0a9d874ec29b60adb0f6d8576c11b61fdb045d82eec13f60c0704838221c2c8e16c70b5387f9c2cf61e8706238731c3bce1f670bc39a21c890e09d70f769c81a890f089704eb853b4ae0d6887860082b4429a27dd504e4855042d3a5ca30a94830845be209dcab83c5f7429a67e0704ee8757416ba163304e4878cc3b4a08510a948f3ec9f2608b10af9821f43d161ecb3883822243dca0bc521545c41e18021f7104e28b014f7457e0786008534c153a169d0b19827243eca3b892503855043f42464aa503c2714d74572078a6985b44880e08dd054e85a742c6609c90fb2895c458e23b88a203c30042fba14d304ee8757416ba163304e48769410a2152927c9821f42b467bfb0e86830842fa97bfb8bee8534c19661e230fec9a94c3af20b030541858543aa56dfb85ee8234cfaf61e3d0a718738c15c616e30abb82ddc3e9e08ef0e8f87b7c147e159f049f853b43ebe6f7b0b3088bc413e61df30bf987be4178a15f305f987fcc14d614eb04f5821ac161a4cab107d85bd42cbe0c4d0aaa8308c17ea0a2d048e8242413ba1d9d0f565bdee1002783525bd85a042de2093504d687bac8f2609eaa5bdc26c43eaa0a2d30f88b4a429d57d7bae5d9c5ec173d6d7b8f138249c29b61edb0a9d915ee18620a310bc8821447f8e0c00b8bdc78fc399e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x830a48fc30042fba08d30a69941bc18aa0a550b2a87ef42f2e08b70f5782e04108208bd0f5e87c7c125e14ed1bae82fbc2cc24c6f2577999bcfcde1f71337785a443da262730ae793bbc29b615870a6387e9c2b2a1ea50b199dddc3b661d5d0ec982474d88e1ec70ae382b6c2bb617bb050b8272416e61d290e918af9413a608230eb187a6c1336159b20a8857cc17e61ff304d88306c3a9609cb05d58de0a9ddf08bb0b63910dc141166efa739929bc15a214db045d8282295df0a490a698285412ca1d650ab28573c2c661e33054e9e5bc9ce61e0d0b288531c398e0ac70a6d82b6c2bb60bbb0f93825ec2fce09c904ee8e9e470fa15c90ece822c42b864d6f0e7885bc45d421f490faa82e2c2be6692ea6b7d3244e9620ca30ac5889443ac5796f8bd1821443da209c90bdd82b6c3d8e1667178a5f9beccde3a8921978536c94de1ed1292b599be2d3a16a510f28565485021cc6a537c5e8c2b0e14c70fd385654121a1ea505528248a98df1ce705738279c29b60adb05ed8531c3d8e0c7b221b96fdaa0df0c010bee922bc9c5e1ee904f4877a43b021f81065e85c3c399e1eed0a769e6bcd95e6eaf0e7382b9c29b60adb0e7d832ec3db20a0904a985594128979af8443962bc29b60851059d873ec160e1d710f6c8554c11096eaf8a699b2bcd55e09450ec9858cc3d4a336914a15aabe29a60a150eb2855942c660a090b098b4f411756caf8ea2879143ca60953050a87b64caf21704ac57c221c872e0a86a457c300429a60891064882a44130217810aeb820c43dda14ed0f1d824ec29b60adb0b2385b1c39ce0c470e639803a865f14d31d448536c2b0e17270aca8919413b9652f8a69828543aca7f1106425a4be3ffe1e8b0ad5853ac17d61f090f3a85c74195a082ca717d31ecb79e76bb3317cb1cc15c208db0e6d85b6cb4c614db056d87b6c3c4e1d7b0f6387eec94ae26730f2e82a742d3a29e9338a82722d05f15110b0b82c5c2d2e1d9704ab87d5c15ae6bcf0b048275c3de667cf8f7c9b774a90a5bcf8a769a71ad79f091729e782844999d53cf8f7c98f3ee5ae74653deb5f73e149254cf0a8885d242c2e0b170b4b8765c12ae1f57056b823e4f99e5acf048b99b3ce8ca7589266796f5c162a089530db59b3e3df20a1126679375ab59f1609296797f1c3de609d6a967dd194c6ee2c7326675f33e2cc24ccf2a3b9d1da999f1e95307b8b002a99f0c0131879efdc3c8209410b1882cc42e621f310e6482b24166e09770bbb85604d69e15150f4a87bcc39e616f334de5ad3ea69e08f6a5a7c771414221788a9a7d313c11f26d4f0bf69489c17ad6d4f8bee87be4178a711905eb9a7943db616fb05438269c3ece742114e085984d9121f530ba982edcd1aa78352305824d42de243212968821f439ce16fd0a6d87b642b0e7d53062285652989f558f2bc787be4178a608f041885a34d3ca15dd0f6d85c9c134e1f670a6d8a70439ce4f8f8fa994b442ea5578f8bf687bb417ae52270bbc87de42c6e0bc50b68820c43c7614db0b5395d4c142a176539295563e3df25b0f34f287b6c2df61f0705238269c2ace1f673f475063e2f8a1f88bf47c2f14c4ca7a4139479243cd66e1ddd14e990404153a1ce711899b622e51f17270f938229c29b60adb0f6d85a9c2e0e0c470e638259c3ece626533079acdc820267f7118982432c11f1e3b0a9d874ec29b61edb0aed85a9c39ce1f6706538a70458455b0f8bf687bb429da0bd7047c9b8eac61f0c010b208224419220a910b6487b2429ae1ed704c085e04f4861ef939075243ecc1e0adb0f938a74c49821ce7359b8536c298e1fa7319b82432cc1f1cc7043398cdc2a1a090d0f8e9acdae41f08310f1d824ec3a7614db056d8576c2c8e16c70e738311c398e0ca70a698a74c2bae58d50f769803eedae0a9d046e858cc2b1a1eb53bfbc75743d460b8cb3fbc2a743c46150cbdfbc23e497ed5bf784e485a7443c94bf78a69917dc143a161d062787fbc960209dd0b938536c11b62c732493517dea5ee1fc5064787abc2ade1f6f237b9dbdc2dee6ef70f79873baddef52272e728b1caedef16093ac49775ce8c946f78f7c960dcc1ee2c0114e99489cbbad52f7aebb854543d2a1ef30e7985bcc8eed4cf78e738279c503214db05ed878ec18f65c9cb47bc536c2bb608db0e9d9eddac1ef1ce704f38536c17b61e3b063d8ff22eeef17a30f069ee742c194777857796ddaf6ef4627060056dde3e3e53770f1f9cdde17c27abca9bbc78fc92396377ba3287be458e65bd6aebbc534cc8ee16612a3b945dc3c4a09250547856bc16de14ef3c5b82bbaa2ef0c010bee90edc2fba4e770ede9d1da9cef0c010bee9d1dc3dd209e90467832f4137a51e50f6d85bec2f4e17a30f7c8def413b20bc505a15d1de3df25bd6aa3bd489c932d6477bfdb87f5c3a6e08b70b3b875dc3eee407729139165a80ef1ef925815fedea56e16093b5b9deda9f6f0a1118335dede976e17ed0f8f854fc399e1e3f0f7c9cb5a976f0c010bee973949b6e43b7852a85954123e0b1f261b536decb6e1d4f21eb556de15f25b9cb2dbc7be4f7ad45b785b387d9c29b61edb046d8229ceb127764b0dbdd1948c2a2cb13ac482144fee209c8bb5bc534c3c4a09250547856bc16de14ef057785fb4f16d52b78a699c2dc3c4a09250547856bc16de14ef0f7b82bbca44e78b78f7c82f142b2a227326015c2de946e573729138283c3c1e1cf7048787bb429da4a96ab9bd6cdcf66e47378f7c934daf66f68d50e7b56cde3df27d36b59bc30042fba1dc12c8885f52c66f39a11b588f042fa6f17dd2c9b876f49a6f5bd73a9bcb1cc15c216db2d3187b6cc9c95937bb1b8233c39ee46152ece8329c2bb61d3b1fe487b34dc394e3784d282ae2ec6f5bd73e9a8783c2a7e5ddd370e568de146236192d4e528de180217dd052a85954123e0b1f0afb9489c986f5bfd230a9e39413924437856882d742b1958378b938329c29b615db0e9d915eac06f5d9d0b689011affaf6c993beb8561c7f027588bbebdb2642b0e) (ReplayFast.packedGroup 6 0xe8c18fff874542e2a1f15050aac90410be579d06269a3a445e239630aaa820043ffe0b0d54a087f3c18468f41a09c823cc51ba5aa5062d8796c2be60c0b0ad5831ac14ea16f5059085fd416822468e5a0c3004134a0aa566a087b6c2db61f3b04dd85bec134e74212642974042bda1e810bb892d3b9a830c010fdd82dec68e609c90fae82b443f5244f12a78857c419721541046d935a43bb5a941ad5a85b443db6163b0a9d877ec17a216295f20822e468e61da333786f90610020a510fec87504cde27d990e9182c84652e0a74eb20c3004ea427d7120a097c44109209c90af8826a42a821791358c6a9063db6ca418b6d85bec134ee500d920c253486aa63d4c920c7b6dbc01e2418bee8534c3ffe166128dd8217dd602094d70c08284417c22c73046d8736c2db609db0eed9c78429b60adb0f6d8576c17b60bc5059d87dec39f616870ac38531c3f8e1e270fd38799c16ce1ec70b338205c3f7616e70be38569daa027c6514e085655a3024f8f61c08754c2d66163379c0821f43d460b730fae8272410a216a567807ce062fba08fd057e8244c174a310758c070e0629a617a30f29b5604172615930ed682eb4174616330bc6876944e01d5818bee8534c2d9a081d0ec9858cc13661ea50ed2855c42e5a15d5043e8326415061ed8d8c0c24a43a19d1818628826944021e181850a85854122a15154f407fa063ffe16130ad887cbb3d0317dd050882f8458e608db0e6d85b6c3bb614db056d87b6c17b60b3b053d87dec39f614c705b38579c3d8e16670fdd85b9c2b4e71e114e0bc2043da20c510428827243eca17a93e40b920410fa98810b098754c2e060c830bc6792062fba17a3059e8304c14460ba33a04882f3310317dd043e832643db2168317387c206402217dd0a698a7052e021d650b19826742a524f9305b8821f4142617930ea973c062f460b130491824b43c5a1d0ccb80c75942fba14d30b198584c133a1d5327c98c10b36037c650aca7ac0658e608db0e6d85b6c29b60adb0f6d878ec140e1fbb0efdb54055a021fd9668087b44d7fded01989c9affb5a030c516680c5b44129a0830fa80c7d643e720978ea80c55a42cd209c8f280c7764e7320bd8e280c7da4169a53ff25ff9e75ca55615ef0f2f826dc171e1faf052f87e7c2f5e0a570b6287be412be1ef34b00bb803bc0316db0b7dbd803dc033b7b3fd5ad8043db6f60184d3995536c03153b0fdd88c2b2c0317a30b308284415c20be116399b6e4d44e08db0e6d85b6c3bb671d50a6d82b6c3db60bdb0662830ec16760a7b0e7d85fec160e15870b9387e9c16ce15e705038791c3d8e16670fdd877ec118e16e70ad3874bca8aa1ef514e095024c5f246e30f689affd00021ed90b2c87ad498aa158cc000c5f7429a617a30f0c82c642a460a51043e858a43c5277f716215affe12ca3baca5ffc585ca55615b6a9ffc300413ea7dcf0ba2857943bca0be50a7285b94d05e587f0f2082504166217310f9887324159209770bbb87be4e9fe08f70f7996bfc17ae0cc5357f824dab5ff17ed388c5abfee4fe1edb05c385b9c82fe7d7f04a182c64caa6657905ec5d3fe29a60a1105eb8331411ee09370f79971fce4fe1edb05c385b9c82fe7d7f04a18244c16326553058385c1c29b60adb044385d9cd95e1d530ec9831146aa57d7f8bee821f42d4e1ea70a6d82b6c160e0c8738bf855142b2a1ea518de5c5fe29a60a150eb29248282ff14d30b2c85e4c14861d4504438536c39f60b670f6c8754c2c2609051b3c5c9fe2fba1f0705438269ccaa66e32ae3fc5f74d3ca1edb05438269c3ece432114e09fd92b0ff4bbf04cb82a3c2b5e57bf057787bcc58e608db0a6d8561c3df26c98abdfc2bbc3de61ef9364c8561cd1ee1786a5dfc5f7429a6773f0ade876f4158616c30f61830cc29ae173d055e90afc3c7e1ef30f7c960dc180263d52c6a96f5c3c76093b0f768536c15b608db0b2385b1c188e1cc7281587a04b3ca17d513e482432857f1e3f0f7987be458e60ae1046d8736c2db614db056d87b6c3c7614c70b938791cbe7e175f0a769d992be7f1f2d0f5a9a8244d51773f8bee8534c95be0bbd0bde87b8c13c615e30fe987b5c3e7a16bd0ee982f4c2a7e1ef32d6f8783c198a0caf0f7c9f0fc58e60ae1046d8736c2db614db056d87b6c160e0b67065d8321c3c8e1ec70b3387eece71a1d53366587cb415b214d92f8f5f0fe180217a3236f853b43dda63d50f1d824ec2a7614db056d87b6c11b60bbb04438591c2d8e0a670b838311c10ce6ccb05d19540412465ddf0f40874643d6a1705050a890f415a225a0aeefc30042a8217d5052c825142aca09c904288f122b3bf080106009bb7c2a821e21052c85a043a8a09b12df85bb7e10021d41316585a042de274b0a36fc9d9c50ce3a40ad6fc5fb48b6e2766a56fdc37c3de61cf30b7987c7c180214d30aef858cc2dce1edb0b6d9a37c11220c913d215a37e999e1ccf16395c37e29a6655f050e858742aae0c4f0ff7827742e4e08a706538536c3db615db046d85a9c2df67dd70ffb833142bbe172f14e087be458e670d105ec5957e1802779f0b049617c2c820891064882a44130217810f7c8284410621e3b049d874ec29b60adb0aed8591c2d8e1ce706238731c194e29d30a69873b413da76d7054e823742c6677f70f5a92e62b0bf7f9f382f87c7ca79d705f8bf69d194fa3e758937cf5fe7e18022e7b0bee5be7eda620b1530db5de7ebb3e1cf70afb8545c873e1ecd0f7c883ecc7aa5bd736bd9195a873f1ef92f2b9d4dabb3f0ac50462833143df2491f3a8f94794e8ca67650f6d82aec2df61f0705438251c3ece46153c72976742e4e0ca70a6d8576c14ce1ce70e9d8ff24fa3e429f0e679d4da853f0c010bee8534c58e61ee904f4857a43bd21f8104de85c3c3db255b72f8f87e4c16a609450b09899e2be3f17a30f5a92c7c13921565056882d74128a178d0ec982e8a963f08c90b52828242e0a16530ea25f47e180217dd052a85954986d751f8600829042c82089106488575cc11e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x991185ee874f410867645060d624461236160b36f89aef3a22321d37bf06444658e61ef93d20684463db652156eb0604463ed2dda0ff08c95cd77c26d450f6d82d1c134e4ed1340a63846747a08db0eed8536c17b656e8f308c2f14cf9da611840087c8455458611855287864cb09ba11ee088797bb423098312be8754c1836091b05b385d9c2be6160b0a6d82b6c3d160a0b046d8221c2e0e59deee08c7bcc16a60b670fb38536c3db60bbb04539485460419411fdf0854fc9eb21ef305a99b11416ce17670fb38539c29b60adb0f6d82f6c11b60bbb0e9382e1c3b766718e008c5535002351655bb07ff8614d2096904e477f862d4e1efb47707bf8617ba167d053e828131fc31cf92d5a7df87afc2756114e075f86c3c2756125789a2234fc31ef92d8071f862eae1cd721347ef86119aebe0ddf0c7eec114e16e72a2a7af863df2153f0f7982f148dbdf3e18e7a853d43bb20bd90630828842a81c3e18fb38539c56ce1edb05ed8229c3b763866d6f0c5b4477520c30c6f0c7bcd4bc21f6d0487757862be62462caf0c7854162a78b6d2f0c7bcd0dc26e10c2f0c9f3cdc21f9e18eb685fdb73c30b4d32b893845b0c1e9e18fdd82e1c164e08a729488272363c30b9f0bb68537b23c30b6d0edb78786bd92e0e10aa6bb684112a24ff0f6d85b6d4dc1eee1d4508257b5dc3151305d273b8759c208d2c770dcfc417b1f6e18b7d8269c4c66bba139f879b863d2a5448d370c2d1c770e8260c370c2a54d9e1fae18b6d90ee589c1dae1cab082a543d2a2c010e7985bcc2dce1edb0b6d830042fbabce1062a829551b42b160de70fb3851b426e1525727b38658e66570d670c2e2c189668f10af98582c3d36095b1a3379386c2326d68d270c793412bdc4e1846d8a04c50d214db0ed49bb8331c308b7231885adb51c30ca519d8723863cca1f9d0f547c3869eca1eeed870c234c50fe90e184498274bc1c3174d3ef268386111217f90a90bde83fec30801065085e63bec31cf94fb0c2d9c11ce14db0aed85a9c3df6e500dbb0f9d85aec31edb0b6dbcd83cec30b8704538a8442bba14d32e228de443ae62ad2f5b0c7d4c2ea609130b098c6f3e6c3414528a26cd86180216db0b7d82d1c134e4ac90aa0aee84948615d8eeb0c7eec114e6288f6b0c269c3ece3bc0e6b0d4c5418b58d618e7ab3e8429e9b5619ad187b63aac3b2c11079655871b42e9610ac79b8543df224ff0f6d85bec2d8a37bcf4b0c30042fbaea61062a8295562c37bf10f7787be43c223ee4d0b0c58442eea3ee50aa38751c168e1747044a85be429b60adb0f6d8576c17761ce7051d854ec114e2a110add8577418920a29196e7a9862d8afda0d530c7714178a090ec530c93fc770e1edb0b6d82d1d08c28260d130c7f0c2e4a4c80c130c300429a666a5153b82d743aba16330f4e82724177614db061d878ec14620c3113939105308c30c012d1ba4e84b539d8618a6999a9454ee27cf05ae875742f9e16d10b19830c43d3a2f40d030c73d429eadfa1051087bf4bf49dfa18600b5e8413b20c610aa073e861802dba10bee7de8610021f41129175e862fbabba10e7a853d413b209d57dd0c5a0c10f9bba1acc085f73b743173523e866e863de27beaf5d0d1874b089aba18ee78227c15f2a8a0f9d0c208c709db3a18e7882223a743588536a264e862d3a0c0d0bc88eac497ca1774fed0e7684173edda18a66bb6833b430b4d30a17b6863df21e1138a28a5031b430bdd046987ffc136ac7210a718738c15c616e30b698735c2dae157705bb87d3c11de1d1f0f6f828fc2fbe1f690f7cae2842e8a15e505f2b2a842cc2f8a1675092024127dcea1e9508583c45e217090584827cc3be6093f0af982fcc29da14eb04f587d7c145a1db504d672a87b942b2a17c50a4a836543160f6950c5fb4127d92a18b04824fc3dda14ed05a69a71c41ba165eee50fe284127ecca1163992023994308db0b6d8776c29b61edb05ed82d9c2dce15a714e093e3bf1431ef3049f6e28611f279994450824fbd14315c305b16a286119a7465260a62286178af9c10b07b82842cc2a0a0f050ffc8541430b4d2fe391023014308cd1d7d7fc8658e608db0b6d8776c29b61edb05ed9bdec16ce16e70ad387d7c538214ed344471c8617ba08d30fffb27042e861f4304618330c3da61757046b829dc3cee154f0eb78787c15be0c3f041e830f43bbe1f69047ca20844986082f6b1085985bc42e921060788bc413e6163f0af987bcc3d36a42105b17a487fc422c010e7385b9c13ce29530a6d87b6c17b61cdd0b5d831ecd0c9fe218ee2a2f052b81de218ba282f945d321e9b0af9827cc45e2b221060775887c442174505f285b945d32099b05f98752c1396b221060782b14198a8a218a9c918d42c31b221c910a2f05444192218f79858fbc443c2210b1f68886142295c0e110c20043de6cbc10607a908416c61e9b0acd857cc3fe609f305c58562c17562ef122c4690863f1a0c4d2a638317cc06e5bd6ec10c7a6c2b3615f30ff9827ccf88588218edcbcf042ee60ae505f2820542c7ea7c105e2a2f04181e97c167e087be4dbba71d4e7e0c7e3416c61e9b0af988bf4718597c1afe387e34d069a7c18b30b2f04181e22f11fd087be4178a1f8d2a6391023978317c545e0c7be5f381f3c1974c87a6c133615f305f98272d3b81c3c18a7282b14118a17b911cc85e633b831ef94ce08f424181e0a110ee2a1704a89295c197c787e34189a63cf062f617063de6f9c18bf682845ac825158cce0c53942dcaa9c1a31a8e30b93831fff628082f7c3fbe1d5705ab821dc18ee164f0b37879bc183e1cdf047c87be43ffee2415d60820fbed830c010bee82c643a3261e4f360c30043a321e190aa0823448765bac1f46082f1555819ac1842497c449005aac18eacbf305aa02f2c1c92087eeb658308ab0555857cc3fe609f305c58562cee31fcc1d92087ffc10be579d06269a3a445e20b0d6c6085555f1821fff0611a130412ca1fcec260e3d041001f8c18acaa4904170dd8c18bb98308c8271) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd718fff8f54ccde21f8d0e9185d8c18464a14fab8ce54c142a58450bf6855b429da8da104c1be5c63f32deb10eec873ec29b608db0483939a5d7a243b30efc8234439a2333cd0b8c55b4b089c1718f658272c2be60bf304f982e2c131622f1390a739c610020bdd0fff823a429d21ce9057485ba43a2e17170beb820dc111e168f04278293c3c9e094f05a785d3c299e1ef370188260c178a08f90a6987be43ed2c0b16ad882f9429ca16e56dd88543d776214f7066282c3d2ea2c5310f6d87eec2dce0be7060bbfec42b2a1d650ab2858cc13921e330f4e8e1f4636615c317447fec629a60a150f5285a942c6609c90ec985d7416e61d230bdc8772c179615f305f987a6c14b6dd90ddd8c5fb53861dbb1c85887b6c2a761fbb05bd8581c130e0b87045385b9c72a60a1566d8853dc2fdab43143e885d4de16270916c58736c6198a0b0f0fcc91915d7a1d5b1d058a42c43db61fbb0efd8581c170e08a70b73b26c429ee17ed3c04726c62c12d2b10f728bbc4171615f30f65a7ac472a60a155958853b5bd631f99775867ac70142f030f758cb1cc15c208db0e6d8276c29b60adb0aed873ec19760c870e8387b65956209c90e689affdea021fd8e558c23242d4a0a097a186cac70fa2f030e958c534c3f3209650aca854955962f0b16650858cc58e69f6136506b2c62ada0c3975e882c3df7a215b10bfc85984125680a10ff98763c2b969030ec58fa784dc326db96fb0939a55dc21f52f858c534c3b4a09b333c2642c62db62c7347f0682c7de62150ee058c7e34189a54090ec787bb42fda5bcef798de0242ada17ed0a76853dc2f1ed93105248534d2ea2c5310f6d87eec3cf616e705f3b94c4142a1d650ab2858cc13921e330ae487a74636627930fa4857cc39e21e8b0f65858ac111255f10458856cc2a5215c30b48874e3ca6315950a92a14c38a6316db6d48614c62a761fbb0b73a64c3b2631ce51574664c6149214d3531882c3c3d4a16a50b1982725d0621d930e9487d242d62ae310b3085a243d16b83104c56b8c727221d530a8287814d5fe1f7104d48913c47a5a6318524856c5f7a217f9043a858ac3c561d2b0af982fcc2c160b8b062d979c413160cab0b758a3742fc608890b168a7cc771d9c31850890ba4ea42cc318624a90c41091f4318efc9546368630b670a6d8236c43a69f60d218c300459a65670c218c2a9463228610dc18c57cc17e62fb32f387a0c6171627930af987b2c68c5f031c8188763b606316516818c2d34186190318611854e3c0631f6905e2bdf442ada17ed0f7cbbf453fa308cd73087bf463b1e51bb0b30a3f46169aee00fbe8eef443df287d10ec787db4a3761661240461f46119a6ddcfde8c56c5b7a1bbd1c5e0853dbb7a31689263285fe3d7a31fbb0efd8581c170e3139270a6cf462fba17a30ebe8548bc7a33041055c68f472ea284d0e1e8c2a744ce583d184c182e0c4afa0c1b050d8586c2be60bf30ff98552c3d961e9b05e582b2c2cb697514268abb4583a22c7347688736c2db6162f056d87b6c140e1fbb0efd8c4e43fb26bfee0e8e05442c5e09656520856543db616a51ea96bb46119aeb51527063b4611a62c73046d8736c2db614db056d87b6c3c7614c70b9387b1c3f7616e76e68828542d4ab31104e4876cc2eba09d3041185d8c3a468d51046690823b9a314d30aca855943aca09c90b19878cc765217630ae18308c12bea4e1350461346154a1e194da8856542acaff5116398236c2db614db0f6d85fec3f761dfb04e4820e43f224e36ffa8c2f6443661cfb057d8272429b60adb0fc8827ec3ff60839271b65d462b0e0b870a6d87b6c11b616a70b7db6d4658e68ee0cda8c259454e5eb5184698308c2ec61d2346a8858bc2fb21f9904b2a28842a4a08a50aca8a9cc13a615870ed98536d6622e6c0c6a8c534c76521e3305a6a054458e60ae10e6d85b6c15b61edb0f2387b1c102e08c70b7387bd42c661d650eae82dcc131a0c53042987ad302a317dd1dbd8a0b417b21dd90a6d82c642cb27242c728d9465eca3156d62806d94617161f8b0625857cc3fe6160b0f4d8586c12b6257d217266946136a8b110f6d854ec3f760b8704538319c17ce37c162286894629a60aa50f0c85655562209650ab2820e4139216b9055c820a54f220cb30642aee845ebe0b06e228fe14508a31e117cc87e1462b2aab110ab2827243d3a14cd40888784413ba16ed0618828c51e221e8d0fc887645592214d1046d8776c4c7214db05ed8744c108e15470ad387f5577421f74d3c8c534c3c320ab90b5c820a419660c85058385c1c29b60adb046d82bec828a28eac9c8c2d9c11ce14db0aed85a9c3df6bd91b8688919bbb2308d30ed98764c13a60b73041190d13eb23eb110fdd6d6463de21fa51eb882223cb23de010f6d854ec3f76f9919dd4828c559221629162c7a647da228fe0d4c8c269468e609c90ed187d743b260b72c8c8c7ffc1422e8c10ab6bdf853521fe918fdd82e1c2dceffe14d807ba46ee128e11688873a471b42156d05e287ffdc5220b695d48baa44f8ca16e73bc49878375231fff4d4876a4658e6de00cd48c75b43abdea918508bdf8355231f690fff85a7c3abe0b6946d085db4101de2918fb68203b4523d4910b62b42443df251450f6d854ec3f76ac918600830c414620ad10a688cc13a92308db0eed8536c17b61cfb0aa38569c2d8a17dd5dd0853d439ea1735043e87bf43df20bd8e848c3255c12190918e7cb9403c123169528a2b02463db61fbb6a807fc462fbabba10e7a853d43bb20ad57dd073c4776220a72c788c78542aca35f12a8875c46874a1752cb88c5b74132a0adcd388c5c9d8e2314db046d90513f6233b0905446ec463f3a1f48ed88cb005362316e77588c7b6d1621ab118a6996405162316db20a2bdb83662314d3046d85b6c29b61edb0ac385b9c58023552de88ceca42fb28a20ce88c74842f31ed118f6d854ed5bc1cd11f3b0beb843db6b5118b7d8269d1dc19511c088876bbca23172704538536c3db616a70e7387d9caf51) (ReplayFast.packedGroup 6 0x1e3f0a9f87c7c3ed2f328d594c5bec168e09a750307cca746520b9f0f7cb31256c52aa60d194c53343df21e1145307f4a62fbae9290ade82f143ed21ef94a948267d6c520a0f050896c032a530c010ea1853343c223a410f6d85b6c2df60b4779f07a4a62fba14d34b1482ef43dc609e30fb4af8a43c1e0bc50f7c9490d6c521d9edf14c5f14ea020b670a6d8236ceb121ef94a087d8a6178aafc8db14c8bc43eda68d4cb14c2f151051e629860085f743ffe1ee904f4877a43e2e0c3705478313c2c9e1d4f046787e05e05209837a148733c3de60bc54414855b43bda17ed0a768563c39eef3c90fc77d0a62e8a1ccf0f79a20a42fda14ed0e7b833142e1e1ef90f6c873ec29b608870e739babb10531f6945e47c0a780521ccf0f7982f143ed21ef96264700a62ada1ccf0ef6b14042b1ddfc99a118a8433f93f249057b7bf263ed2afc98f7c9d47d13918fc98f7e83263ef930c01059885cc4831e0bd6f3e4d05fc2ece7d7f056d85c1ccaa5bbc98600a8f243df20b310b9896bfc17ad8bc98f7ca2723e793e3f112be6cf262c621e170b5b87da547930bc50f7cb992307937c71046d7f7267752a290dee4c5aec137614db0f6d8739c170e9b00c6e4c31ecfae20bdb04f39f1932b931fff0b4fb3a44e3c1c5c985eeb312513921e3d049ea6726ff0a159f5dd8a59242c1d89c9840082f75cd92c4c90eca82e542f2a1f95042a8565c3e6e1e8f0b578287c11f27f8543e885bbc13de0c4d3ad29ea93cd9308e90f8785a3cf28a9f88fd64fab253b42158f0a669c00bd5938ac90e87a592545918ac9f924bf32439ee0a11602464b26162ebd89044b68b263a1ebbb1057b60b262a9eb248fe64c2d35cec21edb0b6d85bec134e1f67060085f7522221ee904f4bf9243db1a4c98bb6b492389930c010beeb892592920c55052a879543f7a1d97045b8787c170208bd6fa487e35cec21edb05a3bc384189af548efa4f6d25b5c2b7490fb687bbc2a9a5f6573b06dd262beea7490f778553542c1a749ac2287b6c3ada1627474482fbbb693098305a6b9d846b461edb0a7d82d1c3ece0b750ba987d4c3dde1de312be8306c123615f30b05856ac29d60a0b5aa4bd526fa3e15eedaa4c5555ca921f9305f77952610021d6d4f8488bc42cea09350b40826c462fa1d1d0b1672526180217dd4ed087ba413d20b4d1af0b79242b1eb5617f24c260c3edadae0ef24c750d6ac19e498fb18238c17861fc328c46392617ca68d4fb24fde8416825f04eb24c59944d0d96498fb6bb123cc93ac496d70a2f0527e20b4d12b999023b4931555452485bd4fc8a3b2933226292615466644f924c76e567e1b249da24820bba4934b1535de649263ece9110f124c323c3d5e7f850ed7bb1243eda7321774885bdbd893dae15624c260cf011cc49ca248733da891f4498b17ad1263ab2e708ea24c7c7dd74194498e678533d10921f1f0b8fbe1279092098305a6b9d843db616db5a88721270bc2dae0c424c26d4180217dd60088315414aa7bf11f7270127df1208e90b4785d3c9e4a9f89e7388263bdf1396895bc4876543d1ea8a12a526de272f120b4d3b0a65e27bb12bb890f8f93c9557421d5975046ee27071215ef04668891c770e2ae561f08a894b7fa2e915b84828c418a22fa519a360e269e4aaba15ec4c756587e1dd8984fabda24180217dd062a829543caa0b81045e907643ab2b1615d44a46255312ee8974f087b6c2c4e8e88d4c4c2fbc3ada8da104c1baa24169a7a80c8c4dc5c5dd120bef0eb6a3684130678450b7d87e643bb1ee89e1448536c184e8e8984048ea9bed13e4e104c182d359a2196898bee8534c177a17bd0f718278d2821ba898f8f93c95ce120b9ef544fa7843db61f3b04dd85bec3ece0c4905ec87d4c3a0a1770e144c534c3c7616bb0fbd873ec2ff615870b938799c16ce0c492ef2828a418521fb1041487b742b2a0bd10fd6859e43cf20b53388885b64196609b9064c6c2261896cee10b058256c51b9a08984008292512220a890a7882bc48c319f098afb82844544a0bd9061c874141931b7098a698ee1c55ca3e90f384c7ffdd4121745064a82a542c2a1d1505e28571554c21f7704eb824fc2c7e083f0557bb4243f1a0c4d04af9511d51428d090ab6bf023da13c5094684a9425f8118d09977887e2c3fe6161b12bea36854a13156d5cf07142658e61cd9046c8236c39b616db0a6d82b6c3db617fb0503877edb412fa09040a8a375f8120c5b0b2d855b563c215f30ff9895cc3d36161b0ae8827444afa097905bc87f643a46e8a10adc7e8273412b6511778768262fca9a09d0b8bf023d4131fff59f887ddc13ae093f0b1f820fc3ed2ec09047caa02384132c01330eb9b83f8138da112be8246cbbe25d64f604c7e34189a095f0b68ae0249146eee131e78ed1c590e6d7b263db0f441839b8098a8a873cc2de6737773706a0270012090f0508b9b851ca20983652087b6c2a7616d16818600263eda8da104c1895f41836161b048d857cc3fe6160b0f4587e2c2cb60a0b17788a37445e2f4f10557a0f4537e315151600873cd662216e71639aa90367e3c3f16048a42c327e31f6d7cf078fc7122216b121f870fc63ffe90b10f6d854ec3f760b7b0efd8581c170e16e7060b9f195eae21ddf0bef8755c10eee8f10407bebc42cc21f6d46d082e0c4afa0c1b0b0d8246c2be61ff30b0587a2c2a961ecb0fc582b2c2cb60a0b177885f65e9e21f2f1ca98234c29a615250f52858cc11f2f3a145107ebc63ffe3953050ab93c42ada8da112be8306c2c36091b0af987fcc2c161e8b0f4d87e2c2cb60a0b17788a37445e2b4f10b5287cbde9e30cc53b8c6d3c753221fd9047caf5c3c9e3752142788260d9d2184f18a69a7d843ea617530b598c0f3d1e30a111ca9830042a4a0a1565a087f6411f2cf7120a08312410920c2904e4873442be20bd105e096c839ee308d30a6987ffc2ada8da112be8306c2c3615f30ff98222c3d961e9b0aad82b2c2cb617d9146eaf5c43b4a16a50b1987cbc3b6609d30bf1a89845a0d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa51400085a941052652f0aca61d67b6b20b9efdacc7da43df28998edacc575c3c7e15df0a9f82bbdbfd2156d34b28bbc43ed21ef90f08afa6386b3177305f2a956411ee15d70f1f8577c2a7e0b9f0577b05642ada08ed34b2ba1a429bda559ecac82b2412ee1eb75cacc77b5d731d959e8ac8215d82b2156d0bf68c8f43ed20b4d2a63745663bdac1590f648535dd731c159c24ca9265ae51fe598fff82f7c3fbe0b57043b831dc2c9e1e6f060f8737c107eab990bb982f94102a28dd062d857cc3d169f997fcc826d43c220801052487ffde932156d05768757ce42a0bc50f7c8750d2ea2c5310f6d854ec3f761dfb04038319c17ced50172c885655562209650ab2820e4139215c90fa4873c4111215b17f4085d043e5e1681460c878844c721d4d05187fe663ffe169f0fb6b1c833f331fff040785f1416d2db990b4fb1c842ada0a110f7c90504f0428dc94d60a46442b29db9984da87fb5d7331e114c4c6ae672b9209b50f7c878457b320c9549ccf54043f76a3998f6db14c387331d4d56488fe045059bd998fff85b143a861d4d06118238c3d36099b0af982fcc3b960c5b04e5ba6443f9e282d0a6d8236c1776ac910a9d87b6dedc18999c74c8bbc51b42be990ef687bcc3b3e8fd0e0cce10c4154a1e1971e86fa66173eb0e90a9f853350d32ba9956b463a67cd32090f34b2854fc17dae3a8f34cc77b49e0a323ce34cc7b6dd7a1869985cf854fd34d1ba99bb68b60848da29e48f54cc77b43c7daa998f79a54a39533b299454cc577c3de65498d94cf3264136a4f0505a6a726415de1ef33feb87bdc2eda7018ce4cf6c65d7c21ef362e473267483298990ecf7d2663ffe0bdf0fef8737dc132169ed24cc5b7c13bea418c24cc7ffc3cde0b6f0a77b8863313314d30fffb826410661ed70bbb87f7c299a1f6975f0782663ffe1d4d778c87f143d2e0b377d8c859bb3e330bc545f47bc663ffed7190b6b82ddc11defb190bef75c663ffeab19046b879dc3ade1ddf7d8cdc59542229218ed8cc575d4dd19b19865bbbf242e3dab198f7c830051a3208910648826042d8afd19528c87b6c2a761fd0fe8cc7f443c76153b0a6d87b6c2d4ec619470c634663ffe9519063b879bdfb919519c50c87325f231a5198b7d82d1c134eff10fc8cc7da411ee1ef305e285f748cca31630f6d8229c2dce2a110aee8750c674a14f50e7a8d68c16ce1dd905ec8536c2d061efd392163867774217dd052382d1c4c661cf50f7e87f538c3317dd0b7d82d1c134ebba10a7a873d43bb21ed57dd062867c432d9e9400882a55455192198b6db0863c433088f04d7a906384330b4704d3ac063f8331fbb043db70663db615db04d3898cd774270d0c60cc534c3c32a251045985ae328331ef105b6beba34833ffe9054fa00642a9a81e90b938229c29b61edb046d85a9c168eb019ddd0bdca439ea089559b082754c76180198a66ae7a3ffd3dfe979f482ebbbfd30b4d0fb4b9fa54dd1afe98e7385b9c29b61edb0e7d85b6c134edb50f3f4c7bccc285a7e9860085f743ffe0c55052a856bc3fde0c1f0fb4ac58397d31ef34b1462fa63de6efc8f9f4ea7a5abd2e3e90b62a8fa3c7d31d6f58f468fa75bd2fde90aa6a67a3fbd3154d4ef496e9482899de9a8b2bd8a52551ade98a69b37a63c4a09250fb4ad7a73dd20aeeeaf4c534c143a161d0fb485335ddd2d1e90b6e6e7a74e2281e8ecf4c325533d316956bb0b7ba353d308ef0f6fac7a313d32c010aa69be9363d31f694e54747a62e4e2f5f5dd0787a6d77a16b117fe707a639f2082ec0f4c534c143a161d4b8877ba6132a5214cf74c7bccf16deee98f08853343df297110b938229c29b61edb046dbdca34dd3153f0f8f878fd2551fae984008292411a615b1044487a2c1316158b0af982fcc3fe60b8b0f2582d2c16560c1b062d8592c3c561eab0e758756c155620035870b23a411ca0c650432a7da413a61f49513082c742fc6a8e10b168330439a9c8e98524b35a411a5f0e984fca03a361d3153f0f8f878fc173e14df0476b8aa301d3080104448af3c13623dc2cfb4c56c5dfc1ef698bee85b1516221edb0a9d87eec170e08a7063385b9c17ce0c3105188b00588a2c6690fc8878a43b2209dd1dbdad8043d1a08db0eed8536c17b61f7b0aa38569d77420bd947e487dd35ad30a8552b4735a6182a278118c382c9413a6a611647087d234ad308d30b62a2c443db6153b0fdd82e1c114e0c670b7382f9c14622c016228ab784155e162f0ad8b19a42b9208510b148257c2b2aab110611874942f4a1e331f34b558413a6ba692b22719a61392156542288565374d31e9b1cdea29a334d31745066282abdb6229a50c534c200414921e9b04cd8566c2be60bf30ff987f2c3c56158b6234771a610020a49062d8596c12b615f30ff98582c3d16162b06158312d88d3088919058548439e2f7a11cc987d23d0d308010bb98279417ca0815146ea392418b6165b0af987fcc3d16162b0bf9830aceda21f690f7ca6e842d8a320b7ac8a2c443db6153b05c38229c18ce0be7622882abc2b62a0e0f5d4c2e7c3ed2e3a9146e8596c3fe6161b49d4c95f58a01e3a9e3908260c3f06257d05c187be418360a1b0b0d8246c2be60bf30ff98582c3d161ecb053587a6c17961f8b04358596c1416f44978d483135b491c9a9977888bc56551f1a984af823355d520c755c049cb5c121e4c7b1778bd3c4155e16c53317a05435d53baa90b308284458e6090f0b6d8bbc43db6f4f10b7382abc5802f2a8dd54d33dc5802d2a9177888bc5e9e20aaf7954c571507a1b2a98462a8223a55363cf048764aa63ed2e2a9ce54bb2a345536fa56eb087b6c168e09a75dd0a358339531e1170f07b2a6173e88a92e6487be4169ae4a96d70a37850bc1e4a984c1895f418360a1b0b0d857cc17e61ff30f6582f2c2cb690a8c454c5de43ef214f97384858bb21531ef914a087b6c2db616fb04d3a7ca42d8af848cf94c2a54580290910e738cc742c5df7298600aaca42fb9d7298bb982f9451ba165b0ff985fcdfa52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7058fb6bec130e0b0b4d4dfc7ec16169a1ef956fc76c1629a61fff5282828742c3a084f0ff78737c13be1f697282826d58a0215df0ab687bcc3dba172704538536c3db608db0b5385bec3ece0bc54888794178d720a9ed282c7ffd880a9bf90ba2ac414111e0a4f0ba7a95e4131e1f695f028533b620ba2050fb4ab8142d2e0ad74f0287e5c13aebe058f79877b55f919e0584da9a0bcf3adae05ed02a6ae5acf2156d4dec8534d0c0a1e250492853bd6bd18605d37487bcdadf2a3c8ed02c26d544f2ca050a77bcde3940be9790662b15e4155e153f0f7c8784596f1a2058fff87f7c3cde0c1f4ae4826d43ffe083f75cc87fb4101e0cc50f9787be43c22d57977bca46e3880b1fff0fc6b1f851bf2174543fca40143fbe1e6f060fa57243e9a8379042f640163ed214cd0466b9fe5acf2156d4decbbfe429defbd8f7fce9ba43de6b7f90ee8a5be51391b7f9cbfc8797d105197f98f7cb2a63cff3089f58449a3a567b187f98fff8293d4af214cd04c766fe797f2088f04a7a47e397f3b3f90ad78247d23f1b3f98a6987ffd1bf2be79051982f7c3c7e1f6966fc87be4178a1f6d56fcd3edc141dcdf9cf5c8267b1bf3d4f9417cb97e411d20b1761bc797e629a61fff48fc87894124a088f04d7856bc3cde14ef0577af9e43ed21ef30ab69e2db23f31fff647c87da53df21d950b4782c7d19f21f1ecf7ce9be42e9e151f0a9faf9e43de6156d6b7cfaf852df30bc5613c8b1cb4df30bdd457c854f42e3e1ef34b14855b42fda1ded2a63827db15f3d2f94fc4a42e5b7b1d2f984daa8be5c5f3d3790a6768be7b572156d5f3c60be610021fff0440832043a6e08770ebb87ddd19f3be790f79855b52c51d4f98fff87e358fc284f905a6821db09f3b8f90474b0de371f31fff747c82d343cdde8f985a687ffd91f31fdf05278207c183e95c95f3c826d5caf1a0f9ce888200381f3ca410fcca6fc472660965634c67de63bda153ef7bcc7ffd1ef21f690fef63de63ffed7790fb48737baef31fff55bc87da43cdda7798fff82bb526f21d5f4a0c87bc43f4afbb96ddc6ade7eb22d500e5bcff065eaf2ccb8f9bcc26bdb5b20aeee9bcc26d572b19379e35cba9e42adae098e1bcc7a3dcc518379d8449a3a5fcb1bd7985ee874f414360bf30ba582f2c2f320c78fabcc7a55d9722c00eabcc7a5536227c64f2bcc55b5d731a57984dab39c38af317dd0f79877b502f20bbd683c9d403d2f317dd5d5c87bcc3bda817905de9d4043c1e989905b38fe048c618179d35cb6b63fcf3091105eb6f9e63ffeea7904dab69e51cf2c501063b639e63ffed6796280821dbacf31fff7314b140417be1fdf0f378307c39be95c8ed3cc7ffd8a021d56f53cc7ffd04f20b170ecb8255c3aae1f570fcbae56413ada279858fa0f6384f383c93a80609e63ffe8c790b1887f5c3a6e08b70bdbb376410ed8c798bee8534c3ffee6294d5cb81e4177a1ee304f185f4c3fa617770fef854fc3a860bc50f79877b43aa6d079cc4cb1c4416cde079860087ffd25729fb904a0831dc12eec1d8cfdcc7ffd1f720c1f048fa0f631f731fff4f5cbf6e4107e0aef73dcc7da4299a1e110f7cbbda3f7730c5b4dd09e743b7730a490469856c56b2208890b9282c943d1609d30af98224c19460b8b05adb3c43fb731fff05e2bae643bda1e6f0f0887be5e582d50172dc9f195248216e6f2dcc7535c371a5b9860aad644115609b16af06e6e616b6175b0fad857cc17e61ff30f45877cc10561f2b7874646e7f832e1b9c58887b6c2a76ac91046d89c74ff55deb9cba8856533d7314d30fff828cc17be1e3f0f79877b4178a1f690f7ca54a34d731ded53f471ae63ffe1cdf6d6c8577b75736965537476ae74fd2a418cd5cc7ffc2d3e1eef04cf82a7c3d6e1d9f745c74ae629ae8238c95cc7ffc3f6e1fef0e6f85b7c13be15df525ca3685b5b1ecb98b73b70643dcdccb9c58887b6c2a760b8704538319c17cec450d25cf1404133e0baf054f87da5b5c20b4d485c7a2e7ffd290b90fc682334113eb0893474ac7632173156d405c825bd8a021daec05cc23e51b4216b70f7782ebc2b1e1e9f0fcba88e42c121f690f66b1ce4193e14ed75d471ce63e5ae3390ee782be5d7521ef324ed85d14198a152f6298825943f324645634c78ce63b72eba90a6985e8c3de649db0ba2833142a5e1ef9629887b6c3f761dfb040382e1c164e08a7063385b9c17ce083960ccad8e42d4a15950eb2858cc2c2635fb7308bb80567a21523163982b84163232bd0e6d8754c15b60a45062285e14190e6caedb1cc534c139215650aca87a942c66175d04ee96f3c2b39da39846985ac4194a08890f45857cc3f960b2b062d827e521c23960d11ccc8f5d751c2398577baea304730c010fff829042c8215110448832442d921e170f4b82d5c11ae16d70f6ba60e42adab83904dab1403707308576c1cc77b42bad9839e81c85de43ed20b4d3d218575c178a751ee81ce80e43f1a9f190aeb680e77fb20a570aeb823353e31bfd984faac224d1d2b1d904da93c142bae1ef30fb487db5cfb197d985a6a7c63cfb315170be287be50fb30a11358c7ef6629a6cde96decf2fa5b6319bd98bcb82adc2b5e1fef058fb2fa43e3db3d9deec85e5c156e091f058f87bbd07b3a7e90ef687c7b7bb3b1d90b188785c3a6e17b766ecc59dc3aee16b7159fa626533b21f770f79853343ed2fe1148f0a5583b3b3154d4f8c667663bae17694c7085b6c3db616e744f46c76786b2fed90564825dd43b31eb760ecfae6503b31ded047b7fb6629a687590f79b9b6418660a330a6b8267c3bda1f690b6287be55531e6d9c36c87b2572b20856c36ce6b6413be0a9f6d6cc77b548319ad9f96ca1265bfd2cc990f088767be5b3156d0ef685fb429da323d0f768767c175eaa9105e287be5f6b2166105f082b8458e608db0e6d85b6c3bb614db056d87b6c17b60c3b059d829ec2ff60b070ac385c9c3f4e0b670af387b1c3bf608c70b738569c3dea29c14fac82d34df159f598662854bd09a21fd91dd491b8c3da2) (ReplayFast.packedGroup 6 0xcc54ba8b14c4115ec5e58f6d87eec164e08a70b73ad8e50a4a2e38d4f2c8bc42f6a087504f9877cc2be60bf30a75827ac145a090904d67fb97eeca093edf72c20041492a8e50f8087444162217110f8885a5c3b2e17570480b061575ca1f976de28275b75cb09b50ac1895f43f0609d7060d8286c2c361ef30af982fcc3fe60bc5053585d2c1796165b7472858243ed21ef94964a53942cc626871bc487ee329cb08d305a6b984418ae15550bfa9f9143f46d64904e97a396a32e9628d472c2f7411a6be650b1e87d0c11860cc3053b875bc3c3e083d061ebbd94181e88650b1f7bd962c12b7650f4f858fdeecb1ded79f46dd96136a163f0f7987da576ca1f8d0626b984418bdbb658eaca58a5fcca156d0a7682d7deaca22f17eb285d8c3d3664430af982d2c3b96c3c0feb2c2b9413ca0be5040ab05c4d3a21e8b0af9aa703eacb09f30ef985fcc2be60bf30ff987a2c2a961ecb0f4d85d2c17961f8b137eb0f045de20ae504f29c8542f72a0f90f78822242b628a20ff32f07a50591be658a69b19943c4a092504d7856bd830a0983057782f143de61f690f7cb7ae38ccbbbc504daa509560caa86560c2895f43f060b83060d8586d54c215f30ff9829ac3d36086b0b2d8a375d8ca1f1f4432857dbd8cbdca50f79b91943f1a0c4d45f487da42fdae864f232c7da52c521ef90bf6bc92415ee0b4d6d24ba197cc220bf6d432c27dc2e3e88658f7985fb52c51b065840082f742c12c3a50eca82e542f2a1f95042aa16142e3e1ef305e2bae95974a1661063a87da43df29fd104f7b8614102a2ef127e282e2c50827e44f5d2c55b4169a9b18e5d2c7da4169ae61104f7b8614189a2ef112de859d3874b0c010beeb06141306257d0fc182e0c2b060c1b050d8586c123615f305f987fcc2c161e0b0f458292c2a961ecb0ad5853ac3d360b9b0aad8742c2d16094b0ba582f2c13d6081b042d87e2c1596165b05058bbc451ba22f15e528315414aa1655045e87c7c3de60bc50fb4a58a43df2156d0a76acaa5e9e20bef6924853942dca84a50fc68598c189a084d0af7a8294f0b5bca5d652b7297b6321f690ab6b8ea3594b1ef36a5287db410022bf10524752962e8a14e50b7283314118aff24c252c20041492e7253a58a7c94136216b10ecc85a043e9209350b3a87a843b9a277cd052e7c942de21cf16f927fc963eda1ecd459277c963aa2bd78cf92c2004149274b104d885ac42d021f490f28824d50449e7258400854242de2317d0b4087d543d2216755470832b410260a2cc592c534c3ed296290f7c853b5e492f9250597a5d458a621edb0fdd82c9c114e16e7060ba14942b2a16a50f52ad8e42c661f8d0a6eb76430a4baf850a697e496169a08010469a18942a1216f10e78bfd8462fa16810ae487d551c4a2f290f4887b0551c20a3904e9af444630217630426875431c4b0acf4ba8b14c43db61fbb05938229c2dceb638c312c2004149274b104d885ac42d021f49049aa08943ca20aa90b569a71c3b9a0bcf0626859d3044b08d3647087aa413a60a930bce887cc3b9a15cd05e6859d42ac61f32ca12c200414920c810f18824c43a62c1850fbb895f43de60c1b050d8586c2be60bf30ff982f143d1614eb04f58596d0f8a96290469855b429da74b10edb85ed410ea082d04d685ab4145a17b30a998fb030f8b459705a6a2fa3778bca854de276f163bdad9d8cde2e2f143b2a1eef40bc87c7b178bf58504c1b9ee42ddeffe90ab6a76142c1216c50eac87da5fd8a0ae505f28205451ba0a6304b1b08e414b6165b0a7682fcc3fe61ef9064f82f2c2fe68e494dd085985638a152f78e2c56c5b8d1b1c58400b03e43b9ec1c57b2485a03838b08010e90918e3fd8bc2390f79853b43dda0c9f5822beb139d8b158705c385e1c29b61edb0aed8236c2d4e16fb1639af643f58b0a854ca2b4b143df2de010f6d854ec3f760b877cc885653a58b166170f49e0d5198a152f0f7ca5d458a621edb0fdd82c9c114e16e77ec26331610020a4905ee8234c2b62e745047287394d3a2cd610f458262c2be60bf305c587f2c3dd6164b0f158c82ddfc2fbd10402a64442fc615fd0efe8274c3cca0c730fa4856b4155a16f104e685a0411821fc8f3a2f558410021ee51778821a41716178b0fc58312c3df297516298857cc17e61ff30b05856543db6162b0b4582f2c2eb60c2b1cd88256c2a761fbb05bd877ec2c0e16e777f08c82c1402f97104028773ce6321d5176c26651629a617a5050a8785412ca15650eb28773df08a152f0ad8b14c43db6153b0fdd879ec2dce09c90b19857243d3ae2450b3082f8458e608db0a6d82cec16e215290b4882144113ed5612b298308c5de20869040c82e2c2be62434f122c7494a012f445177882e2c2f1615f305f9858ac1796efe15818bb613e88b0c15045582aac2be61ff305c58562d67424cd0fc22c534dd08a9b854422b7803d08b14d36298ade15108b1edb0b098c773608b14d30662854bc3df29751629887b6c3f760b27045385b9dfb0aaf858eb2858cc2c269b855bc2c2b8458e608db0a6d873ec16ce1d53062285e4ded821ed8cdc2c5f7527221d53062285e4c2f0a0a450eec873ec29b608870b5388094d95dfd858aca85a94169ab638cec2cc8f4173ded8585eea644471420bfd063c7d617830a16ef0b8f87bcc3bda98990fb4b4e830b0b16ef0b8f87bcd2c52156d0bf6827dc3ed29fd105a682f14bf8e1de570c2c27bc189a63a4e0c2ffa15ad0981858577a9ba3fd0b0c01062087b242e2ed2b8f742c534c18660a330fab859ddae51b685f17c8263bad0b08010fffa0a14110216310e9b822dc2f6e08770b3b875dda50aca858b5b853343eee1ded4f8c74a16136a8da10fbb855b43de6b3c8c142c30043ffe808504a085cc43e620ac9041b831dc12ee17770fb4a8764136ac501047b855b43de61f6d05ebbdf242f8a16bb0edd8536c17b608870a7390c84b0021f930eb682edb010b17dd0a6987ffdb60a15bd0619828cc129e0bdf0fb4b37e4136ac501638285d150e09))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5910bfc856550a4a1f2ed53ac7ffdd3221fcec53ac7ffce3c20bc50f7cbc9243f9e1f7960c28260c1706257d060d8286c2c36091b0af982fcc3fe6160b0f458292c3d960a6b0f4d8556c17961f8b04358596c141628dd49cc8292411a614d30fffb0ed42cc20a1116398203c11b616db1778bd3c429b61edb0f978561c16ce1fbb0b739f1950a4a15950a9287a942d4a163304e4876cc3b261d2904e98754c3e9208230ef18b5843e661dc9547070ed75b6a282d0a6d8236c1776ac9151cc854eb5b6b1fff0fc6b69249429f5b5ebeaa56d415aeebd4cadae96d429deebd4d2daff2d5456a09b5665a87bcc29da91b50f078303d722aced50bbc87de554c29fc8c8dac2f7411a61d5905e2bdad43e8608c30661830fc107a0c3d7f3287de5dec9f6b5cd5aaead5874aa4b90bbc87de44afaf24971f885f3b756b08df71f8a4ea3356b17dd0a6985795722ac1850f718278c2bc608df1efeb6843456b08f95c8aa7de43b3dfcb58bf682fb5996a1e9f0ecf823e53789ccb58a9fa22a57229f4b58bee8534c3ffe17430b6187d5c2c3e0a3f05ef87da4d6020a0f047cb06155a6aced505c18560c4afa1e3f592a8306c1436161b048d853b43df215f305f987fcc2c16175f0f458292c2b5614eb05cd8556c3a16168b04a585d2c13d6081b042d87e2c2cb60a0b71f8b26a451ba22f10a7285b94198a84a50fc68598c109aa0a51805830bb5a6bea9904cf734d629a61fff7aeab24d418660a330a6b825dc2c3e0a3f05efabb54141e17695530828454fc1c9358fffa78d43f6e0c4f0bf78737c3dbef295576a85de43fee1f690ee2a2a633c6bce35771ac7a3c3e9ee0d4e71ac30043ffe8a3504a08532439920cb7063b82ddc2eeeaed5751a87addfcf29898f51ac23dd54c21ef3628a628d63ffeb8350bef87f7c16ae1e6f040f8307d5daa080f05b49c7842f8a0a110f7ca3725086a15150f8aaf725fd220c49042487b6cfa018435ba90905059861b835860087da5ffaa16410448832442dae1ed7401a858242bae1ef9553087bcd0fb18035e8ea8545bffab1d590f7cbdf543b2a15af0f0f8747c163edbd8fbeafbb552faad7d58a8fbaf532fab14d34dea87894124a1d6f0477853bd3dd28184cdeac5b1557a9ebd5847cae45357ab17dd0a69af75429c61ee304f1830fdb6321ef34b7ca5045a3aa1e0edeeaee4543ef2cdd55b6ab0825f591cdd5c45487bcdf591f5d5840087ffc3e0215110b0b82c5c2d2e1d9704ab8755c3eae0ad75c8a85de43ef20897776aad1243f2dd1d58fffabb54172e0cb70f4785fbc103e161f0a8f823e551c9eed584dabae635dab16c57b6a73b5629f21f8360c27db5611f2e6d4db6ac767c3ed2c209662479b5617ba08d30fffb8355a5aaf2d50ba187d0c11860cc3046b879dd16a9f2d5e0c28260d25a9d2d58b6fbca5325ab0c010fffa335412820b310b9887cc429921cc9063b825dc2eee9594c66ac7ffdc9aa0bdf0f1f87bcd41a9e4d58a6987ffd61aaa0d50f4a87bcc15e614f30fef82d5c3cde0c1f57f4858cb61ab1fff041f8575d0309e0d58aa7b98a341ab0c010fffb59543f1aa75504a082cc42e621f310a648732415920c770f3b825dc2eeeb594d3aac2f7411a61fff60aabca5546aa1f4304618330c11ae8b558eb78787c187e083d061ebbd943bbda3558fffb06141306ed550b6482d5c3dae9f18f6aac7ffd92aa1fdf0f378307d552a257d063a8306c2c36091b0af987fcc2c161e8b0fc58282c5de2de94e4aac5f7429a6b9150f718278c1066a2950626ae84382ab17dd0a6987ffc2b7a0c3305198535c17becdf906268297c3ed24736eb2ac5f7429a61fff4bca856f42e860c3305198535c12ee0bdf7742b06141306c255592acbbc43f161ff30b0d895f59bf1c255cf5c8267c4afa0b830ac187e0c18360a1b0b0d8246c2be60bf30ff98582c3d160a4b0ad5853ac1736155b0e858252c2e9609eb040d8216c3f16165b050588bc4169a1f690f7c96a642ea6ef95526487e4c2ebdef958a7285b94198a08c50fc987db5094a175ecbcac5f7429a61fff794ab0e54177a08330f6b85ddc3fbe750105b38536c11b60bbb1be087be458e60b4d236f70e5618021fff52ca82504166217310f988532439920c770f3bad657830a09834acae0a55d7321eb6d2cac7ffd952a1ddf05ab879bc183ec18504c1aaa544afa0c1b0b0d8246c2be61ff30b0587a2c3f160a0b177888bc5bd2b1fff0f7ca1a5549921d5f665087e4c58e6175305b38239c29b615db6ff061a563ffe0cc50f97b328458e6939175b06aa563ffec294e54aee4542d9297d8f94ac7ffc2aae1fb70e6f8277d7229a295e2bc8767b852beb990b4f60a56170615830fc1895f411ee0c1b050d8586c3c36091b0f7982f142be60bf30ff98302c2c161e8b0525856ac29d60b9b0aad8742c2d16094b0ba5827ac1036085b0fc58596c11d60a0b146eb145445e22ef1458a855b429dac9a97a7882edda49214e50b72a12943f1a0c4d04268598d414a15b70fb487be4a1358b158fb487be4169a9d150662824dd082a727f0f6d82e1c2dcee7c96fe46745610020a49526487334176ee5110eee824743eda713b7d889aef38a2b0bd70bb485fb57791b9158a69bbf94143a161d04ab85edc109e17ef0ff782b7c3dbec185728282e0c2b061f8312be8577c18360a1b0b0d8246c3de60bc50af982fcc3fe6160b0f458292c2b5614eb05cd8556c3a16094b0ba5827ac1036085b0fc58596c141628dd400aa70543fee17690bf6a30543db99c1591788bbc5102ac415460ac5c9c114e14db0f6d8236c2d4e16fb4924710563ed21edcc20ac5f742e4e08a70a6d87b6c2d4e1f676b88bb583102b156d0a76b26a5e9e2155f6924853942dca84a4c00ac7e34189a1f9f0fb49d254924defe5c7f285a3d9fcba5795b4263f9617ba08d35f72878f439c60ae30b718735c2aee08ef0e8fbfb942b3e093f0f79b8f942c1e17690bf685f152bc2c5c8f1f2c5824178a0b4d0fb487be53392156d0a7687bb51b421f5f04c1aa794def6) (ReplayFast.packedGroup 4 0x160b0a8b8795c3d160a4b0ad5853ac1736155b0e858252c2e9609eb040d8216c3f16165b0505b8fc45de2c9a9146e88bc429ca16e50662a12943f1a0c4d052b87be43ed248aedbfac30043ffeadf504a082cc42e621f310e6482b242c2e0cb7063b879dc12ee0b770bbba07643d6e08f70bf6853b417ae0bb762808260d052a257d0af2b8fc35bebf5f50b6f823e5e529f5f58fffa97d4183e091f058fbaf534beb1fff7a5ab67d429c6ebd50bef767d63ffef5b50eef87f7c3aae1e6f040f87ffc3ab28a750b4fa07d43df2bef4c0fac7ffc178a083edf7ac7ffc107e1fff05768750c3fda1d5f040787845aef2aa750fbcb0615aaf21fff74bab8bd4198a1f2f6762bb2e5f832c531429287b6c2b2a153b7cc878bd729ea2ef105c585e2c189615f305f98582c3d960bcb04adb78043db6153b0fddb0e6329ebf2c166bab964411a69f750fd287bc54ef2b9b952dcb68e44f120a4906518224c14e61f9d0fa485e2c3f160bf30ff985cac18564370cfbac234c3ffec5314ba8aac443db615950f19854ec2dce17a50ab2a14951e2209d304e487cbc10be0ca30ae4856c418461d256ab09551574d208ab065585d8c2be60bf30fc699e043b9609cb198e735d63ffe0c5b7ddc857cc3d16c5314ba89a7443db616e772c8856550a4af1c50f977a5d610021fff05728279417ca081547248a37414c60c5b052d8596df77215f305f987fcc2c560bcb0bf9830ad8a62975160e28c82c3db616817bd085b9c2e82)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa250b1282a5c3d2e0b37064785abc3d5e0a6f0b37825bc2ade176f0fb7b78343b5e1cef0f79823e57c1a098305c18560c3f06257d05e28306c1436091b0af982fcc2c161e8b0aa587b2c2c56174b05e58282c3ed296290f7c855b429da1eed0bf6821bc2dee22f14c86b94343c5e0b4d5c8679436100215b13a5885fe42de26c90dc86f3b158bcac530cc86c33143c5ec53151e8a5d443db61fbb0efd8581d14421fd90fd1bb405878216cedf06fd9452c51de0d84da873bc3bda0bc54a88738379a6a156d6b0682c5ddc69d60d860087ffd6fea0c410b20854442d921ec905cb82d5c11ae14d70b6b87b5d0472d839042bb3b541706158312be8575c18360a1b0b0d8246c2fda14ed0af982fcc3fe6) (ReplayFast.packedGroup 1 0x1fff4646823a43e1e168f04278293c129ecfe4c646c29243ffeb88d0b1882d243c2e1fd7043b859dc3aeeebd4dc46c292411a61fff670687f14104a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 50 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 7 (by decide))⟩⟩, ⟨(sz.holeEC 8 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 12 (by decide)), (sz.holeEC 13 (by decide))⟩, ⟨(sz.holeEC 15 (by decide)), ⟨(sz.holeEC 16 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 20 (by decide)), ⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩⟩, ⟨(sz.scIncC 8 1 (by decide)), ⟨(sz.scIncC 9 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 10 1 (by decide)), (sz.scPropC 10 2 (by decide))⟩, ⟨(sz.scIncC 11 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 3 (by decide)), (sz.scPropC 14 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 120, 145, 155, 169, 183, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 183 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h183 : (2 ^ 183 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h45, h65, h85, h90, h113, h120, h145, h155, h169, h183, h193, h207]
      rfl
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
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b72 b77 b84 b91 b96 b103

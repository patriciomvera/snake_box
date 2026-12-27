import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 83022322917507)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (leaf 92919001325701) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 1155085) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))))) (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 114908697059469)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 46732801187861) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 117110136348821) (leaf 122109329903209914249134212)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571)))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837))) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454287) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 87046200935750735069642768) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 128759233702949702855835786) (leaf 103915460010125))) (.fork (leaf 130303739076749) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61027123585067) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 65425170161687))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841255) (leaf 135802505322675)))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129)))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))) (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))))) (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 40136939708425))))) (.fork (.fork (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)) (.fork (leaf 121509793800333) (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))) (.fork (leaf 139035177109791426989293708) (.fork (leaf 61028197556295) (leaf 43435743043599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327135158341)))))) (.fork (.fork (.fork (.fork (leaf 64327135158293) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307415701) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))) (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279)))) (.fork (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129722695761)) (.fork (leaf 62129722499121) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))))) (.fork (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 139104933028069))) (.fork (leaf 139104933028021) (.fork (leaf 139104664461525) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975031351) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 140204310323415) (leaf 140204310192311)) (.fork (leaf 135805189939383) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8523833451)))) (.fork (.fork (leaf 8255332459) (.fork (leaf 8255332411) (leaf 8255266875))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980599019) (leaf 16980598971)) (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816699)))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (.fork (leaf 4292897) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4309325)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4473255) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))))) (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4489693) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4456937)))) (.fork (.fork (leaf 4473321) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4489729) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 13691347020)))) (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 112161729380396) (leaf 117659287601196)))))) (.fork (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046)))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915)))) (.fork (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 1794115) (.fork (leaf 1794243) (leaf 15033172035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 117661435084876))) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))))) (.fork (.fork (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x29791ffe565944bb01d300ed40f2e03d0a3d1c1e9c2000a8c90488452f23ffcac9a88b7048f01d200ed2077c43bf01e045db751920910865947ff958250a2c051803aa01dc40f3007c903e501f440fa48fa703ea03eb81f5e563a241d87cc8567137401e1ed632052f233fcac56224fac350a5f429f029fc213a8def43701149682ac297d0d8c86860356812e814becc6304eb945d008820f9f451313a489844506c03db32a487bfd4ab414bec0cc42d802d581e1e8f9f45130297d13ae0441274913088a0d807b647bfa7eae54942979aaac8b462b0223a5ea9dc100509128fff2aeca1054110c04460447012601d5e0ebf43b103b180eca07662711b37b914bc8a5f42d802d580e948eba467f8287c182c224f43632363d968c86860344010c80d4006ad0355012e8162e4fc302760289889a455bc0ea504014244a29791ffe55ba445f011801d1e0774077d23bf80f0455bb42d802d581d9e877a450f8297978680a5f69b021818449ecb4642190275c144c46c10ed94cdd0801483b1ddd0a5e6adb21fe468c151a614bc8fff2ad7a1f811f8e0fce0e495464852f23ffcaaee55a8462f83fe97dad51921ffe559907fb83fec1f7e0fff2a9381fa942980a5e47ff8194019fe2b3c07ffd300852f3544c14bcd504052f356450fb233b9a8c9557d241d82979ab12546447ed21e4516bf4d7a14bc89cf027401ee514be84ba058b811041efc214c03d4b3e6a743c29790b60483b07eb03f68648b4f0e0ba8865a47ff82f3c0c240616061781d840fc40ffe03fe355a50b6055589ca10a5e478fad0f4a6c08606241d8297914be8fd7467f8287c961e044104eb83e390a2246c51ecd05b003050fd782ea3542caa8685e802f4818481d8c0eff03f103ff8aa460f1f641d83f5d08800a5e452fa1450687b40ba1ffe553d43af03bdc0f4007dea9c10a5e6a9c23cd81e9e323aa8f304016a97a20b80ee807822a91920ec1ddccf8e9a870fff2a9103fe81f7e07e02a9181e39aa4c8ace92d90fff26af211003f5423faa7b41005aa328415075781d94aa34c83b26e8075aaa81074a8200a1751a9ae0a5e6a7b954450fca3046a8c9550f641d8fda852f3519109d0483b0f730a5e47ff822181d1e0e97075f21d840ec83241a8c90a5e47ff953d91d5e0774079b01f781f7e87e203f28c11aa0042b3a6cfc853008028a5e42ea23ffca99e84e82a72a12f812fc074d076b01e640f4007a243d281ea24ee43dec1ffe54de43af03bdc1f7c4d621fdf0fff03de23b6c0ea0040142ea35345151c0a8f07cb83f38970a8ace90af483b26cf87b987ff951e4a98c54c8430901d881dfd51dea6c08606a98b07f9a8d304016a61220baa3c4297914be85d4432d23ffca91485e8066783b180ff8b110241d8287c449e8fd7658781b191b1c8f8e43430343c1a9c06a42a5202c5ca8e8044104eb95265298c418a14be854002a082c5c0882549946dd236ec1bf609b644cb54918200b26410dd886e006ff01c60136cc36320350dba46dd8375808b4845007bda137203bc194014bc8fff2a4103afc19fe483b050fd1dc8200a297919fe483b050f83058a2e4875a420acda583d24a34877fd46b87e301ff8a7ee3fde08028a5f453f92d110dc00dbf06ff01c606c9f065e90764d9f1ddd0fff03af03bdc1fde8ff62a2ea3bd80fbc0fbe03fd120eca6be297a0800d452420601da00f3407a6241d83cdd9ba00f0767cf538a85d3a1965a81685de0318018c40c640c66076381e000fb007e602ed1510c90761fb214bc8a5f467f92d35168c05b005ab01e410fec8a1f0653a1b491b4e86d543420343c0d140d07034b01ab00d800d9e034a8ded124ae0432187a92f00097409d710a615084a83c86065dab40d92a0da18180f7cca9228270f8f858701fc5769e44b52a0903e3d11cc4a9210d6bfe2a28b21b800dd80def070f81ca094a2116a0800d4004204010281d5c483b03aca194014bc8cff291fd2d785d3b4fcd17740efb07e314fdc1e3cc83b26e80fd6a41d83f59a7148b5f970753e143b803e581f2e536069f2a23f890760a5e43e6b3e3c19fe0c16050fd13883c4320ec0f9a85b09ab353db4567124e490768a8603055378820021221a7868817022e022e81dce0806020301dd9a6c0d3cc0767216c08bad350e134e53c8434201b15127c345c0d2453c445a34bb28437b171852f34ef5150c0fb667c7833fe929d4df50c0c538d03ed12ea5a76088fe04d38297919fe0a5e43280287e8a4c297914be8f16425c8893d19fe05140362a1a100d9a0a5f443f8275ca732900742e7039f90e808dbb0370037ec1b7e22ac0f5d0a5f6277a1480130e1f6c6399a1ee50dc01f41438101c140b0d3fa6a7124dcd29262c44291fc297914becd9f45a3016c06cf28a1f067f83058097409d7051350fda9b021f6914bc8cff299e524c852f2297d0fb48650067f94d75a678050d050b01e250f8284b929b1a29dc0a8006800803b143c0e809ff603704506852fa275c161f1e96a6b74d6219ff4c8a19ff48fe14bc8cffa55d0489424c01d327564c44014bc8fff29a5222dc1dce0ef603be21df890760776458b93740634f4bb60802848947ff94ce9105c092f074781da81df48eff241d83bb99ba00ecf452f2287e957417510cb48fff299422f3c0bd00cce07a381ff190760fd7458b94bb5142c0a5e450f83c7d9f71409a1ffe531f47df03fbd1fec483b03f4b49059b9b48fe14bc8fff297e94bb5142c531343cd01e8590760f3766e80287c783c2979a60cd30b47570df380eb2cdd0050f8749a984920ee7c642b380ca0523fa4990fff07fd81f8092d88ace0328148fc0f1c8441a0410fff02c311210a5e252f524b6216289b443f7a162e0b16241d937ac7e7c3ffc0f42c83b058b8f3787ff94b84a5ac876803cd01e851e8e483b079bb37400ca0523f1e0f040047ff810201d5c0ebe43b0819409076523f249e337403a4d4b511dcf4aba0800848847ff94ad9168c3f5c295634ab908b8045e03b801df10efc078128ba01de55d8e3b2e4369236990d080686036b036dc1afe0eda432ca189489d8269d18af0fff295721dc00ef8877e03c0920ec9bc34ab20ca14aaa159d3e4a0ca04939052fa3ffca51a8a8603ba03e580fbc0fbf43f101f940974529b456702d38161ec1ca0fb4cdd0058b945d00f128fba42d30297d134e09d702208ffeda1fa85118a290a5f42ea219691ffe483b2929949b1179e0c2f077f81ff11faed27d022083c7d0a2940fa08820a5f425d02c5c13ae527303faa2d588d8c8b0e9ae905a61d4201fc114be8f6642900261e008c3ffca4ce0eee03f521fa6926c3ffca4c40efa07f7948fe925c122514bed2554497024bc097409d702209350d168c3a8403bc33a003b6548fca483492e1ffe077503f023f1c1f6cd23f9f67523f901304419fc90a5f47ff811049a86d02b27f202d181f4c078e428a501387fb13e603f4c122514bc8a5f432d23ffc11fc0a1f28f422d9c0b680668075d83cfc1f7c0fef43fc03fd80fd2cbb245a302d581fcccba729018eca0765cc517201b91a305d8e454724b6a1b4908640684025d0275c1a8e06a8036281b58937207c54288914590dc006ec038101c140e5a045a42e8a114014f409ba07bbb3c3c217e0c57660087b0852fa1818181c224f659f81b191b1ccb4643e2a1a181a1e0432028881a801a9c06a42889012e8162e09d7228b21b800dd8045a42280137080ee3dde1ffe51dc43ea83f180ffc0ff747eb2853014be84ba04eb81106828c1001174e8fff28c8a25dc0978097b074b03cbc0f3407a147a703cdda3760a5f68e322d18144c2040421913e549f34eaf69a8684321b27a36fd3fe006e006f781d00213a100710a6495983030297d144c51b2022091305168c0b5628d8879ea4210f2782442297d0cb28a2627ca9465511cc0c8f137621ab10d5a86ae434201a180d1406920369034b81b5c06c20240a329d118e0590031c012410b3885c40cbd0a5f43caa275c162f413a1ffe517507fd83af81f4c07e003f52269ca2f0a24f46c72343c1a5e125702770297d144c0a5f44eb811049a86cc22274914174168d42aa9f228b460220cd5e84d3d17285ab113126a1c100114bed149475383ab80ec80402020281d6509740b1704eb811047ff68b4605ab01d714298515043632363d0d0c0688035681aa809dc4f9a261113a4809d80e9f674393a3c95241eaa449e30f9436a21a200d1c086f0cea0e9f82ea21969a27085ea033303f6914be84ba058b8275c0882448045a3141ad9f228511258787c8852fa12e8a1f80401452fa1751a2488a8e054781044104e0bc602f303ed9971ab247022082d189f22cb0f9e710a5f65d4a2d189f22d0b1430312c3c0d8a8d8e436421a101a1e068a0349034bc0d12125704ebd111a2780400852fa2898a1fa0f866881a10c8a20c86e006df837f80e63037a0e80100723a507ae82002e5bd120c88c70232872b187641106860c122514be8659432d21468146c0a3707cb81f359ab28b5605a30110413ae0b1703e833e45a1628606060701b150d8c8d8e46c7a1a100d0c0d0f034401b480d4006ad0358036bc0d544fc3027602898a19e07c065540323c9684c52126b19128432f514597b2406e00376022d944248dfb437f236ec1b7c070a0d4221340792a283a1ffe04ee261113a48a15492574697234bd0d0c0d0f036083638a1628fbf45ab141b28584893e7c8c1001174e854402a303ee9897e1f0608008ba747ff942790a88054607dfa2d58a0d80fba43e0b3ebc7b7d3e450c0c224f4362a1b191b1c8d8f436421a100d0c0d0f034401a280d2406b106bf01ab41a5e0daf035501af80d1204ec283c942059f340b17274392c3c3d5429791ffe07c643de32aa00a4c058d2550053aa28b21b800e040705283603ffc0f628fff2740141201fbccd5542c34c0ea7cd4e8f82ea2196918ce063603b201e041f5e07e503c8b3e450c0c07b444c38f7354bec297d1ffe5059425d0ffb852fa3ffca0aa84ba1fdf0a5f47ff93ac109743e9a9f340b17274387b28244b14598e4e06e00376037be548417511b748dc646dd8371c1bf6073204dba26d9098a8b021ffe08fe2819140dd0c2407f827da0ff787ff940b90f920fbf43f14fe487ff81fe81ffc4fb41ff5065a47ff940910cb48fff033203ebc9fc83fee0cb48fff2810233380ff885b09b6f0fff27cc1350d0b600fa6052f23ffc9a868b4602d8016c80fa40cff052fa3ffc0f6284ea27f312ee014bc8a5f47ff89dc81fbccc2204c3814803ed886e0038101c141c3e0e8e27fba29980a1a07c6638ab3fe0161d36321fff3fd61ffe3a8443030893d136e86c546fda1a101b7606cd06dd135550b0c07bc4312826e89f3618b61baccb48451f4fdf42d813ecc9f6e4fb09a870a5e452fa1e440f1a078803c501e240e940ecf26a1a33fc168c451c43c2a13a864ca0b17273da18184298228f045b2797c08b4844c1ce7236ec1bf6d34a0d8a8d8e46c7a1a101a1e0688034f035580da40daf035544a382210f1f8244a12600e9485b09a87075803ba83f3a7cec3fda7cc429790a4c08e6225fa1b010d8286c2434201a180d140692035881aa40d5c0481429d2c8ee54942b3a6d1d2e350b601e2a0c3026fe14be85409d3d0fff077b937107f7c297d14fe4c22213b0b469b3f0a5e450fcf85a7c6cdcd82210ecf85afcb8d87ff81fa91f6c0fd703f483bb81fb5392214bc8650067f920ec806e3b28278433df01fb539420ba8865a67a8a17a818ce0636052fa110409740b1704eb9350d16ac0fee63461151c5d8e3b2e62a621b490d080d47035401b140dac0db724dc81f210a220f7e67ae2a6006ebc196508b484502787842fc89d80c57432f230d80f68a7720fe50401452fa17519e6c8a8e054783e5c0822082705e301798971a8b5607ddb1a308a8e3b2e62a63145c088206d2425d01a100d5049b903e121444e08d2ea516ac0a5f432ca275c088204ba058b93aad0fa0c68c22a38bb1c765cc54c436921a101a8e06a8036281b581b6e49b903e0214448a2c86e003760116908a00f6e6787842fc18aec4ec032f230d81eaea7721f3d0ba742ea93c2d09b84bde0cb2865e430cb10f832ca3ffc1ff60fa603f0125b19dd286c54363236390d080686068781b481a9c0d2f0352036bc0cac8655492b818e00c74065e511b033b8190e064510db0137009c81ef214be89d7022093ac89db88d9e46878369c0cac865545d3a7cdd0c748622174e8fff10a613b2d0dac86840369019590caab6e5431d016180bc08c8e03e3314590dc13afa080285d447ff81ef121ba8586275f21b801b7e0dfe0398880f97fb329921ffe0702038293abd13740dba46e3236ec1b8e0dfb03990d4f83d8c297d0a7c4c227cc10fff23418e5fc7ef43b1a711c297919fe0a1f201b8eca08a8e125722a6210c8298a0a5f674ea29f89d24401e14be8a26261113a1c1ebebb2e436921a100d5049b9274821d0198401d060f54c516489c914590dc006ec070f81ca01cad1c0e14be852004c3880f90dc04d554f431e42852fa11384ee4852004c392fd852fa275c0882351d2737a29f8200e87405db801b807f6cc4bd45bf07866734a285845bec51666114a4b97638ecb90da48684036281b581b6e0ba7432ca18947f6cc4ec062ba1e150cbc861913b9217810dd88bf60323015800dc04c6944cb1600852f2f96c1f6c0fd703f481e700eb2324525d4b39110b0c0b169c4f0b46272023e9c7cb61f3214bcce3c42740fd703dcc297914bebf5c07db01f340f380fd603ac9389911fc04ba050f853147528900743a021b801b7e214e20590edc09bb23f3e14bc9d84067fc80c8200a12251ffe0414020a82218088c088e03a401d501d7e876203b281d989bda8b4626fa13841159cf96e14bc8a5f43ad22d580b600eba43a5233fc143e3b2e5006912f08d1806d2436aa1a100d1406a8034a925b5086404ba26fb126e40ea4851189a50a5e4274075082c3137c4162e1d6a159c0b161af40eb7a41d875aa41d936943ad429799bb2875803ba83f1c1f9c0fb665c6a16c08ebc1e2a9a86c5d6452fa2c5c097444c42066216983bcc12256220378726e7224bc1dfe0eee66ba03b3d0b6004409a8706509b990b5f97654dc903f4935d2406535d09b584dc243fc83fd80f1a85b097654db745a3016c09acc07881b722285808820a5f43c2a13aa6b9c297d9ab24daf478fa12e408800b1710a64d51a5d33350d08801e4609128498076301d980e9485b002204d3983b30110669cc2d7e6cfc3ffc0f4407e09b3d04419a870a5e467f925b16f0e4d98450fb6e587ff81e399b2804409ac10a5e47ff82d180b5a0fe75b72214c414cd35f20cb28fff062701ef1137440d6660901b350d9c8d06434201a180ce806d606db104bc32f4196572fecbf8209801b390cbc868606db412fa3af0a5ea6b4120ec9018c51c42d80db913e160f0e43c89202d6b4b12f616be35e83b090a5e42d811d7878fd264452f43fd890772eca92d88ace07ff81ff01ff60fef269c87ea87ff83e990fac07d9976504014244a1bb01bde8ac214be8f1f44eb83d998d1a86f246f3a36ec0dc006ec045b211693cbe044c739d065a47ff934e50ccc0766078303fed14be8b17025d448087ff931c89a5e851603aa01dc41e5c07c903e9331e252243ffc9a54876503c112d347fd42e9d1ffe4d2245dd02eec0ec40efe25bd0ff7852f233fc14bc94c5268aa13a0567c8750052fa3db809740edb10a644a28200a12259a06844604470207842984d0a665621b800dd8116208b08dd64376236ec0dc00e5f2643cc9887ff931dc9982077c077d01e841f4c0fbf263ca1b800dd80def038101c14429846a407ff83f7999dc078e624cc97b852f23ffc143e3e60045b33330999e86061127a1b150d0806cd058f1337c99b21f1a161c4c0897ad08e6064792aa064929bb20802c99065b1236e908400dbb06fd81c48136e898e156d0fff235d9063c7f3c495d0d2c8d2f434ca1a101a1e068a0366836380db2224f98f504014244b2ec9117c08bf023001da80ee8081f02090124809284ca903bc2853014be84ba265621b800dd827720ed90dfe038c01cc6349c297d15ce04ba052f33269142c0a1f0767b135934168de646df037380e10353f113f4c9705874c8c9feccc92852fa1818144c4c892644017511c4e0718101f215c50bf42ada6f0e4c7d1b728ecfa643a1b8263f417511bfc071803988ff640ae0857144db21551fed41baa2ad412190de4c55d1bcf0b0e91c50dbf98e94b5114bf0fff074792ec875f41c600e632ec21ffe0586263722c5c77d429791ffe4c62427402c5c3de417511bfc07311fec817b1098a13661fff31821ffe4c5f458b87d2852f2297d1ffe4bc0058b83fdc1d7c0ebf03be01e841f4c0fbf02c5033fc1fbccbf8262422858143e050d03c721f1913af2efa09dc0a5f47ff930940f1c84b805138297d1ffe09d725df01f190f788a5e431281498986c224f931906594362a1b191b1e8684034301a200d9a0691035681b700d54062d527da311c0c8a4b8e64554c1d492bada01cd1c37bd0df086e0037101cc6289c297d1ffe09d7051312fe40f8cc516437001c080e0a4c0e884d065a44c391c5519be26fe449e86c5434201ac40d9a4c00451d03ffc0f7889ba0312818b50f6286183fff0a5e432ca3ffc0a7487bc4312814a5924413f25f8c1b591b5e8684068781b341b1c224f72ff4bd6451d12fad0d0806c51127c42687ff81b3472fe860603d8a261c407c89b74370037ed0dfc8702038281cd81b760dbe038301c2013b6297d64cb263a852f23ffc979e86840358814e90a4c1ef21ffe0d07034b0351c0d4c06c511278e5fd0d9c8d9f434301a201aec0d66207907bc87ff82c5c7fd412258a2cc9830370037bc89326db289328def437c21b800dc407318a474ba965c187e9852faff64947e8571453d901050aacc666974ccb830f9b0c168b894b83052fac99497268a7e02a00401d1cfc874043a0a36ec0dc006e206fd8381c1b7e073107030853a5c84297d144c1e5c92d509ba1a9f07ae8324449b8200a17511ffe0a8e054783e5c1f7c07e0452fa12ea00252d6c96fab7c2058b92d0115cf2dee96f6cb5214bf214c96f307d5969744c14244a297d0cb4851a051b81470124e049503308df0809740b1704eb8d9110dc00dcf037501bb00e0a0736022d32d7c45b415c5932090451c5d0401422a2103867b6227e09128a5f432d22d9c0b6804ba058b92c8996922e7e0b1317860a7c0a5f453f9014a5a241f600ff52d1e14be84ba94890e5753583fd9a5870a5f9cb7a231cee14297d0a82de5213feb23213fd467b1f3d0489432d22d9c0b680fbe03fc83fd80fd28c161127a1b150d8c8d8e46c7a1b210d080686068781a200d140692036901ab41a5e0daf035501a2424ae4b1e052fa1104162e09d7962b065945a302d581fcc88e6064792589950a44ad194f45e4472ba1cb51b7606e006dd4a3f82d44b0d851344c182002122114bca24f4362a1b191b1c8d8f436421a100d0c0d0f034401a280d24069a0358835f80da406da0356835e80d880d2f035c036bc0d5406be03448495c95b6847104730237c081a858d02482118872de841c25718534429d429790cb285300527827ec4344865e466b8ca782002122114bc865947ff82419090288360206a2138084a4abe42980293c149c065e424822318093804ec13762323c0ca205c6066f301b40c520c4f22480b078eef2122114bc86595127a1b150d8c8d8e434201a181a1e0692035881b480d5a0d2f06d7814e920840a3b032f289382484893d0d8c8d8f434301a200d5a06aa02764a92820021221908aca964213023fc11be040d424821070a68c10010902a68f42329de084730323c88241ca01cac072d03a001169116c90072528a1244094422b68a410488452f2196508cc4a620240a1a491a4c8d27434201a181a1e0696069f81ab01aae06b406bf836d80d6440702533214c0149e0a4e224a019790920bffe063d016e1122501903c188976136c84c673250a5e432ca11980902c6bf43492349d0a3c06840687819790d640645052f214988d7e9042895d0489452fa126914ae04ae237d0542837001bb01c3e0728072b01cb40e811c0e14be8b1704eb811048ce528f60802ca370ba9040142ea2110420d286e006df837f80e3007317fe5040142ea23ffc105e04be04bf01d341dac079903d001e890f4a07a8020802098178e0bce24eea181893d00489452fb20ec449e879c4362a36390d080d0f0349034bc93e08b4602d8016b816ac0784479f2ded108640b17025d0275c09b28dfb437f237f90e008dbb06df01b801b8e06f6038a039f81c4c06ec039681c68200e045a445b2159815bc8ab642bd011342264174614be8b1724d2a29ec0a7c37c113b9a446c26cc297914be8a161e95b20ec143e050d025c81e710f2c85b0933749d593b549a5641dc969852fb20ec0f388b17051349a585a31269c14bc8a5f467f920ec7650403703ce216c016ac0784479f31a30401a32651d97323d15d8e06d242190275c0d0806a8036281b58937249b10f2d040044731015908ca04660206a13b0109cff8a14be85110ed1237f90dc006ec03ca24375161c39691e773d2b641dc51d852fb267d0a8006810340120ee0475266414beb2651b3bc96182210ac3426d4297d097409d792d105d4432d231380ce005f6187d08df591108b6422d288496f81054e1ffe07c65ff4b04b81ffe37be56490ff64908c26de0de486f446dd81b881b740e5f06ff8ff6606f422d908b4c9750487a243982f07e3e0de486f446dd81b881b740e5f038c8ff660a9c495e47a43ffc90761faa0ca12586162e1e722250c96303ce300710c0d21660c2100726fe4e5be91da84322477925650f9207ca241d923c83e64100114bc8cff24a8a10300f34483b24790f3785d3b252d0bbc07e6241d923c83f642e9d928a8bba07e3120ec91e43f5a08824857249e92501927c3ede90760fcf458b39468573c93682002102890761d6608008817241d8776a497a1d580fb4887f030501e250b52e59e14bcc83b03ac81dd810fe214e478b236e91b7e8a1f06dd81b801c0e070e038110141161c045624848c914661841041cbfb2134734606cd43672367d0d08068603440351c0d4c0d7606b301ee581e447a51f0d0a5e5127a1b151b1c8684068781ac40d9a0d2f092b8c9180f7289ba0312818b50f5c8618247b088e8270c297d0a4a7ebe0b4c37f2120f0b171b21a531a02843cd89076df0691d08f36241d81e71162f02020800c8e1420601e68907644c11e6f36410cb30a5e642a9215c91a287e403ed233fc0c140a5e64692c1188eee87ac42c40fb647dbd12343c4c297919fe483b07eb01d640eec07ec03e60c9180f72c8c1450f8fed58fb28f164303484e852f219650c4a4897078b3123589de86061127afb64451e44e94362a1b191b1c8fcf42c301a100d0c0d0f0366835380db806a406d7818b509b80c36032f214a489d81f6e427321fa1132c045004db222b91bf6844c06dd8c3097a7c29790cb2c86f43030893d0d8a86c646c721a100d0c0d0f035881b341a9c0d2f0352036bc24ae487407e7a2c380c5a8618061b01eb909b8065e429487db90a748996051d026d91bf6c8400dfd0b161fa2aed650dc008973e4740cc642c1017821ca410743172c9000d9a86ce46cfa1a100d0c068806a381a980d8a0d7606b31216c89043f3e81e447671f0d0b4f8199411a81990a86241d8fb6856711305080285d4454702a3c648e6e1a0b0d13a60d8a8d8e43420343c0d9a0daf0eb0b97f84c387b1852f21430901ce5be14bc853232930dbb06df0261c0e02070489b10400452f2297d174e8fff067f8182888d68976025e025e80e98076a079703cbc0f340f3f03d0a3d1c0f4c0f4e025d029798a220f07450f816a414be94c503c92d8cd14f40a7e0803a39f90e80874146dd81b800dc40dfb070381cc41c0c37d6411f090642329de8a4054809a3e222df85a73e5b852fa3c591fae0eee03ce03ed81fb407cd03ad01f3009720a5e59228297d13ae0a5f63eb11f8514fc1007473f239fd0e80874246dd836f80dc00dc706eb01bc80dd20dbf037c8c96481048b4602e70116968e61f5908a922c123ec91f71168c087f6c9540cc628e28b71d97429790a1a47c41f0d0a5f42c311f2d168c47ce028a0c8cd64c30142200ec10e59308740843f902cc200e07ae6058ae828769eefda09128a5f432d31ea916ce05b4079f81f780ff007fa23d801fa50c1444d903c6a12e47cb6887f05a309a322834297d8a2c86e0039682c5c0974174614bec71f188811dd009740ba763cc2177017740bbb077d83f59896c060a078f2fb0910fe0b4665490400452f22e9d8f0e8977025e025e80f4c0f37430511e2d143e05a975850f07443f8ca91168cd86a174e865963bb218288ef885de0318018c40c64078016633f44a3b9b1ddc0f12887f082c07ac82d4b64983f601f6a3b9d13703acc29798e90077623b3a10c810fe0f16450f816a00f5cc74a43033968a3aea2c581f9e8a5e43d7241608e948f1643030287e2134297914be87ae42900261c20b00f16450f91d290c0c47490dbc901410a8486e0103ca37f80e1222b2585147278e8b0b467549060a1f2da2d1a26dc122514be852004c38150914ae473350a7236e91b7e8dbb03700381c1bde0702024d226e80898ed6e091289b7504c837ed0dfc849a46dd836f8089807010382026e9dadc1c391c3e8dbb0370036e81cbe0dfe10a740dea28b21b800dd80def070f81ca01cac072d03a004276381c122514be865a42900261c0a84c520452b826e8093489bf44df224fc8daa867004fbaff654d60383e09128a5f432d31b810a420522024d219a50b900b172260a110408b488a7045b217450b5c0b561747b1a0d8cfa857a036f237191b760dbe06e3837ec1c5c071503990ff6415bc89b6426885668244a297d0a84c520452b812690b7c0b172260a174516acba560912865a44c3826f9137e893f0338027dd1c1e870846dd836f81b7406fe1b27a212a33507f084c381480136e9e44137f09871ee6b53f852f223980a4c11f009030a5f47ff91a980f1c89d72356104cc59244045471721c651b7606e2037b01bd1dae436e91b7606f220998243982f0243e161c22676dcb214c1b3e91a796c8886e006f7be609b2221b800dd84683633ea37191b760dc706fd838b80e6405d45fec815c50ae089b645533fdaa0bf890e892ba16980d2c86840369019590caa8644032321918376037bc08028489422d2dbcd740411697406ba0209128a5f6338a12648cea86828bbf0a5f425d0275e2c24181a25f519b914be8a7f6dc3466c1b4b36cf852fa1501b70c297d0ba8865a47ff818480c2c0c2e06670333c0ec2077e07a381f500fc40ffe02f0817900cc00cc603fe2dcc0097445f6078fa85308c06463322fb919310c2117ee08028489452f2297d19fe0a1f04eb918b1769e106245d3217490dc00b7b04af036fc1c4e0716038c012698bf206f6420c236ec1bad074e14bc8a5f467d829dc0a800682050f81005163c05a8201b9151c7650125722a6317f50dc00dbf06ff0385c1c7e0724073b816388c2a041845538225c15f495145d010400421201035106c04814237118240fea8c9e047303e3909a0142a0ac405a1464fa1340135e89871ecd0a5f4303117ed0a8036f0437001bb04ee43d9a14be89d76de341c9044bae8085bb448a852fa145013ae45eb1b7e8db21121e9f8f46eb236ec0decc84a1b74a697052fa2439121ec13542a04178852fa2e7d0a822e7a8a5445246d9f0a5f62eaa1dd41f2e04412255b00850a821b846f2904421d9d0489452fa19698b02851a051b028dc0ee407990493812540cc20cc7025d0df0814be89d78b8305a8201b8eca229d4297d6d8a4585453f0d9110dc006ea0376039580e5a2e80422d2225c8b2c8dbb06fd8383c1c5c073822d422dd80aa40b9f42b7307b822a516600f10890f448727e3d792a3d8306e32f6480c840dc7163da13e50e643e8c5fec9ddf847f0f60e2c6410051b740e5f22c3a10617fb2071a42168371c0e0026da1bb60e0f039c011b40c8413ea1b740e5f6cb50a5f45130ce912274d91208028a5f42ea315b9097c097e076b011048ae88541029f029fc44e0de526d5e86e006ff0297d13ae0a26135f04014244a297d0882453442090125009740a5f44eb915851cbe9bc90e613fd922aca38b90e308dbb037001ba00dd86e1e0ba8857142b822a980bd8860510a6026d91bfc86e00376044d50af422da080084885cbc0241d2792241a174e86964697a1a101a1e06cd0369036380caa8656431d086787d26178208008a5e587a8ff4872f04532081b0a5f425d36cfa017a12c8096212575cac81a59285c068423fb0a5f5b32a15046f2886e006dfb64f853fb6d39fec912bd01f42399903c297d0cb4a8828a2d05b00f39451942d8016b03f443c5916ac1e320b0cddc21b7e364f81bb36500f83203e5fecb0df852fa1450ff9c297d0cb48dba46dfa36ec0dc0070e03a00401cfd7417511b7e0de706ff0385c0e621a27627c3037911de04d003000477d2bda12160ba88dbf06ff01cc4344ec0de42f621340821c21384cfc182889ba85b00f5d0a5e4322014a624d4100580a0c0ce03700379c1bf40dfe03988db21121e89b6606f4491a26087ae83054484830502d3a06642d3df2dc297d13ac98ea08028489445f0243c767c297d0ba889d70457a37590dd88dbb03700397c1bfc203e5fec82638458026da14be84ba10cb3643852fa12e9fd742398f3bd0416066436fe06ec341d0d128684034501b480d90c3e60c1512060910893605bd812410ba28470753740a90ba90a3b58f10638027640d28200a1751151c0a8f07df03f1c0fb8c07f1f6d0b47893b368180a70659465b018e061ca295a0cb28c77892b0c4705c306798244a297d12ce04b60935225c6cf50ba742f702f6c4f3c41dddb242e9d0cb286140ae50a5f428a0275d919c17510cb48616061703f5d0b12e5ee0ec00ec765c10b16821b05a97dab05d4432d2317c18ce0634031a818d80cc8076403c083d381f5e07e503ff017880bca0cbf0331111a81fb4860a05a73f5c8244a297d830e07916187211b886c4444a471721c611b7606e0037401bd80dd8072d222b10a31093485403ceb04014244a297d0922444c42160f255115e854004a30ba68d4781150457c122514bec3f3220da1244884a09d70200a1225189c10624370036fc0de20418423e21128116c8dd646eba37691b760dbe0371038d80e080735039701749174cc225059d8251c187c056e4423421d82d440448200a1038298a1062515901b801b7e0e270391106421004122514bec41144ab012b00ba4872e43710376813ae116a08028489452fa12690dec8dee46f7a36ec1b7c06e00373037581c9c0e570378036fc0ba48ba661fba103810be042c1e4aa15b9115e89d686190401423e210611677062a09128a5e452fa33ec14ee0a7a053f01500143e43d046dd837580e240720072b81169116cbc9504ab072310802848944a301128089a093f05cfa1061832006de455b036f80adc86f0059d847c8200a122514bc8dba06ef81bd80df807010385038d81c8c439f024d224d8877404184d47908940fe485a805870d2120224100514bc8c4e042f82178792a8a0f06eba1f2111f48dbe059f21c101c76073502e602b98831c0f7e44dd014980c4a43a003f92113437188916161cc942080084884244a1294092209560256011691bae86ec46ed236f80dc006e20384038ec0e420e4f039a837f80e5c0b9f61bc2109011ec047a07f721f210b4c1f0b603181b490d080d07034b0103524ae0490423104818200a106186c6c371047da283d135c13e6189c0b3e447b82b6815cc4368444b82be952fa30fe080285c142cca1084134c26be844e100608028489452fa181886848a7a053f0150086a6849104ab10a3008b4c239214cb952a1a5238b90e308dbb037001ba00dd8045a5e4a84548200b08e48532041846dd305e01b760e0f09f504014244a297d865084912195015c110be433446dd837581cae0ba644a3432b852fa377c351e047c459d817490e5c86e206ed0275c45b4297d82761c6214bec32544ebc28c8200a12250ae28570442f90c5d1b760e5702e9212b01676049a423e257b86f74100509128dba037b01c500830849a60e4810808cdc297d13af0c2e0af4227e14bec2e046dd21b791b7e8dbb06df01b801bac0e2e072b838580e2a0e4706f78418908b488b6467d829dc14fc050803e428b7c85e2844c0f690489452f212691efc88a70257013a00b400b9f47f7215980b4c056e42b8215e80c0c3fe90fe504014244a297914bec21c467d829dc14f40a7e050f909d4851842a8020c308e4857207f26160237591b7606f606fb01c28739c049a42840257d831c0b8f03e423fb90b4cffa608b488b65ce7236ec0dcc0e0f14be889f8200b0abc08b4b9ce4217036ec0adc8ddb07078154a154c375d1b7c06ee038401c846cce046d09f504014244a103885288aa7044b815b9116c8dd646dd81bd80e280e46024d2ab102b3410050c0c05714210021191404313883768dd746df01c100e6a0c3e1a5407b48200a12251c5c8e2f438c236ec1b7c06e0037b01c841c9e06ec03968126908b488b65ce7212b808400897041f02e7d0b321706080284894248824d884c28e2e438c236ec0dc006e8072301ca40dd8072d022d222d908a8842e04a3016860bcc100509108a5e61190106184724250045b211341efc87f24587013a00c4a41040248214a1928437591bae8dda46dd836f80dc40e460394838980e42072e2121a11b20c8416a0847a8b7b05cfb07b80b42172a0fe48ab602b72158a0cdc10050c0c05704217010c008b495d1136d044a045b237591bae8dbb06df038d80e080708039a90896111415c5108c26de16f60aa705731bc08627030f809f484014210813883da4122514bc90624370037f80e120e17071381c580e30072210a6033fc143e419902d4107b5092222b220c810801089408b646ed21b880e5c0ba644a384fa8200a106183f2045a445b210b8089aac3a1bac8dda46dd81b880e52072e02e922e9916f60ab602b7215882e5410050910848960dd107280830c1d346eb237691b7606e2037b01cb8093485d2425282e3c12bc0fee4284080340f90925702483018c11cc6efa0802845a445b2e739085c0dbb02b72395c6ec42ada8376848946eb2375d1bb48dbb06df01b880dec0e4f0397012690ba48ba645c7c18d8f2f87b48200ad99c0fe4c1a5022d222d983648555832304014244a1061739c842d0453836ec0a1209af424d2794d0dcc09bb113f048946eb237691b7606e2037b01cb8093485d245c783fb9831ce5fa0802860602b8a15c1136c89b742180211820c420f82ccc16f1165c1699cbf4d21052f41005081c05660cf2015b9154e170614be8514052fb053d14f4054020b2b05bc121ec1780fc7a37591b7606f66cbb05ca173f048946dd236fd1b7606e006eb037bc08b4c0b6116d048943792379d1b7606e0037601169116cbc9504ab1a8f848721bc91bcc8de746dd836f80dc00dba06e701c200dd836fd045b213e509f4a97d0263011a044fc10050ae28570421036e6852fb053013ae8c7e14bec135209e8243d82720a5f4487a275c09129f8f515903769093486e2025621c7852fa379d0dc009d720c506f646dd8375813ae7e3e1b7490eb6d7b0a5f47ff814503c741911915c30da068c37ed1bfc8dff46dd81b800dc40dba037b01cb40de80b4e1b2ea12250cb48fff05b3816d01fde87e9458b8b9f852fa1618822885400803a2c3e0594297d161e09d7058703f3d821ab9d681a0b9d60cb4a26e1da78e5990ba48b7a36df05a902d307e8858bc103a03f0659852fb04010a28fd7e0912c0f74370037bc0e5a07400803817496cdec39e1b7e071803988ff646ed0c39e08008488452f22e9d0c4a0526029d2137033fa04e642722103508a404cc024821781093c093a030d015402bccc9104dbc37f80e62203e5fecb244852fa15008160401e18bc9086030d030d96edcc81c32f42dbc8f14297d14fcc8da1b7eb5a580ed0a5f600da33ec14fc05400803a1a000d020e7e43a021d091b7606e006e381bc81bf60dbf037c902b90b0c40992047c0b5849fa2b390a70da047eb83b7005870fcf9db802c383f8d029d1e9e07e61fae0feb83f641310098aba3a814687a407e30fd71fe542979812e84e8204c902747daa1ee6159c409a5be09da29b27c0868200b024c2ea410050ba8c085204822a38151e3f5c8009408d5fae0df05b4d485386cba40881fae1021878b42979143eddc2162eda060f3007ca1fae3fcb83ce0d97478b489c202841625b5241a590d32b231034201a280d9a06d94573062509cb048946dd279b12d0e8dbb02562d53832ca9d780c90197a09108a5e432ca14e9149c0a4f0248219790b72ba5a5f0a10020d2a868a036a819558070195a1a0e8d0e4344a8dbd0d080d0f034501b351bdc2979143e4037090340504370036fe0234387c0e5a113542e92122514be865a5b1e245a10cf87fa26c9ed9127fb2dda214bc8cff1bc3b6e48200a36fc1bfc071803988ca2c0830bfd91cc084da864721c2834921a5544060684034501b540caca1d34375048845d3a241d120c88c7046f012410d2c86840369058b00caa85e042fe12538200a1751151c0a8f02b70fb68f0b04d89fae100350f388a5f5be08275c4ee686e006ff08530ed149dc9089c0dd7486809bea00523b9c7ec21dda080285d45fb18fffd151c0a8f192383ed914be89d702209b8690a63fd8852f230d80a3cab92080285d453b9a1b801b7e0dfe038c01cc47fb2057142b82ffb5108c05fa6ca304015ff0013650860106272fe8b0e113381b3555c6865643423e908f85a323d874417517fb2057142b8213650aac06050bd92b260ba90a5e5fda8ff4d09d03fae0f7306507f9306c546c721a101a1e06920350834bdcc04feb83e64feb87eb4297914bebfae03e603f5819fe09d71fdb8fea57478226e083121b800e4c3a8407e7aed3c77ec1eba162cea1675083c5e14bc85350537014c414cc3fa81fd6a2c5dfafc297914be8a1f04eb8ce2478b4297914be8659432d2fe1c0f980fd61cc82fe15162c09d71f5f831b81f9e8f165cbfa14300d9a86ce47c321a100d0c3f01031f01b581b6c214e1f0da1b800e800669433a0889432f42c5c298ac97e14bc8a5f43e603f5873208586058b0275c7d7e0fcf478b2e5fd0a1806cd47c321a107e0206d610a70f86d0dc007401fb5832b91cf6a69222030659432d23218192e064a03f4219a56456f9720fcc07ec458b8853014be89d70220b646852fa2e9d0cb28fff05670fb5518be06300318818c80cb80ec703b281e000f040f4f03ec01f980ff40ffe07fd212e813aefd12162cdabe14bcbee3450b014d414dc3f1342190fca07e6a3f391f7987908911a341d0d0806cd7db50a5e5f990287c3c8416b00fec8652436921b510d080688068381b001adcfb7e08028a5e452fa29e8200ebef142e7039f90e80874246dd81b801b8e0a1f06eb01bc81b7e06f903c82d1cc694c10627e08a6ee03c8216b00fec8652436921b510d0806880683835b87dc007be4587a296852f2fbc4143efbd61b748dbf46e3236ec0dc00dc7039e01d000e641090032c2c3c8657c1e4110fe2e8a1f5fb0dc852f2401d1cfc874043a1236ec0dc00dc7050f81bc81b7e06f903c8221fdb2ecfb5c14bc8cff27e5058866f704004587815700ad2a452167512a70f7d0b1602273b59852f213a03df4297914be865947ff8fa6d0c240cbb03b001d881df60efe03d201f541f8c07f803ff03fdd097437cf07bd2297919fefaf614be89d77d3f19f34366a1a101a0e0a5f43d9227587d608a5f443f814507d40bead200f0a5e478f2287d10cc39f90e80874146dd81b800dc40dfb0703836fc0e620e0610a7026e9a9f42c3d251c23f80b62087f1f36343c87ff8f96c1d7c077c03e90acf814bc8cff7d25223624a73e70447f3e8e8647019150dd4269c7d10ed0a080285d444c701319b57429791ffe0b0f11bc8ed410a62050d1f3a83f7972fe86cd4342034fc1a8e06a6036281ef16ab83d460ad30fff057381ef1254e86257a9d0a5e47ff81e39143eed420802848956408c89058b02e8a04872126908ea0956020c2225d9c5c122514be896e025a049a8335065e852f2297d09743e2d42c302c5865c035e81efd81f700fe40eef079d83e780fe007ee03e703adc7c6a900742e7039f90e80874246dd81b801b8e06f206df81be466980a5e5da82287c0a1a0f1747c3a8539b2f4297914beb34d1da822858143e0f1744ebb303852faf7e47bf63b461ccf81f700fe40eef079d83e780fe007ee03e703adc144c0a5f44eb81941f0b436fc1bfc073113d7ac39115c4297919fe3e1242193b659eff83e1d14bcb34d1d94a401d1cfc874043a12f7f51b7606e006e38287c1bac06f2037c83c5d68e6689e14bc850d052f2f0c03dd43a3c733e1de208028489452f2297d0ba88ae71e49a28580a6a0a6e02988df387b9084160417022dc117c08bf023001dc41dfe0f0604eb8f730143e050d0767a3b79787086f246f321bd11b760dbe037101c281cbe070806ff8f7403c8e17b20ba8898e0d0b09b79ae289b78219021fc1d9e8b0f79330489432d2f5b90a2c051a051b028dc0eaa077003cc83e5c0fac07d9024a8f6dd08643d701edd0401452f2297d7b040a1f050f014340f1087c044eb8f648161e23791ecea16b00fa0b3c71bfaa15a50a9c33bc42120689d083086e0044b9a028200a40fd0dc006ea03760116908a8842d1e4a828393402db220ba88dba436f237191b760dbe06e3837ec1c1e0e1603990f60c0bd884d119f209b69db385d48200a297d0d0414c519d221c391c3e871046dd81b800dc406e8072f837f81bb4045a422a210b53d7c2c3c46f2f56e7ab4877e03ea02979143c050d07bda2c3c46f212a7431281b350d080d3f06a381a981ade05721ea388d31db14f5110f020faf052f228780a1a0f7e45878ed09254e862511bc81b350d080d3f06a381a981ade0572123c22ae809b8441e14bc8a5f5e83a15000d0006811e9ca1d601f7c0a1f0286bcbc8200a12250cb4bd280334a1d010dc00dbf1e9721118111ce6167a52887f10a722979143e1e1276d0edc208008a5e432ca1d781dec07a003e88287c143c050d03c6a21fc342a85ac07f32dfd50ab80b0f1beb88de40ad2854d02a70ab7067788652591581098163e0638059d2197926321b0609128a5e432d2f38916ce05b403af03bd80f4007d107df012580ba28e574396a1cb91b7606e00371036e80dd00de706ed0f3b8143e1e3664b20a5f44eb81169161e045447bba42f0792a22961b64216b07f34100509128a5f5e51223f879968414020a81118111c088f04eb821fc08b28dd646eba1bb11b760dbe03700397c0e080dfe79310a5e452fa19400a1a3cbc043f8f3010ed2079804eb82c3d296c297d628485ac05af3cbb910287c2843f82c3c14be89d7173fa1570794c8f7f5e568694534c0045a4ed181140da9c1005081c08ef02680ecfc34dc88a734fd252d51bc8c8450a9a15a64ddc0ece078781d28161e3c9b42193b44852fa275d296c8de5e4bcd4f874f4ed5d0a9c15b20802842c22fb37ce0200a122514bebc331e17a22dc117c08bf0230024b8125e0771077f83c1878fc8a7e0803a39f91b760e0f6a810a5e467f8f18c14bcbc731e3a03b3d76a084e80537bc29843fbc7082190f1bc1d9ebc3534170a5e44338488d0d0a8d0e4344aeca10d0c0d0f0345013a014def13214bcbc4342190531476c684e8053781db1089c08b6437621b801bce3c380767a219c24468685468721a250d0c0d0f034501a401af406b80364015c809108ba745878ccf5e0242979298a3b494274029bc7852076c4767a113810fe1a04052fa145010fe1216089c1db209d03b6e0ea80750452f213a1da842979771489cf0274014e00f70f0520800848845d3a2c3c667a394f43420347c1ade06bc0362815c80bc0b34b5669a2ae809520ad74453235b9085076ce0f280f7707bd812250cb4bbd21dff2f0010a34051c07aba8539089c0dba46dd8381cdc6417816696acd3425488a6843f81ed9da543db81efc3a0a1ca70ed3c200e3bcf03d4a122514be85d4432d21138116cbb5946eb2375d0dd88dbb06df01b800dec0701071b0397c0df40704071d837f815cc3ba045bd02dec16ec314404dd019a50934852d1dd1a4784676885ec429e11ed82190ef391efc395a14bf0f7e0244a297d0ba8865a5dc881ea51edc044e1d050e538769e3b59445b237591bae86ec46dd836f80dc006f60380838d81cbe06fa0382038ec1bfc09ba05730ee8116f40b7b05bb0c5100cd2849a42968ee8d676884c408f0814f0cf74e738742e1ea816cd04014244a297d0cb4857c42e8a2bed0c3c066942e401269148c04a4421101659d9fc1ea5089c08b646eb236ec1cfc0f6e200f3b8843e8bb5082442196576a08516051783b7c0f3007ca03ea03ebc76f6bb71043f8f0f852faeddd0a803b70200f0a5f5db883c3d7630051418a10a5f9d810a5e8244a39f90e8499dd46dd8371c1bac06f972bb07a56d35098e101f89b7843fbb4a842f09a69d87bb3185d3a189421d224b0599207ce0eb0cc9653ce4297d148c26fa116c99e072cd040045d3a2c3c46f2399419a88cb8456bcecbc52f4395d0e5c8dbb037103769d02c21e9c9bc2c3c6fae3af4497b32e042c40eb683a483b38161e37d711bcb36a8226822d91bac8dd746dd836f81c6c0e26071d82b980ba88b7b02268e5f4dc5c297976300cff70b10659432b2195561f286385f3d0b0f4f653b2405d3a1a25289c76ee174e8d074344a1a100d1406cd036901b200caa865650cf02f789b4429791e1eb59a42d601a1019fe0f9f43628885987cc122114bc8659447f0eb31145e0ea6076f83cb80f920fa707d701f3119fe0ba745878eb9075e08684068381b1475e805e05992258201adcb9b92c630ba742ea82ae86bac2b5e080086b50366815b115aeb9480317258200a9c0afe02c00cd48206c2e9d086c0867021a8488d1a0e868546872df340d080686068781ac40d9a06d2110e01a400d701e28462f21959466a057205ef3352820022e9d7578897703b503cbc1e7e0f4703d303d39d604297919fed8ce14bc8a5f467f8275d0c3c2e9d0cb2baa442ee02ee80ec00efb02ec832dc1fac8a5e467f8c43433e686cd46cf21a101a1e0d0703680349c1b4e12230cf686559d5023b1c65c08b0f0eb30ba75d4a217780f003a9a0fd905c20b39040042442297919fe2ccf4a2338ba852f21940736e07da03bb01f340fd20fd707ed01e701ddc0fb6067f8531475040fcf45870899db724100108028489452fa1969746685aa05bb01fa174763a3c1cb421ee524fa1e2f05130e94174a839ce46dd837ec1cae05d14257012691bdc8dbe0374838580e54045442e52ba540848042d0216033d83bf289af4285020d820328f8645fb02398251489c614be844d0290811b0a9e4122514be845a46eb237691b7606e2037b037d80e520e7e038801cb80ba2ba3f024d2ba54d17c122512bc04ac35f1043272d108970557021e8378088b646eb236ec1c6c2b9a72d084321d0502d9974028b9605bd02dec74368897045b237591bae86ec46dd836f80dc00e36072f838ec1bfc0ae6052fa2899ca64e85d1b760dd61cc888b68200a122514be865a46dd01bd81bec0e7e1ce70106109348669447b10db8392a1c991b7606e0037601169116c88970226b9ce82002100509128a5f432d22cd80f729e6d0312828987398045a445b2225c089a39ce46dd837ec0e240e3a072b83a180ba28b8f05c7012691bdc86f8437ca36f80dc40dc7037481c700e8404544573019a50848042d029101035135e9a620232810702032855a05fb02bdd68be85b60802a29109130dd646eba1bb11bb48dbb06df01b800dc406f6071b0397c1cfc0e26071d83a1c1bfc072e05730e531c2b41a2017bc79be14bcb9ac4433810d4735e39a602002e678206c1001102e31e970b104005cd42205c63d2df6a14bcb9a4467f82c3db24ce515c62429790a7212574ecd397f82c435e88683a34390d128684068781a280d9a0daf036402c3db3f42c3c46f2e5223e361062089c1eba14be89d7028a8c94921208731439921b801b8e106946e3214e852fa1500200eb3ae08b304300ae112576c770b0e60fd0b0e5ed3055a45f70afb911f238ed219c2e9a08ca16191cb782e9d0cac863a031c01781446c582e0d8a8d8e43420343c0d240d2f2c1327721e4d19d40f7305886c61048945d3257f11cae872e46dd81b880dec0dda022d222d9114e4b760a2ae5420800848842150237809aa84904ece86a1820c241146eb4cac43d4c1ad599f439f91b7688ee0ba8889702630476ccf742c3c15762b5e6cc8853a08008488452f214e43ac286d646d7a1b650d080d0f034501a481a1c0699260d0489432d219406f920b1e1c8f22d9c0b6c0f3f03d001f780ff007fa10a72df341b7487ee46dd81ec10e240e3a022702bed0af88c3b0ab50a5e5c89a18480ec2077e07a381f881ffc0f1f450f8d0f5c624e0b4721e38ed43d337d6820021221174e86594543815100a8a0756077301f840fc80789456b21ad51adc8684034401a580d7806d6034a01b5024ae09074483219590caa88c7031c012410cbc894e0254019d42c2c100171b68ec703c00b33d0f2086d2436aa58650d08068a02328231c1a0e0696034a84265715c1036174e86595c252e32c71a08c2703b003bec1fbe8588192033ad852f2df341dde0eb619a638c49c61085391b7e86e003a00df90200ee2560800b8bc0911040142ea212f812fe0e9703b4b8a39c56819590da486d54b0ca1a100d14046504638341c0d2c06950206a124124ae764608008488431c018e8446c13154a270582d24a61304285d0a5f4793211386fe28a260290031b8137c86564382a58650dc0046103849d8285d3a19650cb48dba46dfad9911b7606e00389038e80e4a0e570743037bc1c6e074005b32e15916dc0b7a0334a19d070e08c26061381d801df60b0f1920031590d9a8d9e43420343c1a0e06960693b388852f2e16114de0a671c2f81959300286d2436aa18a80d08068a19700341c0d2c06951123b388832ca18e00cbc86d6434201ad4161eccfa6fae0b0f6dc90489452fa19690ba28b8f05c702b98093486694dc5a149023ce156a0f220784078f085396f9a0dba46dfa3c5d1b7606e01b57a38e80e4a0e5706f7838dc0e800b6648038d47414be8a260244a297d6ffc8b7b05bd01269452eabae09128a5e432d23138142c0535050f88b7d0f12079103c203c1c1e3c079010a72df341b7486de46dfa3c5d1b760dbe03700dabd1c740725072b838581cde074506f7838dc0e800b6648038dff9172c0b7b05bd012690cd29953047b819340a148cfa426886268244a1745171e0ae6024d22c3c46f21b8b42a5056c85878157046f22b5e670e241a08028a5f42ea212f812fe04c007932289852fa8520022701c25671c26fa14be85d4432d22f5818ce063603da28539144c1a8952fb37d7032aa2c3d946c2c3d16e425d81e7e0f4707a703c1d6c66b7ca429d04e81ef50b0f65c10ae702c40cb81af44d6946dfc2d180b52227e478f81e440f1a078464a704410f9b04410f39071a46e3870087ff8dee16ee0ae7545a382c5c7f3c3ffc6f6a36be1fcf37b36f61125762073770573aa1109873cdeb46f58b6be0ef536be1d750a5f5bcda7c386dca36e4573aa2d1c61ce8f3e07dd81fd41fcc0fee03e8012e46f1284ea1ebf37995b5f0fbb9bcbadaf879f477a814be84ba6f1b0489432d237bc0e5a109d45b3816d05cf4de2d6d7c1f426efab6be1fdd0a5f428a36b185d3a19650da48da743420343c0d8a06d606cf0cbe031743ddc6ef4b6be0feb1069437001c606eea2e756ee1376a1bb78401c6ec836be1fb722dc6dc90e7e46dd81ee91bac27720f530f765763b07e8200a17510ae2b1320ae10ae71bab376182bd0ba6852fadd4913ae0489452fa19690a340a3603c42145022b0d90a6ea485161b72a7c387b74297d6e60372a052f2297d0cb4b6e1466701f501ffc372c450b0dd0d09720a1f1e3f0a5e450f814341e3e8f8e481fa1b800dd80def0200a12255d00845a42268225c0934847604538411c48742979139e04e807bdb6e1852fadc9114fe0540053d813a86d2c0f666d370a5f42ea219696dc28612030b030b8199c0f4703f1012e814be8a26052f233fc0912b6e8078fa3ded3e1c370146dd21b791b7e8dbb06df01b801bac06f20374837bc08b4b4731b642255822a4dbf46d7407f545a3b6e48200a12250de48de746dd81b800dec06ec045b21169089a0897201326ef0200a36fc1bfc071804db215c10ae28430567f0f7b4f8736e58217041882d4019590c70063a563d0489452fa19696da68b6702da0db5c6d2c8b9f453f36b0852fa15040a7c36b0173d0a5f5b67a14f86d3a427614be85d45b4dadab514fc060d060fb11f852fa12e40a28243a0de486f446dd81b881b740e5f038cb65a85a3af698244a1749095879b2121c890f4200a11e04f288418437b22a9c107cc96e6d02c98a6c8a1cb60e80da7a646a10626cdab6640803a39f90e808dbb0370038b80e62d95e0adc8e2e438c236ec0dc00e7e0803b64e837b2d9c86f7cd991b43419690f3207a003d4290f8244a196916ce05b403d001fe41fec07ee42e8216241cae872d46dd81b801b740e5f6d0536811b272c4780dc007186cb5367614bf0d2f48f8a24f9162236f852fa3ffc09d41ec64004329e0f12860a6c7f04ea1e4d05400803a39f90e808dbb0370038b9b2142e38171ec95a0b12311e1b272d9900dc007186caf0b7602a90b2f9b27a36fd2d0e86e006f781d00628844d66cb8297e6cb6297e0a24aab2144ec85a0ba8b64f1593010050ba8857142b822a98154e31350bd908e65d41363e08030def039681d0064b844d664c4ca9214bc8a1f030530728834a1b800e30d90a620a1006651680fa0c5ca69e18bd05b00fb50877043f0418991e1168987a8135509ac840044832241d0854083a081b040045d3a25dd0c3c100114bc8ba75b10a2a1c0a8807c902b621ad50d0806d60eb08c1180cb2b60c33d1360b47970d8513ac286d6434201ad59bdc29796c2c8a1f0fcf0f078ff98861c783c1965152c056c435aa1a100dac20010b18a9a791a5c29791ffe35e803be01f486bfc8a9702b621ad50d0806d60eb08acf1ae54d7e514bc867e067f014e1afac29791ffe3312559e3302820022e9d0cb2865e598601b591b5e8684068781ad41b1c056c59bf8ad784d38d65d0a2c0754076f81dc40f3007ca03e881f501f5e0a5e452fa12e813ae35981ae2033fdae4c2e9d0d6a86b646b721a101a1e06880362836780da805e049e1062e854b963385d3acc490d6aa2640d6d1e430e110432052f22e9d0ca00cff1ad8a488d143e0d074344a1a100d1406cd036901b2018bc862e432aa1868f9cc297914be8f0f428a0d6910a1a0f7f5ad3a16b05e6c3e7e6548903f4ec590079acd21a101a0e06bc03628c0ad0d100d6e06bb8367da9641a700d6288326082297a08008488452f2297d6ac288b7022e022e808bc074803b481dc01dce0ef603bf01e04100c0406048b012306af088fe18f4812e813ae2edb18bb2cc0808642749454bb35b852fa3b3909720514052f22e9d10fe320542d6033fc68aa0779454b015b10ad2886e42af0345d0d188684034301b141afed15a14beb3b242190cff013aed55208008a9702a607751217e33bc4266810944e74100509128a5e452fa12e86a7a88be045f811806a8e92235986214e1a8e4297d1d9e85140242a37991b7c070803b62a04852fcd2bc52fc29796a4085380eb0acc300dac8dae46d7a488c0d080686068781ad40d7406cd06bd0363808008ba751a2017811574062202b4a18b10a98057419de210959324297d144c0b1e69ef342914bd0a5e45d3a196524468867021a8341d0d0a8d0e4344acc310d080686068781a2809d00d1e035a81ae80d9a069006bd036bc0d903404454b82b3c0bc08622062b230d815dc0574032f2cc710b0285c5114d04005a1a223f869a28a960e498cc080ad2884f19de220d808340ba7432cac1f90ab80aba0366a1b3945a6068403430351c1af606c506bb035fc09b8058d02f0216510c3410f2431e02bfc0cbcb2100f710987136f04014244a194068aa34aa420a01118111c088f024c03b180ecc0926045722a581bac8dd74376237690ad28dbb06df01b800dc40e5f073f01c101c9e0dfe03970401c0ab80eba5a570e9e82902080852fa16b05d468a474101344b1a35b4a5826202258271413188154100114be85d4432d23138152c056944278cef1083208361a448d20d0c2c0c2f02f081790691425eb453d03d99130e09bf4382236f80dfc0e6725af343d14bd055c052f22ae868be307e42740f7e8200ad149200e8e7e43a021d091b7606e006e3837580de40dbf037c8106168e685ce642d04014244a22d908b488a7021601269127e121608008a9602b4a213c67788836052f215701574345f183f213a07bbc2e9d0d9a86ce434201a181af606c506bf8163433de178214bcb302429ab372852f297ad654884e8029a816b066e4cff608028a5e42ea225f80f4007a503d402f1c179c3239437001d00200e323a4bd704e81ef70a5f4341016c464aaac6519120b204673ecdea68200a96052f2d0b80ad2b4296605040044278cef1106c041a685104e80f0d0a5e45d3a1e1909d01f10055d0c1f90d9a86ce434201a181a8e0d7b0362835d81afe04dc02c6817810b28861a0879218f015fe888e244684350683a1a250d08068a068f01ad40d7406cd036402a580ad28ba7455d017810c343377457f0c5699710f768244a297d0cb4851a051b814700eaa077203cc83e5c0fac0661025d0275c14bc8cff19e9a28580a6a0a1f02868cc080f10b3e30f810600141f0a9602b4acf1c207e86e0038281cd81eae85d446270261c137e8c3e59db217d8671a1bfa0800b372054b015a5109e33b803c42100111fc33bc441b8cf147b7416b00ab81f4214bc84e819e0a18697aec196544e88cb6158f218e91074100110dc9df6081b04e81edd1223599eb36886270ba1461f41310112c26fa14bcb37c429c014d59cb465286eb42a580ad886b546b721a100d100d07034b01a519c44122514be865a428d028d82a1412250cb48b6702da01d780f400fbe03fc83fd99caccdc9989417411cae872d46dd81b801b74214e58cf06e00e0b0dbe0384297d845724519633c21fd919cce1048341001091084722707040042442241d118e1db92791054c02f022afc206c8de598942a582b641b800e50072d66e30488430d041c521e4893b089332f5174f04014244a7fd866422e8a048729e2189bc2b5d157492f6174e8d07468721a250d080d0f034501b340da40daf03640195565d2178242980a5e59ab03b39143ec4a610fe320542d60cb883bcccd105d3ccd3958bc86194703122366490a5e427407ba85d3accf466408684035a8ccf9244686854344a1a180d140d7a0364331d9064856c85d3a19650baa332d434201ad40d9a06d2032b231bc17bc05f0062b215b1188e21bb24470d0709118cc910d6c8d6e468781a201b3c06d46407040042b628d6c56bc16c562c42e9d0d7806c5193205e085d3a341d0d0a8689434201a180d1406ba06bd01b2198241001174e856c456ba2a5c0a98cb8e47028c36032ca34395912a36f46878188525f4c991921c21fd251c2e9d0cb286b5435b28d2d0d080d0f036281b581b3c0c5e430d030d9170c1ad50d6c8d6e43420343c0d1006c5036b036780da80655597222e9d0cb285fc0643893ec62b4c80c2f042aed970c2a597c4c2ae883dc100109108a5e47ff810200812040a04430221c0888091f074783a5c1d4e0eae075d83af90ec2076419208297964ca327f067f82979655632b045a30caf40eb285b005ab01d250eb88a1f5ed3214c195a81d254b48900743a021b803ed81d3a14bc8e9f450f88b7194849e80fb4cca31159c214c194a8caa43a4c297d09d41d3a14be89d703280ca8c200e2e8a61930e7e43a021d095aae0dbb03700371c0eb886f2037c8169045b82aac0f858751852f2287c0b5222dc074fa189428fc12f7498d316564e532870eb305d458cca307c0bf415c614be89d70b1c09dcd0dc0214c101f226398ccc10c862203270593ca16a410fe1d2614bc887f03a4a8b70143e3165032aa9c254ef6c9be08821d66174eb26811a5818b915ae8d9e45fd9ac985d3a8f7017f467a20974297e0c440aba160d2e8a5da706e006dfb259988387888624e418a6288174a1b760e3a15f50401421c010f020c4c8f024d436fc3fecb19e432c853a3be4214e649504884872818b9092086cd422911499634106984271e0c927d862d858b8fb6852f213a03dccc3904db417810c3443ca09d03a7e14bc8a6f092ba766831747fa832d42778276413a03ca431381bfc073437a92d57200f0dc64d4805ec9745322d8238899e834b2c8390d08061a3fdf14c5191030dc8623ac8595738100109d8320744ff210a8473c1bd91bde8dbb037032158803a39f90e80874246dd81b801b8e06f206df81be46424243e1bf6073c0398ac4f9538048997192749884325869111c2e9d0d2c8d2f43420343c0d9a0d8e458f0a5e452789ff852f2bb6d8fe42e9d0cb28655432b22f784374867518ad0a5f42ea2c7a063d231ea42a00401d4e928e7e43a022f681b7606e006fd81cc40bd891df44c38ed798ed31df98b90a5e98f0233ec200e874056ab81b800ef2a71a5ed331da63bd31d34e930a5e452fa33fc63549d2617b409a718b18c6c9637e31ca18e931b598d50a5f931c2297914be8a1f028683b390edcb1aa4c73043218a0236791a1e0d27035b0c5c41d9c844203bb215342b64297914dc1d61589721b5911fc0684068b81ad463680b170eed054d0437056c852f2c62c634c86e018cc81dd919fe31a94c7104ea1daf0a5e538d0287c767437bc0e5a0740089aa174916dc31440777a1868153e0b2646bf276406bfc10050ba88dbf06ff01c600e6205ec4f39218340ae08ac6030281061108c136a14bc843218c101dd908840ece467f8287c2c10c4a662ec9ff646dfa5a1d0dc00def03a0044d56288054d0777ac440b19c29791d9cb17158b7229b98974297909008536090506924693a1a510d080d0f034401b141b3c0d6e573f0a5e450fb13482c30c5401d9cb15d422082c3c3bb42979161e0776467f8287c0ba8b146437001c600e6205ec4f3921529894c2979161e07764221033fc628c86e0038c09c686248c4a614be89d74ee704895889865a84eb8ba297b4418b918bc9089030d03bbd0b12077651e88311c8464126908ea1062158c10622c10235a2c63056102b1017b10aac106214bc85390eb0a1b592bd2891e0c74310e0cad06e00398839e9881417510a940a9f0f3903bbd0bd88489432d2397d0e628dbb03700395c1bde0740089aa174916f60b7a089b049a867f8a5e8f9e968b88e799ef832ca32ec0ec00efb0cf9a766892bc10053c00043a043d841889121dc582ea2c3e84ee2865842b8215c5180e05f80bd91dca0ba90ba7432aa19590c8c694a08008866021a040d82ea21969192c064a02f6231ec334c12210f98077603ac849088e6a6ec85a3816a03c64323c653c10050ba884d102680a0302f641751098c098e5d1d2ed31864a161822d086e006df8379c121e890e58668122514bea2a102a127a5d0684122512ae049a515206f6852f233fc5f9c840045d3abeac6152c1d208028489432d2b2485aae2754183aa1bc91bce8dbb037001bd81bec0e4603a201cb422d0849a447702e3c3e9e05d044afa2ddc611819a60912b0a6183d049a8200a297d0cb4a2bf4370037dc0e5a074003a3045a160f62e91453b0c20159242754047702e3c60ea895f42e821bc916ee0dbb0334a3918610e08a7022a8106111acc20e0ba8864c067d230182d1417510bd8855845e50a5f42903077862f218b9186cac9e16ecc0060dec8dbb03792ed687afa16903d74420c200cbf545ffcc17e08008ba7432ca2a1c0a8807c903f081f690ad2a34b435aa1ad91adc8684068781a200dac0d9e036a1fdc820022e9d0cb2b00e5822a2a1c0a8807c903f0815a50d6a86b646b721a101a1e0688036b036780da80656432aac11c46969fd918bd0a5e42740f6f852f2c0a51f4e3040427407b697b401005091287ce5816012690dec8def46dd81b800de40dbf0487a243911ac04184833811e01efeae8b1f3f2e8d5d230d3b06b3220c8244a297d0cb488d70487a1bc91bce8dbb037001bd81cfc049a5800a2dd816ee2e914334a14800ce807b2052f2c04909d01ea6174ea7b25263217553a4c122514be88d70487a1bc91bce8dbb037001bd80934b00145bb0bfb5748c297d5644852256190489452f2297d0a6a050d17ef8bfb00fb407761592a3e190dc00def070f8126914ae0542429007ae8244a297d5fc087c1481fa1b801bde0e1f024d2295c0a8485200f592c0b4f650489452fa3dfd207e86e006f78387c09348a571746054297b40122514be8f6742900ba444132126a08008ba7432cabbc05f5e85de05df018c00c620632076381fb1598c06524369236990da88684034301a201a0e0d7f06b70bda00fe28a9602ca215a50ad8884f041b040d820022e9d5e682fa9425e025e8ff9c29795f0684e8027483dbc0f6c07b957ae0b9d41ef42f685f3b06442c4b0f76474f8be480cac865543dd219100c8c055c054b0b1a50dd410010da886880347035b83b62af880437210700ab815a6157c0569454b07ba821302138280c1001174e865957a70bd705cea2f6b4543815100fc207da47dd215a53e7a06b546b7231790d080688036b01b500cac8655466b2002973fabda17b1c9c2138dc2c5822d0a31f4d49a47293d8c96901fac0fcf4f9e8ace418bc8c36563d04014244abd3d1b7606f20487a243911dc0478024d237bd0dc00dbf20732f450913048943e481f31598a2f42576d024390de48dbb037b037d85e18126a5cfeaf3808b428c7d352686e006df8379c3f1e95325d430b1603e722a583e201eda09128a5e452fa14d40a1a2e941792a3dfd207e86e006f78387c0e5011685788849a820022e9d5e3c8a8702a201f69169c7c4609128a5f577c21b801bde0df7070f81ca022d0849a57860b9d450fe8a5702a12148856448b165d1f040142ea223b8171e090e5566a1bc91b760714071f039180e74058e059fa301c5df6842e0acb0a5f44afa43b5749410051b7e0de70487a2439564aae75423c103982002122114bc8816040b8117008bc048e048f03bec0f0008060203024580918077645a70bb750a1ab02e14bca63842740eda8200a122511dc04783f9308d7121f062e431287be858b845a10dc00dbf03788379c1c4e0716038c0243d121caec65d770b473e7b04014244a2358457e0418424d2217c0dec856e46dd82cb911e410050912aeb257568106108ea049a48be227b901f4bab4080285d4420c2217d72541005081c04220f39015b90acc88ee023c89e514346796e0cb485c13fa72adf0913040045d3a15100a8c0fba43e0a2d1c191e1f0b4cf10b3a861b0cde93c8065a852f233fd6054295c64fcabf116eeac324ef8196a58dc17b214be85201ead22673e170489452f21244126c0cff5d0505d445f302fbc4dbc297d0a42b9ea0b1422da0f3c07e847cf81fd80ef29eca590eac5f17170b8c15ce42e7305a707e882d21e6e8244a297d5cd484a10487a379d0dc00e1f5c990489452fa17510cb48c4e1727216245c9605424387238791c3e871146dd836f80dc00dc7038081ca40e08073506f383978121e85d0449f81729197cb91e14beab1502a12b914fe1415c10adc85f4156d09ba0f312e318244a1bc91bcc8de7558ea36ec1b7c06e002c481c040e520704039a81cb450a627ae44a3026e857b4b8c6168e1de6168e3d7e1ffe0b471fcf0a5f47ff8b2485aae2dc3423c011e45c10054257110b7585c06b26a0cb4ae0d44678243d1bcc8de746df01b800df4072d1708ab84d0b7c0669467badfe82e8216796ff419695bb0adc4067b8669832d2b30c5a04866942df2d26870fab3050dc008cf06f3890f832d2b30c5a66066956a92d028fe0ab7bc0cb486695681216f8119e090f4379237991b760dbe038301be813b67ed20cb48cbe1661a233c121e86f246f3a1bd11b7606e0037101bf01c7c0e4613d7237fc3b2c8561056d826984db419650cbc962840fd2dce5661a233c121e86f246f3a36ec0dc006e803762d81832d23ffc0cd2ad0244678243d1bcc8dbe037d0b2690b7c766614be865a448721bc91bcc8de7437a236ec1b7c06e00371038f81c8c0729039d01be80e420e87070f81cb41bfe054242928b629563a858616cf0b6900cd2ad0242df2d95832d232f80cf827ae42d0216f02c741969190c0cf70334a19a80b7c05d042e10b651119e76665a582cc516620b31814bcad8b42740189456541966169c1ee61ffe0ff707fd03af80ef807a103e903efc5b00b26a0894b21a5ad62d7d1661ad02832d2233c5af005a2433e05c982ea219690ac205ec56b8a19f056fe16820cb4866942e4816810b1c8b7f59ab0a5e432d23ffc190c0cf70334a19a85aa488cf16ae012910b800fde45870acf159ac1005107e11df04d7a141464fc39f94edc8dbb023c01bc8487410050ba8ad3a048721bc91bcc8dbb06df036e80e180e3e072301ca40e42041842b101724167e858e423482dfc59aa05ec4327052e8200a11e008f20418436f236f80e1a14ba08028e864743a36ec1b7c0dba06f3106b82df0b4405a4c090e46f3288fd691c100508f0059e5909040142ea21bc91bcc86f4558ea36ec1b7c06e202c4836e81c4c0719020c21588599605ec455b0180056fc175108d2090f46f321bd11b7c06e2039083a1c1bfe2cd502f6218000c0826da0802865a5650024390de48de646f3a36ec1b7c06e006dd039f80df40708071301c841d0e06ec020c219a51ffe2cd1164d210050b7c2ce40252211a45932842e115d048942ea224fc59b42c994563817b118fe0ce745f789f7966a819000b348ce7457b055988f3831f82cd41888157416060ac40b1e59330ba7432ca18c00c62329a0ba891e7056fa2f9c17cc88e6169c1fb2169c1f32169c3f5a0cb48cf7597d04014387241bc70fc100514be865a5650024390de48de746dd81b801b740e3e072301bb01c3e071e0396810610a84867c02d0216890b1c842e02b10b2910b781742189c08ae422d211342c64100508f0041846dd236ec0de47f0a169c1faa08028dba071f039180830858e023c05a1872fa1cc50e648dbb03700371c0de40def06e3279c8f050ba7852709ff962fac49822a08ae85c32ae2820c2174121d636ea1b748dc646dd8371c1bf6073c58c10401420c257bc23f4122114bc8659434b01b581b6e0490432f229380b888c82080286e106ff8106109a426da33d215a60dc00dfe0398ac5c83872387d1b7606e0072fac5d83992c4f82342c59962d865986ff039e9627c3439469e8dbe121e86f2437a21bd51b7606e206e38397c1bfe073e02ea242404d2c0caf44db218102f64297914be8fff02340243d0de48de646f3a1bd11b760dbe037001b880e020706072f839f80df40704038401cd40e720e87070f81cb41bfe054242928b0190a6a2c2604dd082003d8c26bd140c13e2563a8586052f21434582e2c1c160ea26e841003d9e5814b06a137420801ead2c1044dd082003d64297d0cb485be02de019a50a5809db350f04a4560589ec808980b170f5d26390edd040045d3a12f012f47e7a08008ba747ff8affd0978097a0ff987a187ff8af501fee0ffa03be01f481f7e2b3e15f3a2c381fbcabf2022684a4852fa17510cb485c005bf019a50a5809db027d213e10bf2190a0cb4ab6215f18ae04334c297d1ffe06740296093190f8c87bc464701330f17417510cb48c4e0270a26f90ce4798214bcab1d42c30aead09d02b6547bd01ef815ce0f6f15e3012915788844c1ead09ba15bf07a98252217414f5c85c203350aedc0cac8c6e0673a1ea50ba884de061d19ee832ca1b491b4e8684068781b581b3c065e55d68311c62b418680c50adae574e87c903f081f915bbcae8144f6861815d08129108983d9e56da3d9e573cae3a4794317a1f4e2b91025229eb9572e07ce444f0f5691338195918dc0ce744fba13787ab42dec13742b7e1ead2b8a477d89ec84ee63f5a174e865a55c1216f80cd2867412632175559dc9eb90cd425c9563d0b1e0b1d048942ea231380b7c094615b6a79804df4196956de85be0334a19d044e8861815b687ac8252211303d641225128c427a174e8659436281b581b6e13f70bc12b6308ad04a485bd87ba852f23ffc1fee0ffa03be01f481f7e2b3c05d3a19691ffe2b4243692369d0d080d0f03628367818bc862e55a2217540c3424c647ef21ec50ce8089e0334a170025243ffc217e1ef20cac8655463b2adc85538418852f23ffc09d01ef24e922adc4e3725eb03f423f3d3e7a45ae091086595593818b90d9a8684034b01b581b6e04905573865e83172ab882cfe1b3645f81966183e66be14bc850d081fa87f832d21cb40e8011360ba1233b4e13065a43792379d212e8dbb0370019f01cfc7fa609128e1f4388a1b801b8e0de7072f22b7855b056e948610388244a297d560486e006f38243912ae04ac02a127a342e84122514be8e1f03968150912bc174209128a5f48a18abad0dc00de7115f8243912ae0542470f21c451b7c0dc70727839780b82174214be865a470f81d01095429790a5405c50cf30c7a444922cc14bd062e433ca7578366c36e80dec1f55093505d4432d23ffc190c22c113bd8aac50bd20616061781d840ff8a79a15618a0407c741225121c86f246dd81bd81c7c0e46024d21638171e168255760a5f555fa14807b3440fd0dc007050fff8f66832ca16c00b580fd743faa8e9d0c88065e461b08a587bdc297d536c8a77053d0a7d95554243d54de243a0912865a47ff89e68551685b402da81e801fdea934140801f155530864607f3211e4121ca6980b410ba7432ca17810d8a86840d0aa1b3418bc862e433a81979186c0b160fdd040142ea23ffc54fc897e026001e89200e8e7f5408036f80f2c8e16141f0489551d0a9b9200e8e7e43a021d091b7606e006e381bc81b7e06f90487a7d553c7ca8ec244c2e9d1ffe281003e32a9740bc086c5434201b34207e8c5e4370018600e04070503d8a261d31d410050ba88659432d23ffc17ec0646064383f9d0cbc84790335024390de48de646dd836f81b74070a071f039181cbe0e7e0384014290bd88669433d016810b44858e42180190411ae764e4f2a419e174e865014080a8610bf80bfb0323018b9469606cd4367236790d0806860687835bc0d8a06ca06d38a875200e85b002d6039fd0e8087c446df01b801c2ca7ea1ffe0ebe07f3a16b452a81faa174e865947ff817810d8a86840366831790c5c8618033a81979186c2a0307ef21ec53ed88987037001c14089c138a200e85b0073fa1d011b7c06e0070b0a7e83ed81eaa53f088ef344f050a42681fb382ea219650cb48fff05eb0319c0c6c066503b203fed502007c854ed216c00b5805ce07ed23fb9474e8644032f230d80f6887f242270a5f5116c9ef50e1129d4432303fb908f2090e4d0085088244a2e9d0cb285e04362a1a100d9a103f462f218b90dc00618033a837bc0e0a065e461b01ed10fe4898714bea13891c1e8708444f036ec1b7c049a46dd03798faac2e9d0ba8865a47ff8a5dd17ac0636033281d901ff6a97a14ce817810d8a86840366831790c3007b4452faa0400f90903f44c38148131ec122109128a5f45d3a17f00bfc062e4366a1a100d2c06a61408019180f908fee423c824390de48dbb037b01c280a108525052b812691efc893604e721148248436f80e1007b4452fa261c0a4013e60b6005b113d90fda87ff8a47d5268296f474b81e890b6024a30f390fff13cd0a5101d7c0ba747ff8a0400f8ca95242fe02fec0c8c062e51a583f9d0d9a86ce46cf216b40d080686068781fa91ade06c503650369c15aea45047310a5f45d3a19650cb48fff02f021b150d0806cd0317219d40cbc866a149b07b1852fa19650cb485b002d6016c44f64281007c321fa10c88065e433501eb90a4028823ed90ba7432ca3ffc0f400fef42d603f990c880646032f217810d8a8684036683179186c07b043f727db1089c0b1634070489432d23ffc52248b6702da01e801fde85d04396a1b805020103f0f8b290754858a0403cb419a51cfc8dbb448d290814bf0a5f4ed1240e10a4276260ba88fff03280a26c1d7c279a140801f1951c2090e43792379d0de88dbb037001b880dec070a072f839f81c3e0dff1471aa3b917ec9f2209128a5f42ea2a2f809348a570284214290a8484f40268a01e87ff8a3543f5412251ffe0476023c83f9d0c8c103f4370037bc1c3e0740145f049a8200210050912890e4379237991bce8dbb06df01b801b7406f6072f839f80dc80e1f145001269517ca7a71458a1035119e7c3e14be8ba7432ca19690bc086c5434201b340a42062e42a1219d40a589e260800840145d3a175117ec05fc05fd89e9c0bd8a34b02b4a10350a9404240d4781061131e211e14be8fff052b815090a401ec6174e86595407017810d8a86c6434201a180d9a06d1062f218b90cea287e14080a1fd14be8659432d29ec80cbc866a03d721480207e86e0070f81d00d2a497ac7c34297d0cb2865a5424824390de48de646f3a36ec1b7c06e0037b01c180e140729073f01d100e100e1f03968a0400c928b361428819790cd4066954300276c50241eaa09128a5f542d014b0093485c84f1d0489452fa1969092228530334a14b0d17c1969197c767214be8659432d219790cd40c360334a9f4d41b4a09550200659432f219a8186c282e141da1bd91bde8dbb0370037ec0e62a07208028489541b211d811de9e4609128a5f47c3a1ea908d00589029007a5c24d412251b7e86e006f78a0281f0e846802c48461424d4243d0de486f446dd81b881b740e5f06ff8a040080285d453e3817b123be860d04db2134410bc1d970f55052004c384f8852f214353aac2fd8191ca02e131e10624f64a0160cb48def070f81d004fb219a60ba8865943230321c0cbc866a13e2a9f414ff627ce121d04014244a9fa44fe007c44477811d8083084210467846a501f410054f28847806f7a10610dc00421407d0489432d236e91b7e8dbb037001c381cae0def03a0019a54fb207c445c7023b83be8174209128a5f423b014b0093484a00a85052c0284213d42a141751121e86f2437a236ec0dc40e5f06ff817b1183e098e136f0401452fa19691f0c87e8423c824390de48dbb038501c501c8c0e7e0334a2e380a5805a24285210c02b2c2b392f5c1b801b7e7e3e212026da14be865a470f81cb40e80054248a205d0820022e9d0bf80bfb11a5815a508382b5e1baca28f46dd8397c8484243d4f28243a174e868951b7a1a280bf876ea08ec9d7e08028489423c276193af8418833e05ca8234049a832ca19690c400675067d043a832f4122514be865a4487a243911ac08cf024d2255c0958054242e8233982e0c2e9d0dac8daf43420343c0d9a0d8e0f9c862e858b906982c51f69873d09add182e32be08028489473f21d010e848dbb03700371c0de40dbf037c8243d121c841844770233c24d4122114bc851e0821231e813f40a4e04f32233824843239384c12251b748dbf46dd81b800de40def0487a243908d208ee09350400424423ffc08b808ba045d81178091c0769077b01df10efc07810403010180918268703bb29cd442989c9e14bc8b5602d801de51d9c8a1f1384a8ced4e101f3d032aa31791b4c91cb4d3f27064803a39f90e808dbb037001bc84e26890e538d09c254e2e22dc0cab0a5e4286840fc3b7432380c8c076e423c8779852f22e9d1d9c8a1f116e019554e1285fc064389ae43174993c32cc19180c88931a174ea6af031721b351b3c868406878351c0d4c06ac035e01b001b0e06c5036b036dc1a4e0da702f029b2c4dda0ece5377065583701062850f8a5e858ba6eb934d0a5e832ca9b31196c26df03bca297945aa85310286819e50edc85c233ff040145d3a19651674859c455b82ff80b84067802e92425c0a04072d4487a1db90dc007180833a10882b748e3032cc2e9d0cb28fff05fd817f84d748b170643819180cbc85c603350161108a0045a4d49a8ac88aac9a2d358c2979143e7cde0ba88731073d017b1195e8be7195d04dc4d110dbb1cbf26a3062f29aa4174e9e1851a8065985d3a18880bc086c54342035f934fc2e9d0d9a868403629e18934e06598623a4fb832f2336819ac2c9e0a0485310a010e4646dd86f282ea28ae1212005f90cb10c1e04c701b89346c29790a1813fa1bfe26de2272174214bc85310299224782720eda832ca99354cc4a6821306a33b852f2287c143c22dc032ca99b919ac2671032f218844696062e46cf2343c0d1a0aba04370ad7836b21a100d9a8b52174e86594329217f0190e062e4366a1b390d080686036b035fd328c2e9d0bc086c546c721a101a1e0d7e036681b481b5e062e432ca995119ac88de0cb28652433a8197919b42c9e498c8cb64b870ba7462f21b351b3c8684068781b140d1a06a202f0229794c348a1f050f021b8157467a20dc007020382826e84dfc416076bc2e9d0cb29fe7130d09319196c20ce12e1a582045b80655432b219d40c8a0bde063b017c40c5c963143672367d0d0c068806af834ec1acc21fd052f23ffc12cc86f2174e865942ea8880c46768cb61067a1a101a3e06a6035e0361c4c0e8cd6066d019591b4c868606bf8b2785d3a3ffc18bc86ce46cf21a181a1e0d3e03468369c0caa865645fd817f00c8c05fe031c867a10b8c05844453297c1130c135214bc886e4a9a087190a6458ba09128a5e452fa2e9d0cb4a5a4428d028d8146e051c03cc83e5c0faa07d603ec8150919fe070e470f2387d1b760dbe037001c281cbe070406ff097084b9a85d54b6f06595263232d84b86a5c4062f236791a1e063a40ff2337174f233a174f0a5e42ea2287c0a1a25aa03c421f010bd89a274268823bc507417510cb28bf602f6296a846768cb6113a21860186c0f9e47aba1138270c2979143e050d03c421f0133be689e08008488452f22e9d4a5a88870222011141d5c076003b081d9008040405067f895e90baa2589062f21b351b3c868406878369c4b1485314afb11d24677065952be2961046768cd6466d0a5e42988287c143c086e468ba1a102c483a7e47a223dc469b0a5e45d3a95944ace05e04362a1b190d080686036681a801a9c062e5294a14c40a1a0a1e04cf8271c74fc8d680a9a58c614bca555062f21b351b3c8684068781af00d1a0da7129781965498c8655433a819d8583c186014bc8ba7529c22f7c0c34061905ef03ad90e9c8b160227022d91bac8dd746dd836f81c6c0e3b116e07ea415cc065643ae22bed143e0b7b03a4a16b08e542979174e85e04362a1a101a2e06cd0317294a5143e0a1e10dd0a5e5251a3f1819fe94a2419e88da45b82517431102ae84696236f031722b5d0d9a86ce522801a100d0c0d6f036281b580d948e62497aa4f20f980488c4a0c0c5e4366a1b391b3c868403430343c1ade06c5036b01b280d6c8e6214bc8659527d2311c498c850d03e128815162c07dc5169830d832f48d2c0c5ca47842b4a1b350ae8068406b78572820022e9d159e0abb02ae093644696236f0317210350d9a86ce441b01a100d0c0d6f06bd81b140dac0d7f0365016340bc0a39845ef0594820022979188e0afe1262810352446041a1263214340f84a3151102a3179162c06ce43ee21a181aec15e246528cce0cb28d07468728e050d080d0f11d6036bc32f492c1188e24b605d3a67a115aea35a462f055c11b422979462aa3d10286a333820022e9d4696236f0317215b115ae86cd455d81a10081a86c5054f05e0852f22e9d0cb2a475430903098184e061403d201ff80c588cff0366a1b391b3c868403430343c1a0e0d76035b092280ad88ad751b8040082002297d24460f1e523c22b3c109e055c0206a1fd1083405ac02bc01ec91fbe8520022702c588e2c10010ad2841c45f50a5e45d3a196519fe23a751ef2914d0dac8daf43420343c1b2e06cd0369036380c5ca45b02f028ca517be061905ef014340ca486750fd4a30a85d3a19650baa0bfa02fe0194919ac236d186f2450488b0426020e040d820022ae80c44234b0317215a50d9a841c034208be91ade434a08008ba7521608d2c46de062e4366a1b391b3c868403430343c1af606c506bf8369c0bc08bdf05ef015a50ca4884f11c101035106c16520cb2862011ef81001174e865942f021b150d8c8d8e436421a100d0c0d0f034501ad41afc06d206a7035e80d4806b8034489031159e084f0206a20d8446e8659466b033682cac10010cb28569420e02a58081a8572021201094109c2237452f219650cd40cd611d62833d0ca484dc0f85814c4190c09c703dd216090b840b1607bd81e5033ba0f7e052fa19690cd2a3e8429607b58200a866519f48dbb03a2a37581b7c08b6436f19d5830ca23791ad08f451e4c2e9d0cb28bfa02fe0188415ae865e46b7233580d1006d40ca506d646d7a1a101a1e06b503668363845c818ba174e865951de82b5d0d6a8d6e51a5a1a100d1006c5036a08e382f041001174ea3b5455f82fe84696236f0ed4856c820022e9d0bc086c5436421a100d1406b50344a371852f21965196c20cf4286a31591c0831790d9a86ce46cf21a100d0c0d0f06b781b140dac06ca035b0369c46d08ba7432ca8e280ad28a9602a7015340ae405e0517d218840bf8065e431c0652820022e9d159e084f0206a20dc46d2863a0be50b370b1b0d07468721a101a1e06cd0f0b8c5e86d781b2116241ad50d6ca34b43420343c0d8a06d606cf22c482b621538e0e4341d46a8343a186c0a9602b4a8c751a5c2ae82f04100114bc8ba7467f8317933d096314366a1a101a0e06c5055d01781153c7072174e861905ef82f780ad8a30646970684068781b341b5e8d161b1c8d0f06d7a23791a582ae856bc1ad50d6c8684068781b581b3c1d610c5d0400430d02a5c0c588569457f0213c0af0841a081b13b744f905e0511b081f4362c2f7845b8195a091084a6114d0ba7432ca1979419e86840362886e80bc0865648e9908985d3a1b591b5e8684068781b340da40d8e09708c5e8623867988312461848742e9d0cb28bfa0310815a53b3c197a0bc091d50d6b0ba7432ca8c280bc086c646c721a181a1e06d106d78192517ec2e9d0c320bde0b308652832ca1ad51adc8684034401b580da8065e433a86528923865283110311d172c10010c5c86cd43420341c0d78040d42128b068200a1751121e86f246f3236ec1b7c0dba072f81b90083085ec426508479169865e85d3a15b13b562b5e0bc086210cbd0a5e450f8143478741b491b4e8684068781b140dac0d9e458b13b70311062e85d3a1b591b5e8684068781b341b1c45b20a1a19560ba8865a4633818d42cc417810c4218ba0c5c8ba7432ca311cf92c145052fc13442f6410051b7e0de704872243d08ea42024544197a212026de20e0243e0cb48cbe02df1b8d84ab049a8244a24fd10c41169116c9e5f022610098200a1818136ea28f04db2131008b4842d08310dbb06eb1f8f861b0c5e8244a6a4d121c84a00fc7a19691bb491554371033988e3414803c2c10010c4a1f104da9a153883ec36e80dec4026080285d446eb21bb11b7606e006dd0397c1bfc09b644dba1314098805ec4269041884dba574445b416a40b481e32446c18ba14bc8ba7432ca18c00c620654467f9604852f233fc3e6e317a24ae12060dc00dfe3b450e7e43a1236ec1b8e0dd6072b81be482fc2e9d0da48da743420343c0d8a0d9e062f218b90c34786211cc140608008a5e428f018e40cac8ca7460b01820191e09da0fc5227991074130a44922e9e0c8a08df0653a120513be27fe0c100c0e0bc121c61d9d0dfb3b450c3f15f7040042330279d0b2a88370aa30dbe1d0f055205bb0af7872b8ba6896f87a9851d053a852fa14910bc4311c32f42e9d0cb2a22b032f21b591b5e8684068781b481b1c1f390cab0ba7432ca18840cea05e051068655861b02dbc66f429790cb286a6036b019790c48052909cd0d17036684a9c437c488ccea412843ed022da1b4e8d0f069d01ac910641005136e89b6441f901a8d17065988e706c58244219651ffe0a2f048b8123412cc78a20f14887f3afd0ba7434aa49850d1405fc036a865585d3a19650cea0eda50f1287910d080d6706bf036180d9a062e462ba2f780bc086c6434301a80133e843610f302c990aea15461ffe05760b750ba743629a5290ef21a101a8e04dc417d0fff068b81a841afc0d860366813500c5c886f42b401620a98c2e9d0cb286924693a1a550d080d0f034501b141b3c06d510d08655839705d282002122108b808ba09030692434aa1a100d1421ba436aa172851f853a8ecd865e85d3a19650d8a06d64313040045d3a17810d8c8686035001339133e884e30c90400436921b550d08068a069f81a54133c884e02150906887586f690ca0400833a8321c25c0315e174e8659466b031bc3e72315e0cb48e7e03a220038f1ca2e3cb43c1188127c841a120f0ba7432ca34bd0d328d0f0345036380db211fe0bc10c870bc1040045d3a25d80978097a04bd83a580ed0079a07a30201c101c2150449b085ad0bbc16f8673c297909dc200010b7885c4793c191432ac7e0824ae5e0a42d820be1e4f061818af06842f070488452f2196542be85300336019590da48684034b012413ecc3c9e09108a5e5000885450d080696092b8124142a8053a42940f2783592343c1b4e474a0da4474a14bca000429b10f40803214b45130a5f8244229790cb28f274cea210c8417a21285063a84e50a600a3e066d819b029c40656424827e183694297914be858608e921b491b4e8684068781a580d641257029d21e490a4a052040b90669429685428200a29790ba89f82105f2495c0d080692035881b340da40656432aa31b8190c20c742c3045a10dc00dbf06ff0385c0e6220fc029d25e090a4a0526046381e550902846e02852134009a2041842f621318407c09b7479ba17d00b1016011e750a5e432ca28e80a6020eb032f236b91b5e8686068783538205e8450101c211690b1011ca1e750489452fa19d03edc86240322819101a9e8c5743caa1e791a1e0618106b8150914ae049a4a9803ce90b1080e20912870e4388a36ec1b8e06f6072f195a88b4870e8ffd0659832ca33b819de065548e9862e83490580c483c297d1e4e9f50052fa82300c4a054243172149505a4823832cc80f440f88f274fff0495c162c0f3a4fa8882cc3c944b282724122109128a5e452fa82300a848525104c81269094a0a57024821e55413e8a3e061b014e918bc8d6643440d9f8fe907f610f3c868405ab01b34fb241bd91bde86f846dd81b800dc40dfb070381cc41c0c09ba410106a6036b1f7b8387238791c3e8dbb06df01b800e020e5f0382037f813740792500705d486d38656836b2586831747d4440b887924200a1225130e206c46dd837581bf6045a4f2f826bd095a042d0f2104188244a297d0ba886f603830397c09348a570f432276c0dc00dfe03848477c136ea04109f304014244a297d0ba885424be881c391c3e871046dd81b800dc40dba037b0397c1bfc0dda024d21169116c88a7020c220fc107c11df04dba27dd17ce17b233a83c9e17ce13e64040175209128586100e81269406a1e4a0d1a06a2026a086f8ff8a297d0cb4844e045b237591bae8dda46dd836f80dc40701073f01c100e2009ba02900150909c2852d030f066986ff01cc4cf3c67944dbc297d0ba886f646f7a1be11b7606e00371037ec1c0e07310703026e80f24852004c39e8b832ca1a590d328684034501b480db20656432aa18e1001433e8334c191032f4297909d03c9e130e26fe0cb286964fc121a100d9a06d2062f2335832b41005087c087608310a5f4eda1fee85870f3a8eda0a5f83668c5e852f23c9d09d0087f3f3d07400d1a113584a38542832ca1a850d448d4643420343c0d1006d606cf01b500c5c8c5e432b219550cea491e0cb286ac036b027f90c8a197a36de174214bc8659464787c2d0da48684035601b583c4627fa093486f646f7a36ec0dc006f206df9fac8234090f8200a19690b581e39020c2233c121e9e5e43792425d0b7c0dbb05c71d8a8d4204a48200a36fc1bce1f0c083105200a850542429106698ee40418835624738f85c19650ab80569435aa1ad90d080d0f036b036780cbc8c470c5d0f274fb1a16183f0a9007473f21d011b7606e006eb01bc81b7e1f8404872243d0802845a445b210b0107c106214bc850e031c8147827941a10fb347de90b600b0f1e6f0659469721a650d0c068a06a701b643edc197a3ef0846835270489452fa45a10dc00dbf06f3840fc3eaa049a4fa81e53852f2189086f4297d0a4009872055044e116d0dda4cf08ba6835301148817c4a9c79bc29790c4a062e4366a1a100d4c162e429301e5520b01e4a0b5805b005af01738f8d41005121c890f423a9039852fa14803c94122514be865a44ab814b4121c86f246f3a36ec0dc00e7e0396819a516ee174214be8987029004468f43436793e6e8d0f03221ac882fe05e0887785e0832ca1b351b3c8684068781b581b4e5d82174e8d074344a1a100d1406b5036681b200ad28c5e45ef85e0832f24224f0c410050ba88dbf06ff01cc4083089b744db21348d48c297d19f60681053b829e814fc0540034001734f84479d07b7c1570f3a4109020c41b4923d8369e08d4121614bc850d064786558200a12250cb49ec00f7827be80cd28e7e46dd837580de4045a445b22558f22c17510cb48616061787bd07b3436f86ebc797d112c0dd7486804e1852f217513dc485e802f4818480ec207e203faa3f5d3d50860a022807ac07bdc10050ba8865a4334a5f441cfc874046dd81b801bac0e2e039c036fc08b48450045387b30083084be026002f1c0c8413e608028a5e42ea22a18151c0a8f075703f180f708fb647dda6f88d94c29790ba8865a42f502f580cc8076403f281ff81fdc8fda430507a803d50845007bf218940ab80b0f027406d4d0c5c8a960d188d9e8200a11691bac8dbb06dd037d80830847512bf07b44f2fa22581bac8dd746dd836f80e0207043d110489452fa45a10dc00de70487212b012ae05d242a1239791b8e1c4623be09b74f3b09bf84dd013104df4122514be865a438101c141c3e072d03a0026e8137e854244af014b40ba286720cd30c8f16750be60bd904ac0ba50569495486b682ea215b90c0215c60da8195a168e1fa2289c488209128dba46dfa36ec0dc006f2072b837bc121e9df4174d09be4270a2fbc61f4225845b4243d230c44d63b64297e080285b00487a24390ba48422023f22cec2b74297d0cb486f646f7236ec1b7c070e072b81c340a8485d2433e052e8268869bc4db420f8242c1c111b7c1bfa09128dba46dfa36ec0dc00dd606f7822d90898126a0912865a46dfa5a1d0dc00b8e06f781d00226a9a3409351b7d08010655436921a100d5006ac027609fe8244229790cb28a2e067f853a8527865e871721c610e328dbb037001b881cbe0e7e0396839ecee7c18882f0436bceb0c37ed1bfc8dff46dd81b800dc40e7e0396844d51cf677ce174e8bf7133d0d07468721a250d080d0f034501b341b5e06c80eb0916c82ea237193be48dc703070305c0e6417b20800840d4437a341d0d08345e0942126a3680174a1b748dbf4b43a36ec0dc0073c03a006d0089ac297d13ac1ea608008a5e42388237c081a90da4683a12c8ee84265c206c15842b8410010d8c8d8f436421a180d10068a035681aa80d12774e3b8e1002081a84ec023884fe834216c382ea22d7c174c85d24da02305c0c1c17b208d4243e1a0e19fc081b09064483a11c0e42c12210d8a8d8e43420343c0d240d2f3b6f068a036405e0823281538e444124124ae0470120d04ea0f251c86120d04ea0f5d040042b622b5d3b50854e055f107a85ef82fe82f041538206c2e9d0ad88ad742a6815782f0418943db410050ba884be04bf09af89dc06b58342069682df1d98886c0daf8b0d0696822504a482e505d08264041882de02e5c0b1c2cfa083084ca13ef08de120d0684034301b580d9c1d6118bd06e00e810e7e0cd3078442340243d3b0490cd1bcd05b105af8f168200a1751097c04c009f10401452fa17511ffe0a86054702a3c0a90054905eb83ab81dce079a03e503e5c0fc08fc607e381f981f9c0411041382f180bcc1b6e03c5270450d0409d73abb0a5e432ca19f886041a106dbc122114be8ba74e1683ed939260b4f0e86a2d5c1f769d320e87015090a4a0a570e3221ee108a01d3643048303c0bc086c646c721a181a1e0d3706a7034bc0d4812570e9ca24d80920847005c384aa8ca9a19a82c50433e09128a5e4e6ba29b8e47438791c3e871046df01b800dc40dce06ff0376808b488b6422806a50174e87b84587815700c4a1d11430301824181e05e044dba1b191b1c898703430343c113e8d7a035c02b9cd85c297939ae8a6e36d31bc114bf0489452fa1969189c10694dbc81b801bbc0dfe0384839e839e2054242908148822aa045a4e4ca12b80ba48e5746dd839b81cfc07440313019a50c9433ea14be8a76029601ee139ca9ce84303032bd0a0a26da14bc9cd745371ce08ca9a18f83956846d45bb91198244a1969390008b6449f8251839568ba6431f19b0852f219653922867e067f014e40cbc86d646d7236bd0db086d9434201a181a1e0688034501a480d6a06cd06bd034380d72069909118100109108a5f4483a241908c21c980834a6de40dc00709073d072a514ec1cab431f0654d126c4c0e11bc1036195c8a0709f5040042442297d0a84852102910455408b4845003dc27265094a0490423102c3c21ae10363918122609108b5707dda231c08e0124214bc84e80f711c4e0e32212250f709c83024d237b91b7c06e908a9056c48f289078344069482390119486d4297d0a421b9d452fa19691bac8dd746ed236ec1b7c06e2073f038ec1d0e07100397015090a58066942df018f8174c9b8b0673a2d180fb8861802c402a5821d212232c630489452fa196908b48dd646ed236ec0dc406f60394839f80e20072e024d214840a84852c0334a16f8174c85d145ab85ca8244a297d0cb48c4e02528295c383605424291070e008b48dd646dd837d81cdc0e7e03a206be10cd284ac03250189867d41225095c095603dc270b1168c05a50834a3eed0dc00724167f0b5f370d0400424422c3c254e90e508748367924ae049049118343c1a4e06b60483a2b5d08c40abb081b07104dbca1b88168c0b5f05ab837681f6c8fbb4db4845a8244a297914be8cff050f8275c37be8681053b829e80d0010074be8839f91cfe874246dd836f81b8e0dd606ed838b80e7006e9070b039d80df2045a4df106f900934895603dc213a037060fb64dc322d580b5c0ade464f0190808da050a44d709f78244a124422a418180c140ade1f6d0a5e43dc213a037a68606030503ed915bc871a46e381c00d65c18444db41ee137060fb64dc3216b816ac1bc60dd221bd91bdc8dbb06df03758dce4122514be8491052b86ef50a401eb6116c95140af908c709030489452fa19690a8497d1070f21c410e228dbe03710371c0ddc0e4f06ed0397808da045a445b212b80ba287ad42270261c0b82867113ef0489452fa12690a421b9b46dd83758352822da0dd26e1e14be865a437401ca41cfc1b8a02a1214b00cd285be0dc3a37690dc4072e02e505d184c389be8226857c838821b881bb4045408b5106942b721b8038c416a436e0843504338488d289c5d7a086808660baf25138206c1c390e20871146dd81b881b8e06f606ed0397882fc67503dc42e38334c297d13ae6da2121e890e42341a3282281b1e8244a313835481ac7422406ced08ec049a437b21be51b760dc706fd81c381c5c0e66039e01d08200e1b500d901a93858781570361e18ba189c048402b706b3114be9b4602a12654d0a0c063e195d0a5f432d2148813de066943250cae832d21961195e8671067b0669852f233fc14bc9b280d49a1215168c05b002d60379d1f6c8fbb4370018280dd8045a422801ee109d06c7a189c04610d85236ec0de40dfb0733024390b6005b1359907b84587815700c4a12a74366a36790d080d0f06b781af00d6c0b0642b4a2a582b941b350d080d6f035e015c85834122514be86f606fb01c281cfc049a48038129414ae1af84257067f90b6005b107db22c3c0c146bba14be865a422d2257d1bb485c80371019a50e2005220a8504884244a297914be8450025701ee109d010e5031284a9d092086cd436721a100d0c06a6069b06b3d0dc00e1f0396815090ba28a3a027a82db8127c8a0e4299026584e7431381bfc07340308826dd130e1eb61a1e0da70cab0489452fa1969189c08b646eb2375d0dd88dda46dd836f80dc006e2037b039f81c760e4f039a8379c0e20072e024d2401c14ae047602a1212150a400522046b819a5187e05c8057d017042e8c297d0cb48468029086a50116c8dd646eba37691b760dbe0371039f80df4071008039a37822607ad8487a4618834c26382f64371c3994100509128dba037b010610894126a1b748dbb1c1f04f8427d22638321410050dbc0708020c220fc107c13e2091285d4424d21bd91bdc8dbb06df01bc81bf60e160242a26bd136c84f6080ca1800284c175108b48dd64376236ec0dc006e5038a037f8086289b643008564863f81870673c100509128dd64376236ec0dc00dba037b0379c0830844a041f1a3382a1214b0334c18e82f04100509128a5f432d222d91bac8dd74376237691b760dbe037001b881b7406f6073f01be81bce0710020c2401c08d40485423b012690a4205424252214b00b7c19a6090a847609350d0f035b05698290854282f921b250d948684034301b580d9c4842080285d44627036fc1bce0dfe038481cd0083084c60235026dd23be09af4242a18450a080be713ed0489452fa196916ce05b407df01f15173e8512089c903f8200a122514be88be045f8121913ae0de7437001bb045b41bc91b761c2a08f21097121d19f40801040045d3a19650d4c06c502f0242fc0c2a15bb09cd0ba7432ca3098184e315e0c74165223be17b2080089064483a57b0980c1a1035ac45bc62f426dd23be0c1f0bd905ae02aa856e883f86d28371072e85bd91ca8268026384d7c10051cfc874046dd81b801bac0dbf045b2225c20c4100109108a5e45d3a1965328284b00299012c4329219ae42050221c088807600cdd267010baa0bde030c9681832ca58910d0806d2032b23358b15466c82c488684036681b4818ae8656431c162885d3a1754b16c43b0334c18342f642e9d24ae86964697234bd0d308699434201a181a1e0688034501a480d4206b5036681b480d2206a006a7036380d4a06d9032aa195918dc199242eb12f282002122514be8ba7432ca19691ffe168b4613033580cbc86740643842190c8a064402f0216180f828fba4543815101d5e077407cb01f781f7e87e203f28203c15ac047403ed2120916ac0461026e058b9133e8b0e026b23edd098205100cac019a51cfc874246dd8371c1c1e0e57037c827dd14f4052102e922e3c24d4297d16f40522089aa44c44fbc122514be865a452b814b009348669437ca371c3a1436ec73f41001174e84bc04bd03a5824ae862508788d2e820022e9d32748807040701760176e6102174e86594c770646c324c18e74613818540bac05d9062ba62990d9a8d9e43420343c1a4e09064483a1188c3c4100109108887022201d80080404050b6106101188c11d428fd040042442297914be8ba7432ca3ffc184c127d0c73a241d110e0444075f21008080a16c20c202311828fc86d246d3a1b510d080d0f034401a980dac162446cf035b809ca8529031722ff80cbc8586061b012e813ae0eb64a38a11040eb2962115ad040045d3a2a1c0808080f05d782ed8bb8c100124fa09064483a635908c416c20c5323118289c040d4215010a02d8686840353054d0272c2979318698cf0c68861eca9a4550c2ad813720cb298c5466d813711a8e868406af01b48147e84f10cad17790a9a98bc8c4da62d42ef218bc4342061e10c32629614bc8659435881b480a74865642949247820022e9d0cb28cdb0c52a1a100da4065645ef058a008ca18a64a27051f90850103630c85d7a09108ba7432ca1a580dac18784248219790baa094e25ef0400424422e9d310694e2024822378129c08df023804b3c311286840683861e1081a85d5041d967e832ca1b48278c0655432b219b0b30c29790cb297790abb8197930e08c6f0c3c21a100d6213c62c950488452f21a580d4c06c50248242fc0a504e5614bc86564369236991b4e868403430343c0d2c0db603590525029d41001174e865944070203c30a28c260613832dc18ae86cd46cf21a101a1e06d006938369c120c95ec0cab040045d3a178124fa06c54363224190d0806860215011c808e204280369035380da2102d2bd7040045d3a5fe1150e18320baf212f012f4074c079783d181e8e17ae4bdb1829820022e9d0812076002f0249f40d8a890743421603820022979174e865947ff85d790978097a03b503cfc0f428f4607a705eb92f7685250294814980f2a98104be90195919ac065e49dc16c3832ca60202c320907432b21a490d0806d6293d0488452fa1184093805100c00a31b8be4c19650cac86d246d321a100d0c06d606db0337832f4100114bc8a5f45d3a3ffc2ee284bc04bd03a580e98076a079783cfc0f428f4607a383d382f5c97b60bdda14940a52052603caa5f5d0d08069203690241d0cac8461063702898be4419650dac065e4be801959118e58662f86297e14be86594637033580a20172c42308297d0f24852002750261c13ee8e0f4384236ec1b7c06f6073f03878213a52d614bc853a4358a1a100d4c58ba09108a5e432ca14c0126e0a3e0483a5e1c3494122114bc979f032b21b490daa8684034501a580d4c06950248224190a50094e138f0488452f219652f1c090743492349d0d080d0f034b01a980dac06b20248214a009c894d80a750a5e432ca18e02f048530027885e0d0d0806a6036b0483c2724357851fc29790cb29779032f214a40c48053a427224b24358c122114bc86d6436ca1a100d1406b1034c9729820021221174e86594bafa1028110e044403b00178125ee06c546c721a101a1e06d206d78527832b45d5008008ba7432ca10351a0e9220434203098184e06cd18af0400424422979174e865942a301f842dca972a431c05b0d0d080d3f06a381a980dac065e4294818902e5e053a449b828ec2c320907426e019551a4c86944272219140d0c068804cfa34f81a8c098609ad06b246878349c9124241d2d1a349e0c705c9e092085280a750488432ca5c680cbc86d6436ca1a100d140692036901a64120c96c70cab0a5e4294818902dfc16190483a19550d248d264693a1a510c8a068403430343c0d100d3f06a381a981abe06b206a3014e909b804e444cfa135909e028fe14bc96f94342035780d625b120910869606a381a9809208488452f25bb00a7486b246878349c24fc241a091084f1026e01399129c0906498b8d268244229790cb286564369236991b4e86d54b0ca1a100d0c0d0f034501a581a8e06a6036b035fc0d64069504832231c0920852804a7014e92d90065e431210cf8a80865982482237c08e05986292a14ea0d244892174e85d502eb02eb8175e05d80b0984918244009064483a5a79080084884202811c808e2168a449b85a900cac86d246d32369d0d080686068781b581b6c06b2247b0ba7463782f782c8415770b308655820021221081a8887022204bdc0c740659432b21b491b4e8684068781b581b3c065e430c968b8687836780c4a315e08008405046f163586dd236fd1b7606e0072b81d00848c195925ee4eea2770197a09108a5e45d3a59702c908c6f02f88491826ba96420483a195508c4163542940253811be04700b30a189018ae86cd46cf21a101a1e0d3f035301a8809ac4bd20cb2865e4324a36b90d0c1b4614bc8ba745ef018640cac8da646d3a1b550d0c0d0f03450357c0d6406950483a118808c80a3f029d214a0b1ac10010cac963c436aa20e80d1458be0da48da743420343c0dac0d9e25e5065642f9236990d0c1b2a1ffe0759458b8ebe824424a28248416200c34056c48b70c5e834a8907831284e4831292eb8369018e832b458a028fc4bae0cb28624085fa43bc32f41a980d8a10bf09cd0ba74b01a1a100d8a05e0485f84aa8a3f41a10366c1b490daa8684034501a580d2a582608008488440b011701174091e077d81e00a17c494c24c21257120f0ba742f802f7c0cac91d318bd06d202c886568af415b2832aa2ffd0da486841b2d0401489aa1b801b7e0418444b822d91bac8dda46dd81b881cfc072e226706de46df06f0827b0509823895ea83248655823906498342069282442297d0cb28fff028b028bc0a32075403b883cb80f3007c903e501f491f4e07d407d703ebc0f6c84ba0ae904ae0add42f68ae84446c37644aa80cac8c6e052fa17511eac89d7051301138130e0520045b244c11bac86ec46dd81b801b740e5f06ff047702f6410a427242e9d0d4c06c502f0242fc09c885fe0955065582002297d174e8fff0a59a2a1c0a88054605df81d581d5e0ee603ba03e580fbc0fbf43f081f880fc807e505d782ed81ede84ba0a99a55582aca15894ac6056490d080d97186f0a5e432ca1a580dac12570a89865e8a8ba13712a7c35fa14bc9581434201a5824ae14cd029d22718aa4429790d6206cd062ba27180a749257434c21a200d4a137214bc852903120315d0d9a8d9f434201a200d2c0d66092b853a832ca351d0d4a8684034401b340db04842091095430aad0538809208937024f013711a8e868406bf0b26826e230dd1a8e86841b2f0a5e452fa1294096205280a9c2550c2a94861803d622758089c549a2a7a8624062ba36791a1e06b605878569832ca19b00cac84dc436921a106a3c4b4432cc22d909488dd746df06fa852f214e90d62868406a384dc8a8e151286dd8dd682dd0b26832d21bd90df28dbb06e383a180e8410070334a2de8673c1225116c8dd646eba36ec1b7c06f6071d8126916f615fa2968868606bf81b30186e8659466b033682c9445146ebc14a4a674543d24ae94c21a5d06594a68228e829c414e54252853cc29f215004343035fc1b5c065e4336019b82c9434980da20da60240a195511be04700c930488431204b3d18ae894e08e88d9e823081eb109128a5f44eb01138116c8dd646eba36ec1b7c06f6037d0525824d4122129ac893709210659434b21a650d08068a036681b480db20c57432b218900cd8197a298404884697035fc0920849e164d0a5e4a65014e91acc868806cf92a7852f214940a4c14c40f8306e01b7f09d714bf0a5f44eb94c1834314b4852fa1eb1089c05200288022d91bac8dda46dd81b881cfc071008038542836712a7820022979174e86594a47212f012f40f2747a301e9825540656431284b40293a0c574366a1a100d4c04e44294818e032f429790cb28cd6032f214a409c892b80d4d0b7b094904f1147f0488452f214a00a600490424e0cde82002122114be8fff09d705195110e0444074fa3af91d8e13004623012e828fc89d728e30ba7432ca19550cac85fe0643813950d4c8d4e434201a18278c8dae248f0a5f46d3a343c1b3c0c57430c01d39089c08b642900261c21a2375e0910943e4a2304e51289c1223424603b69188c12aa05d3a3ffc0caa8646064382fec256e868406b781af01b0e057202e31263832ca341d1a1c8684068781b48278c8daf24950ba7432ca18c00f0006564911a1b490d08341e174e86594a10850d82728863003c0050a832b4100109108ba742ed050b908b80eda493e848285d3a50910bf80655436921b550d08068a034b01a54a114494c24c21257120d0400424422e9d117413f509ca24fc5281a8684034901ad40da40655432b217f017f61253056b2495c0b22241e0cb28d07034b01b581b6e125709ec04984120e924a4244229790cb28da7468781ac8118e049044a7812a00a748cdb032f2321c33cc2e9d0cb28630096c07be8244229790cb2939449e0a4f190d080d07034b0495c27b00c574930836791b3e8907468781a201b4e0d660463819590920866c04a7853a820021221174e8bfa02fe019550da886d5434401a281adc0695056b2241d107608c70206a237824842e9d0d9a06d2062ba17f032ac2e9d0cb293b7062ba17f00c420655432f21b490d081b5a0cb286cd46cf21a101a1e06d606d381979190e195609108ba7432ca3098184e061503b003bec1ef48c574366a36790d080d0f068381a580d4c0d2709118495c120c8907446381241129e094e09cd0659498003a7c1db4131549c0019590da48da743420343c0dac0d9e09312311c0cbc8b0f2113040d42380118824841001174e8659463782f780be005f1063b04da02446135d49a08103510ac0ad6435aa1ad91adc8684068781a200dac0d9e036a1360832ca341d1a1c8684068781b340da40daf062ba19550cea197a0cb2934d434201a580dac1257032f224191a4e8695468781a281b3c06d5062ba19d432ac19650d2406cd03690241918ae8655492ba19d40d32865e434506d9899284cd026788684035a922a8244229790d2c125702482253c0a7492730d650a5e432ca12c808c4090743492349d0d080d0f036b01ac81b3c065e429d233bc62bc122114bc8534098da24dc12740907420f234990d0c345a26300b0f18bd06861b5d06ce43430357c51fc100109108ba742f021b151b1c86c843420343c0d140692069781a2424ae122304832241d118e0490446f01194206c4a2824fa122025e10dd646eba36ec1b7c070103821129852f214a40c484bae20568645133f0ba749090659820021221258e8887022212dc85d3a13990d4c8d4e434201a180d9a06d203630315d0cac8bde0bc1044e06eb08b68226849a85d3a4b200bc092d609550656830889b785d3a196517bc0c6f09678197925701b5a14bc852903120315d09cc86cd434206a6895c06c582002122114bc92a6422e022e8080c04824240a10d80a6412aa032aa1959256c8684036692a785d3a34fc1a8e06a6036281b580bc08c6f0846218900c8a099f20fd0da74687836780c4a498a0800848845d3a495c244609064483a4a5d0d0806c5036b0178124e20ba7493d86598244229790cb28d5e035881b48246886564245014a00a7484f103360a3f85d3a19650d2c8d2f434ca1a101a1e068a036681b481b1c06d92429094e219f124646231261832b22f780be00c6f032f2189018ae8d9e468781ad8915436991b4e86d443430343c0d100db60359035b8247a0490446f01035107648aa161e1606161e18ba0cb286924693a1a550d080d0f034501b581b3c06d524970488452f212c8096212420cb28696434ca1a100d1406cd036901b6418ae8655432b2321c19ac197a174e869248eb22e9d0d2a920e434502f780daa195a09108a5e432ca24dc0938053a42948197918de455a174e8692035a81b480cac92294687836380bc085f00587856c8244229791a5e049042590231c483c100110ce0435081b0ba7432ca341d1a1c868943420343c0d1406cd0369036bc0d90065642f022f7818de0c574312065e85d3a19650d248d27434aa1a101a1e068a036281b581b3c06d502f02315d0cac86240637865e824422979174e86920369024190cac84b2031d012410bc08d2f46878d8e829d2349d1a1e1aca098c477e0d080d0f036281b581b3c43760ba88bee23c7069443440d6e82fc0ce7831c0cde861d8132427041751136e8602135f1077135f05d445578263c15f48be6136f05e0434206c5862ba45a86d3c18e032b412051a1e349e2396369a0d081b4a0da486840d5906861aff0dda48aaa1b8816f4072e174d040148d8a2dec226a8ba6437001cb10e5c8dbf06f3836f80dc406fa06ed01291119e0418421c022bd0858243a0802848948d3a10e00878041846dfa46140dc00def0935048948cd0425c0ba4890e472ba1cb91b7606e2037b0376809348956115f04014244a4630093486f646f7236ec1b7c0dd6037901ba4115e890e421604548244a12b8095808af448721bb10dc0379e0cb48dba46dfa36ec0dc00e5703a0044e089ac215c22d4297d0cb486f6437ca36ec1b8e070e072b81d080a848ba642e922de88a242b5d1b3c8d0f0d6d05e0430d0c5e86878d9e883e049a8244a297d0cb48def070f81cb40e801135424d2174912bc05c802a123398334c1130089a3d7a0dc00e1f0a85061919bd0489432d237591bb48dbb037101bd81cfc072e024d219a50b90174a0d080d47035310cf837006ec86df0e3b833e06698244a297d0cb485c804af019a50a848e7e46dd870e83700e1f8370072d82e922de80b9019a60e5a074008038ba68257049a8370070984fba383d0e128dbb037001c040e0a09ba137d0401452fa1751097c074d076b01e640f40078444eb821fc20d289af43700dfe8370102a8200a1751174c8e57439621cb51b760dbe03700397c0e420e7a032c232b90c0005ec454701524597c18941576099f09c90a5e4293014304ffc10050ba8873c473da36ec0dc40dba072f837fc0bd890900268826d90872087a08310a970af1068606a704e486c72343c6d7c437052fc39f91b76395e0cd419a6174e86594683a438485e42e9d0cb28696485821a10184c0c272089052909c91086219908ee0296895f8200240142444343c687418941576062c42b522c190ae815ca09c48dbe0e0904dc09cd0dbe0e590dbe0e110ba7432ca4319184e10bf4844865e852f22e9d0cb2862c43172309819fc197a174e86594613909f852f22e9d0cb28d07468721a250d080d0f034501b341b5e06c821490a5e45d3a19650d2c8d2f434ca1a101a1e068a0366836380db21086032f233f82112062e462305e084dd04e18244a297d096a096f093504884846865983792379d1b7606e0073f01cb4200e174a0ba88c1e030605ec865d0490824421965123c197a14bc8cfe030c8c5e852f219f80c4818ba121c890f423c0235820c41a103604137027241144206c36ec37b41781081a86c8434506898200a175109a40602020c210844dbc1868577c12845d3436ec0dc00dba06f38106108f0243a0e80100720c5040146df8379c083088ef121d06ec06f781cb4116c845a4244a1749174c84ae04a3049a8244a297d0a400987081521b801bde070203828387c0e8009ba0803826f90a84844c052b849a820c21bc91b7636ea0d9a18b20bea26be14bc851e050b853a8200a36fc1bce090e4487a23bc08d4106209128dfb46ffa36ec0dc406f6037a0126908ec243a14bc84e8138f0a5e4294818904e7410050ba88dbf06ff038380e12073104d7a26dd0c0405ec45f3827dd09f2846a04eda134020c41005091285d44263026380bd88e5f4398a1cc91b7606e006e3837581bde0dc6022d21269114e106214be90040cb51002081b06800340866986872343c1a5e1242

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18021 22116 == pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18021 22116 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 113, 121, 145, 169, 174, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b87 b90 b103

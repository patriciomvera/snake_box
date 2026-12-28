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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 13087318147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))) (.fork (leaf 42333143932933) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))))) (.fork (.fork (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 120295719893927177397289094)))) (.fork (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465))) (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 84023517438318590189256710) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 18143619768341)) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 31337759301641)))) (.fork (.fork (leaf 31337759285257) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119307280507029)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10403078283) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (.fork (leaf 52228882915343) (leaf 52231030431771))) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 1368103) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952419553314)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702322573477) (leaf 103915996881045))) (.fork (leaf 134702859460773) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161715) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 135802505322663)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 35737953443865) (.fork (leaf 94300641405253634983526424) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 64))))) (.fork (.fork (.fork (leaf 192) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))))) (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 136616439954784637960077444)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (leaf 57729259970569)) (.fork (leaf 57730333810761) (.fork (leaf 57729796874249) (leaf 99135754527527676485877828))))) (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))))) (.fork (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59928551710789) (.fork (leaf 59929625469003) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 130305886822541)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 43435743043599) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)))) (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 46734814781461))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 119311307415701)))) (.fork (.fork (leaf 121510330671253) (leaf 134705007206549)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 1761367) (leaf 65427317907539)) (.fork (leaf 65426781003847) (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)))) (.fork (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))) (.fork (leaf 135804653068499) (.fork (leaf 122609976533143) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 103972048137830297584074776)) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 136903762043033))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345490641) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523)))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549)))) (.fork (.fork (leaf 59930162520133) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (leaf 1925227)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799)))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946225)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 70926084186217)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329169461)) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 113038991888536552793096246)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))) (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775554793) (leaf 136905775554777)) (.fork (leaf 136905775456473) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))) (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))) (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095)))))) (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337)))) (.fork (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))) (.fork (leaf 4260111) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260127) (leaf 4342047)) (.fork (leaf 4227365) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4292943) (leaf 4211027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4276567) (.fork (leaf 4227417) (leaf 4276569))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227433)))))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4358527) (.fork (leaf 4407683) (leaf 4432411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4489615) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4456871) (leaf 4473255))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))))) (.fork (.fork (.fork (leaf 4489645) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4407743)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4424145)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4489693)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))))) (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))))) (.fork (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072))))) (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))))) (.fork (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))) (.fork (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))))) (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 117659421818926) (.fork (leaf 14698266670) (leaf 123156980039726))) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 37850546188) (.fork (leaf 37984780302) (leaf 38656098346)))) (.fork (.fork (leaf 38924746820) (.fork (leaf 39193231434) (leaf 39595999320))) (.fork (leaf 39998783592) (.fork (leaf 5046837) (leaf 42149421623)))))) (.fork (.fork (.fork (.fork (leaf 5227125) (leaf 5309055)) (.fork (leaf 5390985) (.fork (leaf 5472915) (leaf 45639508545)))) (.fork (.fork (leaf 5653161) (.fork (leaf 5735091) (leaf 47116083781))) (.fork (leaf 5817021) (.fork (leaf 5833407) (leaf 48458424905))))) (.fork (.fork (.fork (leaf 48592659017) (leaf 5997267)) (.fork (leaf 6013653) (.fork (leaf 6079197) (leaf 6095583)))) (.fork (.fork (leaf 50606170703) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6349397) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8469e14c57b47a612c29868482d24114a171305a8858c42b361d9b0ff58306c3eb615db0efd8589c100e08751e0087bd415ea165104f68e3441a520a530b8e88d826d930c010b138249c3fd6161b0acd8286c3c6234c98628835024993080104d082a847d0130c99ef08294a419308030fee4fd26123a0d2897a4c2d24114a17130492834941a520a530b6d82c6c164d35498ff58589a4a93080105ce82c642e320ba71a388350c4fc21ef29324c22943d7609bb0ff58306c3eb616270b3d89c847be138499ff8878c2509315c90512879924093169304a18b9825f131f290f324de263ee6207093c4c20044bc2098095c4c5fac14361feb0b0d82e1c124e322092c4ca7c42d2539898ed982daa53131fff057382a343fcd3e898b8685a0c6d131eb510188208a75131db304e54aa26161a2271101887ad279130d43065c4b2261626094317d08af842d25288984d9831aa611309b31044c5bcc68e13f099a38821225e130c0112288586c14360d410628878c42b36179b0ff58246c2c4e084714284c42610360c1b052d4f82610020b9d0f6a856842eba1f890b558882613661f729e04cb24417352c098b50832e268130b9d0bae8be8414fa0cb89804c2c343e6920098585830e27fe31feb0acd4bfc664a21d9a9bf8c7f142eb127f186948350419b633f18b0d8286a47e31fb904524f7c678021de496f8c25a43cc935f18ad8897c613021f710ae44a7c61366176a98f8c3524173a0b13058185c0c11060c170feb82f3c3b860c6b0b35826cc2f661eb30b798222c19e63fb11a3887e24109215b10ae4825a43cd216b89eb8c260419e235718f58857224ae31db30fb54e5c63f1208490ad8885c62b921f7105d8826026ce31e510acd878c274e3165106944a9c62f66166b1138c350c58e13c718ae08c1c258e30b0d0fe14d1c61a921f250ef4857a42b913071858687ad240e315b104244fec610020b610470826024f6309430b494eec63cca0cf30bd98792a4763179910d84f6c62f3a0cbd1cd84d6c615e61fb304654e6c62d7a1dd294d8c560c18b20b3890d8c5e7410721d7d0aec4dac63eda1ea89358c7d542d693ab1860085e742e261743049087bd4157a09d30f1c85e0a5163179d052a821643dea0b3d041c4dcc62eba09b30b554ecc613660b8a9598c76cc2c5533318b8985d0c6bc13d318bcd8e344123609ed1c98c211c3b3929318b0d8336c1a5121318b0d8356a7c6317a10b184b8c6114a17130fad85b6c3fd60b1b053d82e1c164e1de50ece8567413da22509818c5ad44063166b0bd987d2a5fa30d410b688af424fa3175d0b418208a57a309e10b184cf462f66166a91e8cc7041a513dd18ef7879443f1d35d18baf87944169d39d185a4822942e260cdb0f3d87e1c124e24510694856742dd20d1d0ef28574c14a534d18b0d879ec3bc938d185a485c4c2b36179b0ff58246c3eb616270423834a414a60d1d0ace4f54613660b0b04458b9824aa3161b05cd4e54660a2161b12284c5461802179d050a878543bde15ed0ece8df842de93251860d8201a44a31e3305294f1462c361e7a9628c586c3f0d3451868e8294a48a31f8704938a14678021d9c9828c5e743c8e08270fee8784c12fa0d129dc8c5be43d7615bb0ff58586c127608bb051c824e273230c01045285e74113208670acb87bdc2c1e08b70fdc824445e8215d91648c586c14753491860085e743b3a0b870bc387e1c3fd60c1b0b0d8291c160e082706898784c12fa1fdd050a82454169939118f9287f14110a0bf89088c778c3c262e11860085e742f8e0c270ff58246c2fd60a470b1d87f74444208d90fec8c04613c2081106a04ff862e2a1d7497f0cbf042d2537e19b308201a4fc31db30645832e257c309ab0bd9823aa47c3336104524f7862c4e2de18ff582e1a6bc30cd30bc149786173a0b130f5989b84774121e185ce82c4c2de63ea11370c26cc1606170315c04cb862f3a0b3d045e8344a59c31625065c4d3863e4a2fc10fe18d184134a20e18fb5833ac3b661fb3064587c2c73812b6197e08e98266c31ff111b0c2c943dd13d6184008d0041a91356186a18335417860cb506068858614ea1fb49f30c30e47d012e61861c85ae26cc30c1b0bc349986183609ba9d30c2e74162634610b818be84604216929a30c7c94173a0b1305e187f0c16063fa18b9985a4a5f430b9d058985c0c5e413ba18f9282e7416261eb305d9821cc136617b30639831ac11d61dab1c504fa863e4a0b9d058985bcc13e61df304d985ecc18e60c6b04d582bac71432fc10b4985ccc60421fc31790c590c2eb93721851c85ce24e430b49045287fa414320d289190c7d6c19b61feb0b0d85f1c3c8e292191108344a62430d491a1082c4a7c431e5b06ad87fac2c3616270fc38c8867802159c9110c5e7414061ffd0fee4d086192615c89210c352416261ec90b494c0863e4a173305418208a5f831f2505998250c3f853bc18f2482524181223c18ab8835027b830b150aba85e34158217909ce0c30e4197129c184688260263831feb0fad487062eba3ec184c08bb063b560c73043949b061802179d066c875f41a821621041c4b3062d0609749a60c76a43b3924c18ff58586c2fd60d5b1060c350418121e4897a0c249c78023d4093a0c300414360d5b06a0820243c913d4185cd8336c3f0e25418f18858c41692159d0ece82ba42f520d289b20c26cc3d95264185a4822942d8a159915408586c19b60d3b045d879ec124e0a391e00824e43bca37818528824941a513b818ff585faa57030c6b05e14ce063e4a08c50f82879925b030c01050d8356c3c92094904048860612e20d409f40c7c942b7208b89b40c7c942c4a09430f5c4aa061802179d050d828ec157615bb0f238576410721d7d0fee85cf42df208f904b8831e456031f5906a04cc0618020b490bce85e643f321fdd05238791c1a8e1feb0b0d82c6c2b360cdb068d858c464030d291100c5b441a813c018452890042e253401940082602480308b305598294a50030bb30bd9827cc2b91) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8790afc4c3561a521e1d13544fd563cb2098097aac5754176937558439826024eab279504004ed562f72178e95aac77a466ab16ab194a8f5561366378896aac7684130135558b898294c17da1ee30bd185eb43c253e558bce87eb43b3a159d1c0c8a9562ffa0c030fee4895617461fdc9e2ac31b412e209489a2ac30042f3a1713044c83264153208f90f028568c54c927958f598dca413012b95840082c4c3ffe16f1064482604192a0ab50b668c6562f1a084d04a9833b25d2b1f890424833c450f13a9585ce87bf44ec9329586a485aac135609b30bd987dcc13e63314944ac76ac2eb930959fd8882565d8234149f8ac2e7416260b030b8185f0a762b0bb1064a891e2662b15c91a38833c43f112d1585dc855da6a2b156904e6494561772084e9c8ac20043d6a16b5150a832542daa3ec09b0ac24f42f7a175c9d0ac325413012a1585ce87ad42d6a0895056a85d72682b0b9d04fe85bf42eb9281586a485aac13561dab04d985ecc18e61f7304f9821cc2b9234711fd8833c43b1125e586a187d3a73cb0d430f674a7961802179d044c832642bb12ee593928db9653e20b4a9372c77b461c93ae5944485bca55cb1f9104344cb962f3a17130f718578c69cb0a530fee8249c2c361e469872c2c743d3920e58ff587aec11f12f6584c6830b26ecb3549057d49d962bfa175c9db2c26cc3b66176b053589c9410452d658b0d8249a6acb17131228876742c360b87182887fac2b46162705294999618da1fad0edb4a9963dc60a529932c222c2ed636810b494b1961802179d044c82a643ef128658600822942f3a1fff05f2828542c2a1e15048a85f743ece0b5704fb87abc2b5e0a1f048f8347c3e3e089f05c08210411ba0add134c856dc153e16b30fdc88c92694b0b490b89834a415d20d1d04188294c13da0d509b92c7c54130127258f9282c4c16663fa09992c26cc13d5232586a482294173a2ad904f78f9e4115a22450f5685fbc6d8a32450ef285f14124a30b9056782d44638a09fd0b7e85d743d5609ab0ed985ecc10160c8b04f985c2c68e225c505948572419e235c5840e82da24b8b2f490b298b2245cc131c585a487c94520a0865153c4db162cf61e7b04bd8306c2c36091b064d828ec2f3616310f1882d445b520b9d056782c343eaa0d43132282bf413fa16fd0bae820e43d5609ab0acc876cc2f660d5105e582b2c18ea30e89322c7c94520a0865154c4c91674b208a49122c2d24114a17130ba18bd045b32161b042d828ec2b7608271342877943d8a09c51c68858c46af20ae90ace82e1c3fd60ac70b138329c16860a530f71824ca4d0b08a504b283494159e20851c4282bf412260c050fec4e2163e4a290504328ec12410b2f490ad18f3e416e216ed1a484ec16169217131bdc878c4135217a91e7c876742b4630c89482c7c9416263679059985ccc2cca16930bb587dac11d60ceb0575826cc3b6617b30fd9831cc3ee60b4b063582f2c176616cb0ef98fec410020d490452821243f1216b112bc8bd045b32161b0add8209c69f209651e7c8568c5e920b2910b84f3e63c260805067c4d3e610020d490452877943d8a09c51c68858c416a20acf1abc831a42b921eb105868d58413013579913c82d224af30d490f5685fbc62f315b10678857227cf31f25173cc56e4159d36799d1c8c2e416922a798567881e444f30d29046d8306c3d361ed0923cc7ad46b620848943cc5bc417623d60903cc22943d8a3f991bdcc22942e26159b0ecd85e6c3fd60c1b048d8589c100e1f2704bd8211c3bca0d250529877b42b461d9d1dcc8774c1a5a1def064185c34162a25e11fd88da2261730b49045285c4c2c62159b0bcd87fac12361f5b04c38589c12f60847069487b143bca0d2505298f8e63bda1d9d04ce87ab416393a3985a4822942e26174306348249446b21de504e28d7642c62159b0ff58576c158e16270653895a414a608e90f7182d0c126535d985a482ba42ed20acf196c834b43e5a2f410bf78586c110e0a2c956cc7eb4673132d9840083524161a227110f0897842cd634710ae48fec42f660cf30fa5821242d6a1eb119acc33541301235984bd8b66412360d2d0fd687ab42f3609ef0bf78aa642c612e598ff58306c2b362f989d2cc5b143f1d2a598ad882e2264b30d490bb582bac13660c7305f9877cc2b9234710ad887aa27f332da90f184be663d362b989bccc2c74133927998acc824e2773316510b7a4ae663da2163099cccbd042b6a3d998b0d87bea5b330a7b04bd855ec3fd6091b058d87d6c2f360c4712a04da663c3a0a52934cc22943f723298954cc2d444bd1329985a485d0c58d237e90bf8834a43eb616db0ff582c6c10760a7b057d82d1c2f8e0b271e008e4645bd235a8968cc2c343eaa34e90fe14e4662e860c490ada8a9a47c3308a5190c877945e920a05150cc568c3c253219845285c4c138a1779052987b8c3c2538198b898344c12260ad31ff4c28cc14a52fe98f54857226fd31743107487fac3cb6083b05a3879245bd3086d06368a9a24bd30acf058687d541a8622710635859ac136617b306658772c3e960c0d0f9a82c543f6934e98635826cc19961dcb1874c7ed4181920e985a4822943eb615db0b13834a47802092512b482ba47e520c6d054f495a6114a17130b1887ba42f360d1d048d8294c12f609c50ef24a9a6120608390acc87e3a78d30bed04ce4b1a6114a17130b3887b145b521e310acd8766c2f361feb060d8246c2c4e1edb04bd8f0047d512da9852887e3a6b53094910988bd0273531f990fee4a6a616360d4698d4c77941a4a0a529f54c779410d20d251354c77b414a53aa9869487b143bc932a98bd98572a4553161b05cd878c259531d851cc84d2a63cb61feb0edd4e2a62e262f091b64827b414a53f299f10879225e53352904004dca610020b9d05898222c2d56175d17d08220c6a532c090b5c494a6173a0b13058185c0c3b8521298f06834343f692e2990d887f726c531eed0694498a6606208229d14c20e4436216030fee488a61236) (ReplayFast.packedGroup 6 0x2b0d0f288d80c14a639030ef28f77414f5390385a485c4c19d21e3306948fa743eb5360385a4822942c4e0b270ff582c6c14f616db0ef2833a41a51380385a4822942e26159b0bcd87fac12361f5b0b13825ec7fda0d2891fec594c7afa175f058a89bf24bfb0c01057e820e44bba1fd90ecc858c410c20d40937ec7c9416261f550617856e41a86237d057e8d0543d5609ab12ee876cc2f66163105e5823ac16a2160d0ff685a4a46fb23dd11364f5f63ca21d830f188566c3b361feb060d824ec3e763720973ec2d245e8235a91aa68586c1a52300d06ad87d6c3c92247d8ff58566c5d59287d8452823944f7a16c505a74bef644da37bd8f418208a4f7b3d3d0f568bd0476ba3e1d0b0d8356c3c0e08871b5e8faf42b6e098d1d5e4faf6114a3a59139e4daf6114a16c50ebb4eaf6180208a50b8989cf4196e1dc50ae28294c71a216e30f0e858c4561a162d0fd0835024e7b0b491ad4879242b52243d17564f4f618020b491fee831b45e822d991dae8d6a42c3615a90b2d8356c104e1e49121e858c42ed21fa11f0c87c22487b17130bcd8e344123615d31c984ff76114a16c5065b4df7610020d4314668b464192a29c091eecbb943e693ddd8ff58b7762fd61f5b1900497761802179d0acd82e6c3fd6161b0bf58291c14761fd9041c82e643b321fdd066c8350269bb3c090f18493767f620b15045a4a3766e620c6a986ec2c34542920dd860d8206a7ebb1d9d117a856726ebb161b051d8a79276bb1627059387fac1636159b05c385b6c4a81255d841187f0c2d063db498aec7bc42ff1215d918e8325a7cbb080106a483244152216b89d2ec20ec53c92a5d85c38767264bb36710ac748976114a0bc5190e4b1763c8616929a2ec59443c61245d8f418e17616da08d2942ec7c941626088b0bb585a4c128616250b5c4ee7617321fdc95cec79cc18d622710b704f6763b52262d0f184d67616a21eb892cec300410721fd905108ac02433b16831ae84fa763fd6168705c38f1a24d3b179d0ba187f7412060a470ff582d1a593b326505894d27610020b9d0f5982c2c111616ab0bae87a6413020c3917944ec761a921f2505348b7c2463b080106a4834c416620b88928ec56743b3a091d186a4c4765bc21f5a908ec987410013e1d91fa824745711361d8ae0821224c3b1eb10f5485d041091321d8ef68774a443b0a7b1dc08b07660220c009a0ec22942e261e7b04938e3b43bc9201d84c2822927fdb0a530592877926fdb23d1053d49fb643da0b129df6c7d6c19b60adb0ff58586c1236083b0b9d8791c16760a391776487b61116176b1f964bbb679da179c9b76c5dac4ddb28890fe14ebb62e7a08f89576c5e7414761e471d144f3b62b32324c9676c76cc11e534ed8f92893b62b720b769c76c771414a528ed8600828443bc20d409fb6c22945a2a3b6c9bb6cb4541149276d86358208a76db1f2505bb856e4122237ac9eb6c249c5adb26a912284d5b63f521de492b6c2d24114a17130fd482f146d321e9c9736c29c41a81366d8b38825224cdb1ded04ce87674135a0b1c9136c2c4c3eaa1f3505a587d2c136617b30bb5859ac2d261e430fe14deb616ee2a2d04868cab478021627049387fac2c36159b0f2d8286c455a1e4904a48bab6180216310f1887e8418420d409956cbcb4455b086d0586877da595b0b130f79877cc3b660c73064582bac7e5b292d0b494bcb64e5a16711ad449cb6169208a51ce88586c14360d5b16c0880b41a5227cd17064a4b63e4a09431670484b6114a16c50acc8aa026c5b1e510f18498b62f3622290ece4a8b63e4a0d430fe1831ac1366088b1e4487f143eee26410abb480b618021e4904a482fc4430127cd8b62855da779b0b49045285c4c3ed20b250f248796c1ab61feb0b0d8589c3f0e3ecd852985bb43d3936cd95f085d724d9b169318108f6d2559b0cd91cd44cb36114a17130f3d87e1c3bca15d304ce4e336192a2a889466c7d546b1930cd8b6a85ad2419b0c5104fa8bfc43c61374d8600858c42b361feb0bf58576c1a820bf10f744d536169208a51ce88586c1ab61e49047487da42b3a1de5062382c6c2af5324d90d8820e47b1a0d389626c2d24114a1713069d822ec3cf61f870493828e41a721de50b7482c94133a1ed305294f636167a1fdc96c6c23a42b39358d8f9a8a9c43e95398d8bce856d42afa17b490c6c2d242fd60a1b0ff58586c3cb60b87066d82524791b23d50ece4b2361692179d0b8985d0c3d261e3304ce85ea42bda370d849c85ce4761b0abd05c14ac3610a21e309986c2524426224509e86c945411492d0d8600821b412921e490ace878843e1217cd0ada4b836114a17130fad8236c3fd60c1b053d82e1c10f61de50ace878cc2e49280d860d830ea601b0b490bf58286c3fd6161b0acd8336c3c6233f58528834a247eb0b490b898286c5712161b0f0e8336c124e24511354834a25deb080106708f0d24deb08a50bdc8319a55eb0b0b04458f98245eb22211c0c4f3d63cb60d5b0bad87fac2c360b1b05238589c3f0e0a271f2a4ddd615f61efb04fd87fac2c36091b05238589c3f0e0c271f2a4e5d611160b8b0eb5832e43bf215f904a187bc42ec53a758f92823c4104a15f8913ac30041692179d069487d6c19b61feb0b0d87e6c3d760a1b06a08226415322c65047c85e8c16e13db5852185d725b6b08010f59826043cb20af1126a4c6d62f6621b5847589c927d6b0bf70f01830042f3a0899064c82fdc2fb21fad165ac20ec1476163b0ff58586c123616270fc389144184e3dd4939ac30f41a8617c2959ac2e74177a0b58919ac7acc1766087304d985ecc18e60c6b0475876ac4e4a27d0971ac5e741a362dd5058d8300c2ffa0d470fee4f0d62ec20980961ac2004130216e11c1ac7acc13661e72981ac2d242fd60a1b0ff58586c3cb60cdb12288252447ab1da906944f7567032159c96eac5fac14362b890ff58586c2f8e09271c0c891425dab08a50bdc8563a4dab08010f9282bc411e209811eb087acc3bd23d54926ac5a2c1716))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179d13758d46c15ae1fb5064689c6c7a82161b051d8791c104e1fdd104dc5e745f2622210f5e8344a4e370b9d0f5687b5c15aa15cd063e8d86c1819351b846a8c46a4a370a030fcc8246c5c35311b858a87cd242371f250442857e25c37163b041c4d86e73820ad0930dc2c4c1906346b05218d6cc3f860c6b04d982e2c19961dcb049585dac2d260bd313b587b5c3d5a34eb064b8cbac6bd6085696f5c7ed43fe935eb846a87cd41a2a2e0b056b87ed4191a38a91614830324dd71f25055287a9442b932eb8f9282214184a096305fc4d3ae3e4a2b6b042b8309412c61ff904ac85e5a5ed71fff067687e324ed70ad50f318573256d70b13046a87cd44ad61fd310b087fd24ad7179d0ae687b5c3bc60a090f248796c2eb61feb058d8291c144e1fdd05d18784a58d70cb90bcb4d1ae16260b530f298290c3f8627ab05354feae13660c6b11694deae14720d3893d5c76cc2c561f8c95d5c5bbc3e2e0a9f11554f6ae3d06169296d5c23ac2d2535ab840082e746b662d0b0fe187ad42d6a0c6b066a826cc130216ab054a85d724557173f13954f2ae10021f3506608c8ca4957176b0475826cc2f660b4b0635826ac6e5729d30fe149cae1002098f0f9f832fc6496083d044a8c52c3d6a1f3506508fd2c69963fb104c0825dc2e8208c1141585dac13661ecb063589e4c191a2eb30baf4a0ae162627250411831ac14d609b30ed982c2c111609cb05d5834f41146169305e982d3c4f260c391096832342c36175f1a0e875d43c860c2f0be282fd42d712ccb856687a3269971eb305d98e32e136617b30635886d410453f4b8b4185d7c56960b4e93a5c23ac3b56375295a5c3234433a1e3105cd8586c4bba0a3b134e856644361314b85a587d2c6b6609b30bd985aac2ed6166b1ba94c92e10020b9d05898d3cc7a16175d0b5587aac13561dab04d9876cc2f660c730f3982d2c18d60d2b0475821cc4e4a1fc3178585ad43e6a3fb1177a82c54192a0977057085d7c191a24b3059087c842d260bd3041985f4c71521dcd04d68277a5e170801158587ad4192a33589585c2c4c7f6224b3162e4f42e11aa250a9685c7acc6f660bb29285cb82c2ebe3e0b0b5a8290c6b653e0b96f98a82a5c171e83058a87cd46e6635b29505c32341486080105898d6cc3f861f3506358325413661eb30bd585dac7f62098104bb892cc164208a1193985a4a5be7080113928230c3ed608eb06758d6cc3b6617b30fd987cd417960bb30b6582c54192a1fb51c194d3ce173a3b73139285dac11d609b30bd9831ac13563db505e14edce173a08230635859ac136617b30f598332c2d561f4b0bae8e1cc11aa1f35058a832543f6a0a4319194c9ce17a60c431c54859f4135a1e6304ef4e1ce100226291b4487b5474293fb3846a85d725f670a9519ac4dece136617b30635823ac7d6533b384d588ece2f6608eb162e4b6ce11aa16b49ad9c2d2c3e9609b30bd985dac2cd63eb3939287f0a5d6708010b4185c5417861f350efa832843aea174104c04d2ce12a60d3c9259c7a0c5a6627929459c35242cd20ad09059c790c18653f339ea0884c43c91373385ce82c4c2f7a0c430f9a8db942d253d33861c8f2225a670c8d0baf4d4ce7f621eb305d9821cc136617b30639831ac11d61dab17a94e8ce14861e431ce94c8ce10021fc30635826cc3d661dcb1c19c26042e420c0c9819c20742b912033860085e7412921e5b04ad87fac183617eb052387c6c1a821fdd052c8348273a73cd30b494a74e173a1eb51b0a85ad27da7175d062185a4a6da709b30bd985aac2ed6166b17a948b4e14861fc29e69c2e742ed608eb04d985ecc18d609ab13e84834e2eba0c430fe14bd4e3f86375385ce82c4c3c8626cc95a9c5e747ca6171291a9c2d242f8e365311e84d54e18020a1b06ad8792412920bf111e04f94e1a460b230f094d94e1692082705138586c16361f870bad8567411d21e489229c8e4c2fed3853840082e743fca2d930af74fe4e6f7a169297c9c8884107137939a60825224f272a931dc9c22947b261d8504bb48e4e3eaa2d929ec9c2e1411492d938f9282c546d461f350b9987d2c67a22fbc9f49c5c4c3d261ded1bcc49a4e69c22889157a4aa4e114a179d0b8989c4c70260d230591879dc197e16b306368f5043c2637138b0d8209a4e270b49045285e7413ba15dd0f9f829dc2d660c6d1ea08586c14360d5b0f24825245d5a3ec30acd85e6c3fd6091b0fad8211c5b1a0d289209c5da41a513813860085e742b1a287d15f183264131e08b706368e64257c70b49045285c4c58460977065b85adc18ee16770adb85acc76c61dc90528878c42b361d9b0bcd87fac1836091b049d8261c2c4e1f3b0463825ec108e1de51f4187a4c7c713b63860082d24114a26630ef2829ec12f61feb048d85fac3eb6179b0694858c4561a22009331c5c4c48c638030b18878c46c061e511c818294a48c70b490f9285c4c3d2616531d51833a42dd20ab70b18856e42f36091b042385674133a1ead04f685edc176e170d058a89a8c6d471f5511be49a8e15fa25dc9d51c300416921f251806834a43eb608db066d87fac1836161b0acd820ec10f61f070f03858c43c622b0d04c6879441a820b0d0b9282adc176e1fa10630856e4162a22230bdb87d5446fa0afd12ce4888e3d5a1de30f164b08e18020b49045285e746d860a150b0a8237415ba0a9f0b59831b45e822d991ad48586c3bca0d5b0f2487da47d860d29134c8b8327d870b4904d48f6726d870b4904528f50c169e16b306368bd045b3235a90b0d8779414360d5b0f248bab43ed2159b0bcd87fac12361f5b04238f2327a870c0105a48b10c78021627049382c9c3fd6161b058d8566c143616db1521c58c43c622b0d05288c80258870b49045285c4c4d061dc90528878c42b361d9b0bcd87fac1836091b049d8261c2c4e1f3b0463825ec108e1de51f4187a4c4cd93e838b898294c14722c8c9341c3004169208a50b898b9f418da09ad0577822fc193e173f0f478277c161a23fd1c01858c43c62) (ReplayFast.packedGroup 6 0xbc7050d89d043c92347b0ff14f03e18023fc704898931c3c920c2706a085984123609fb05da4dfde1802179d0fff82c342b3e2ef70b9387c9c3fd60c1b0bf587f1c1a82227713bb87f725def0c010bce8a3dc3fba17fd13bb835042fd624c70ff587df415f60bb4947bc300c44ee3db1061385ed4123609fa93bbc2f542ffa0bb5115487bea46ef09491ebbc796c16b6175b0ff58246c16360a4710bbc58ec144e2e778bce88884413609130fec823f43fb922778f518300c1a252c778b898c1dc2b460a530b198d49a60ef0cf91e7c831e27f6f08a50b38825243cb6095b06ad87fac1836161b0bf5824ec2c0e170704c387b6c3e7608c70f3d87e1c3bca080105ce87ffc6e6e0b190b8c8fdb43c1d24b78bce85c4c2e861739049c87b4c76192f379b958208a6e6f0c010b8987ffc166e0aef045f85cfc127e0c9f1fcb8243447ae31171e33831d4169e21571feb821a43d3a3f5704a8878cc163a166306a0830243baa1e2d0ac6826327faf0b490bce85d0c3bda17a91ceb8ec34127123d78f928f75e2b720c2e96ebc208c3aea3a8905354e75e169217a91b904c75e3f2a0d4090ebc7c943ffe2ed78adc8773a6daf1fff0b868d1742cbd2ad786a482c4c62ae1fc30635826cc2de6176b04f5857247c2e16929fabc229416261e7b0fc38fa9c3bca1e9d0b2985f142fda315712abc7f0c77ce258906354c55e74660b1290abc25243cb61feb049d828e24caf160310644e95e2e261f8704938d1443d393c578b898796c2d0e0b870be3825243d3a36970f094fe5e2e261e5b06ad8f8843fd6161b0f198589c5ad93d9785a4879ec2af6161b058d8356c188e379290cbc2d242b521fa919864da5e15a60d4d05f64ea5e3f761724954bc2d247e2e2897069487d6c3fd61e5b0be389c5a512f0b490ad48e59c12913f178452877946eba1e7a938bcdc9c12913b1785a4822943cf61f870ef285ba43d393517845285c4c3cf609271ff64c45e78ce1f0d0baf4f85e3e4a1e251bf34d85e169217c704138289c3fd6161b058d85fac3eb609870fc385d6c12921e490ed48889c61c937e7850e830ca4fcf0ca31c2e4ef9e3f860c331992831aa47cf17eb0fad880b41a5135e7860082d243fe20c09069487d6c19b61feb0b0d8796c14363c5506a04cb9e16921e490f2d87fac3eb616070b83834a4131a091d0b164fd9e123a162d0b2687a724ecf0c6d0f9f4ed9e2d66083e95b3c80b4404d336785a48c89c4e813d6795a9832fa5acf08a50acc85b1411f1396785ad8246c2c7629e490b3c294c2c4e1feb1d2e4d99e3c9234a906824e99e2d8a0a4e9533c586c3cf6092718d44f19e5f4e085e9633c5c4c3d2626e49233c5b142b321f789433c21641a8130678ff888f543d393fa78fcc820e25f4f0c3515d54de9e2c360a1b17564ee9e18020b49053082fc41a521da90ad48fa9c2c360a3b0f238869e44421fd89f53c22942e261e7b0fc38249c3bca22510f4e48a9e2b3625dd0ff58291c444124a78400833843d6a1dc104ec4829e129222270f244bc9e3ffa09129b93c5de43c252727860082d241a521f0905388296c41ba0d409a93c8884122525278fd082fc41a5209a90fe84849e2f3a17eb068d87fac163617c706a38c8ea644f17f112234889e18020b4906048b11a684f1da90ad487a743bca30278f1982c72404f167106944ff1e2eb636c7058d85ff4144e091295e3c2d24114a171304a4879242ae20a71069487da411d21de50f4e8bb1e2ba60bec9b63c5e743cb6175b0ff582c6c148e0a270fee8300c122524c78bce85fac1a361feb058d85f1c1a8e2a55048949d1e1ac609631ac34ad1e151a2f4099a3c22346c5923478413898ec2ffa09129aa3c7c943f8a1eb89ca3c300416921627049382c9c3fd6161b058d8796c143616db04a487924588f0d410ff88911e14e20d289c23c30042f8e0c27051387fac12360b1b0bf58291c2c76175b06a08be4c2c4209489ac3c2e741626175d1c4385aac2fa626ec9f43c7c9413e20825126a49a1e1a921f2504628ce04194609f90412859e410e215c89c43c2e742eba17631cc487aaa7e0f0b490bf58286c3fd6161b0f2d8336c12921e490f388d41e3fe20d289283c20041a921fff069882cc42e621f310b6487a5c2bae0bd7041b878dc1a0208c912ed8235c600e201d10034c01e3f5a0b369003c22946ff62ffb8b5982cda6ff70b9d121d87f0c18d6166b04d985ecc1616088b05c58772c12560cab0b5585dac19e6175d0ade8b6ec7af60c9713758d3ec6af61ed69a7dcddec17f20857059b8778c4c763f7b85468bdee2c363d409bbdc7c942f3a0885059b8215c3bc638ba9ebdc2a344af52d7b964887f626af709d50ae6495ee166e2e351f3d8573448f61ed69f3dc5d5413aa1ed706008ddd479ea15b50f24825243c42347b86048350248f70b371bba8f3d46f761e4904168beee3c060bb49bddc2d244c763cf50b0d8252448a21da91ce84b6ee173a0b130fff8598c10fa0c7d125d82a344a76333b0b49858742ca6160d05a8858c46b523ec31c68492ee4dd62c3a9c5dc780c122617c7061387fac12360a470b1d87f743f322f92999dc2734166e17ed131d8b1442b39253b8b8982f4c166e263b0b0d8249c48a226a91ce8498ee2f3a1e4704138c8ee3fba09130b9e8784a58770c3916354d0ee3fd60a46921dc8f6c10462fdb05ce8f6d467660b1297edc2e741486175d0b55826cc145638da91edc2e7418d62ddb84d985aac7b6925db845282e74166e16b316ad85d742d5609ab04d985ecc14560c6b04758208c3f860b130f218cd6a71b7235b05894a36e3c863daa986dc5e7414761e4704138826c44421fdd0af18244a66b7169311adc2d4c3ca61f8c96adc22942b7a0b85130d8208c18d6166b04d985ecc3ae60b0b04458332c3b96092b067987d2c1486369b06368d46c4735305b8bd1875c43c260949051382c6c2eb53b9b8f2485c1c67371feb0f2d48e6e15ae08d51acd4b66e16c615cc9acdc32345bd63f331ad485fb47d862b891e988bab26d37)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7d04965c0862f3a1fdd0b2a880ca80430a43046a85832bf8308230fe187a0c62ad77c19de083002af8315b9066759f062b721f4ea3e0d19043bc97bc18ef296f062d8a084eb5e0c7d543e694bc186468e7447e6635a91e988de9afb8349c10ff58796c12921e490ff8830241a520cdb0b0d8286c430149c185a487d6c2bb60d29060085e743fe2091d0f248cb9c3cb61feb0fbd8581c2e0e1dc704c6828b43efa7cc1063087f52f98308a50f7488f84f4814cc18adc85e5ae9830a8d1ce88586c1436165b06ad85dec19f61efb04a48792496820c0105a4855c46aa60d410694859843eb615b50ff58253454b94b41860082d24ea82594106a082fc41a522e310ebc8abb2ea835941060085e741a8216611cef56506180215810f108e6342b6a08350ff882824444e311d16865390647ce0b48bb20c5a1c170e5a40b320c7a0c11a54641981385c4af48309250bf1569063d3a6a41976385c4a948326ed0ee55c90662ae1fc2a920c2c4c2d26176b1fd58f34ab883264f0fee5b10616921f250ee48eefc14ca36ff280092404166e0aef045f85cfc3d1e1f17064f9060410be4b8106ad8586c3cf60a8d04528865c7f2e1de4a5c0c30041692179d04a48792414e21da90f3882a34606a245106a08586c2cc21efb0f2388f7c176a15b50bca8832283030c35139582294457e37cf1af78e17c2b1a75010ef2859c412921e5b04ad8356c16b61feb060d8586c123617eb065d87b6c13760b7b05838571c3e4e0b9b0b1d85e74b6025f010b9e8fe9abe030c010bce8298c3fba2c9f13278350412fa356ead80c3004114a1713067c85be418f217990402834941a82356f05295d406169215a90fd482ea4cc0179018bce82cf4157a0838a480df0049c0171018506830343eaa161ca080c2e74148608c33700cff842eb94e018b388d63c12915601986682602cc03094904ad8356c1836161b0f6d87e1c4ada0868b100c20743eaa1ff4be00c2d24114a171305238591c6f9e1feb060d8796c14f60b870ac38d09c129150018fff824fc114a16710f62825243cb6095b06ad85d6c3fd60c1b0b0d82c6c19760a470b13826ec3cf60a27163b877926dff1fff048689efc127e317f167f8567a79ff15a305294b3fe46ee0c0105a48229414e21da90ad4826a4609e1de519478291c1a8e1feb058d8796c15f60d1b0f24835042cc22fba98bfc2d24114a1fff0b868d6fc2cbe159b05cd85e6c2ca21feb0b0d8246c148e0d5b04bd8252414e21da90ad48ca3c3bc927bf90cb880fa777f08a50f628dafa677f1fff052748efe111a1e309edfc5cac6da61f2a9adfc24346dad25bf8b5e87cf41a2529bf8600832343fa209550ac087b426d7f26cf16c78ed7c46de2cbf115fc277c165a085e965fc2d24114a2f3f0ed4825241ab6161b0f3d8af7a5e7f0b49045285e742e261743141f87c3467be1de5053d859ec3cf6157b0ff58306c2c360b1b049d8261c3e7608c706ad8311c12921e9d04d482c743d2621de941fc22947b2e2bde901fc2294121a3d970ef28fe5c7d86094895efc779467bf2edf1b3648f7e2f3a24510b0d85dec3df639df85da856d43e7a0b5490efc28e46e1a0b4e976fc2d243cb6095b06ad8fe5c3fd60c1b0b0d87c34127609870f9d8231c3f0e2c671f5385ea4147224b705a74ed7e114a1fff1be78d7bc693e0c091c2f87794127e225f05388252412b60c1b0f6d85c4c573e2c9f192fc58cc14a5225f8b89896bc6dde0a530ef6887ba70bf1e7b14d78586c14e20d5b04a44be7e15b21fd89bcfc2c4c2d262c891b764ae7e433e25af0538825243cb60d5b0ff58586c2d360b9b16f74867e2e261fff05298dbbc14e2094904ad8306c3db6093f164fc77b455c9349f845285c4c3c921e5b04ad8356c3fd60c1b0b0d8581c2e0e1edb0f3d87e1c3bca17c511b78fe5c121a3c1f1b0f8294c6dde1ded1ff74d87e2e261e930f198fa9c2c5a1eed04c64f07e2e2616630b198294c2ca61ded0f4e85fb45fdd3fef85388ab925fdf0aef0b9f822fc3e4a0c2f0adc8350c7bdf255705894b7be3f223ace9af7c589c728e1feb06048c7be3cb61e4890f7c300418121fcd1e674dbbe180217131897879243cb6095b06ad87fac1836161b0bf58589c3db609bb05bd82c1c3e4e0b9b06a08294c7ade236f8fff824fa7adf3f9705468d5be18021ded1737821a43ce2242f063087f425cdf0b490bce826a448de242f0bea87f7410c61dd3055e85be248df3faf063187d343ba60cf504aa4febe7b621fa30fa64debe10020b9d058987f94102a16af0b0f82c7c58ba1ff492d7c5c4c2c663eae94d7c300414f624c10f3d4fabe180208a50b898c4bc3c921e5b06ad87fac2c3617eb0b0385c1c17361e7b050387e1c1a821de50f19858b4125a098d0630877546a5e1eed0f4e4d4be2e861fd10b18859442d19312f8600830241a8217eb0ff58796c6cd93a2f860085f1c144e1feb058d85fac2eb620c09217c30042fd616070b8383504131a0c090f164df3e148e1e4706a387fac2c360b1b0f2d8336c1a3620a692e7c8cd4173939cf863985a0c512931cf860083504708e278e9767c2cb410dd36cf85968337a4d9f2d8f1fdb4eb3e3da21fd09567c7a8c65c21dd29167c7fb477cd3ccf86a087a745bc217ea9267c5fac1a361feb058d820ec2f8e3d8e97a7c294c2b460cf893a7c20046d46318f1d0a4cd3e18020d41188487c225a9f0d490f9282c4c2de6176b04f5857242d260825060e882ca4c9f0c010f0d858ec1a820cd90fec4f13e12921da90f4e4d13e2c36244f851d8791c7d1d284f8ef28c13e14f61e7b0ff58586c148e218e93c7c5fac1a361feb058d820ec7b1f0d47173b4b63e2ce223769ac7c2d6c2eb6091b058d885da631f2e8f05894863e14763e8f84138b9da5d1f0bb311d98b42a4d1f091b0b1d87f62551f1fa10fe84ca3e3ffe090d1bfb8923c161a159e9247c5e742e263b0f0bfe8f03c2c661f7d05298dd9417693b0f860085e742e261fdd06018f03c2c660a530b138789c124e1feb060d8586c3cb6) (ReplayFast.packedGroup 6 0x304f12678913c12ca161b069d822ec124e7af105298ab5c2cc64ef10f098334c109e0a511b9053bc62f8e0c270ff58246c148e7970bd78c7c94b5e315b90b675abc61a921eab04d5876cc2f660c8b04f985c2c2b924cf1861c833442d7154f1b7588586c104e73712c78c30042f3a0a150b0a8ab6413dd60f186a485bcc3fe615c9047882da29ee308a50b898c13c3bca0bc505298589cbba20926a5b8c5dc485c17371845285c4c76ba0a530ef682f143b3a1787060d87c9c559e3564a2b8c578c1a0979718b1d88884cb622f9338b8dca843fb1517185ce831ac14d609b30ed98772c2d5609cb0606823548ce3175d0b418ff82b4e315b90b335a9c615fa09130ef1956c42c361d87058e9ad42b8e30a510b9c5b1c63e4a0c651a388eb943f8564719d8a8260288e31dab194a831ccd0e308731fd8521c6186660711104827aac0e3080106a4830cc2bd61deb05f5876cc2f660c730ad987bcc3d161f8b06058572411e20b690bfc85624f6a216a1043c876c4130155b1851d9b342cb6308a50b8985f1c3fd61fbb0b138294c178a7910b0d8c2134836308491676858aabd631f2306895bac67ada1712a758c7c942b721776ab58c2a8c1a7966b185a482294efa2166313a38c16c8e621dc90f62859c46c2e09490f098244c3cb6095b06ad87c8c3c061feb060d8586c173e3d41065d826ec112a0c8d063c8257c3ef216830b4c834f28e6335e719735ecc62f8e0a270ff582c6c2fd61f5b0bad8829a86632f93111097282ba6335ef1e005b4c61a3629a90fee5d4c62f3a0a3b0f238ee742bb17931b620900c2b26322a7042887f42926315a306895c4c61236163aa898c2d04130161318fff8773a826322a70fe85f8c62e261fff046f8df3c6bde3d7711108294c3c920c0929188e11c3d460d12a918c5e746f9e6bd104f187f72b8630b9d2a1885d7412b24430aa18c2e743f3a4cd0a218c20042ff2167d0ad0857c2906316f32fa8826cc2d06276ca018c8fc49da274a0afe8c790c459d6fd1845282ee4169d77d19f0b8200410f27b510efc826842be16bd19be78302444423847048958f462c366b50a1e8c7d6c19b65dd18ff58586cf9a14dd1840083524173a1fe5040a8355c3c861fc30635826cc2de61dcb0ae4828743fe95ed18400913441a914ed19e008589c124e0b270ff58586c16361e5b050d85b6ca5a364d104a458b461ac609dea168c21e4f6a17cd1841d85f1cd9a31e47173b533463e4a349d0fa29be82c9a32b6705a4513461922169138688579ad1a32fc114448a172e1a31e430ff692904141940d19ebb9b5443c915f5185ce85bcc13e609b30bd9831ac135620d2bda8c7c94184a0bf8b5a8c2d242e260cdb0fc38249c1a5226a90f4e575463fd617c6b6a8c2d242fe22931186d555463e4a4cc122a8c22942f3a4a5135289694413ca3c0112838589c124e083d0ff58586c10761e470fee886c42b321d96ad28d064498a16a51b17087c9294a308a517fd90644166e49913a28936444e4a4c51bd488941ae8a30b1505a487c94173a7a9112839b1047aee17331392879242ed61f6b0475826cc3b6617b30515822ac1a5609ab17b585d743e4608d51190834a42fe21ff1042b8b66c3dad4d9185ce85dac11d609b30bd982d2c13563fb30f9a52646114a08d70f0196044b521419185ce87e74107a16d9247097044ec225911264898842f5235811045256a46d8823d770f24830049c823c550ff58c73c10760a610fec53246114a0c8d0fdc82b5c2d063cd30b8a8208c14d6166b0ed985ecc2c561f4b0f9a87d543dae0b371a27822942e260c7b0f3d87e1c124e178d042682db43ada1f23121087a7442220bd3048e8294c138a79118b9287792b223096125b0859ac2f660cf30fa590b84192e1711046b822543d6976118f92821944e4a49610bb58222413661e7305a590844c4230a8d046b50846112a0ae10f5a57046cbc248110b0d828ec3c8e082704529a044b0230bb90ecb5a0465cee0b36a408c336c3f0e09271228856743ada4761056b85a0c2d2a178d05158ed942c557be1860085e7414360a3b0f7d8791c3fba398d040182ed417aa0cfd06a0824842fb165e1860082584c3c208d70f0885f841a822e35059b58786d5c228ed050d8ae242c360cdb0493891448ec20895056b911847d116ae18f928325c85c26ce13170c219492c142e18f92876243f4a1788b670c7dcc19e60af304d985ecc3f6616ab0b358232c5e6d48e184869038416220b0d046b50386161a08d72bb08586c3df66661059b55d86114a1fb915a351d86169274610b8956d863f726c4125e052d863f860823181085a0c15ae1f0d046b892ac3c862420bab0c34a417e20d40b2b0c2f541a8145618aea877543fba0c5506a0525863e4a1665139285dac4412215cbf30d398418015e618ace857b47e914e6185f0858441a8156618b0d999863c8e08273ed05e9863fba5a6185a485c4c148e1e470ff58586c170e0cdb0493891442b3a74618af6827b468a20d28a230c22944e4a0b370bb585e1413660a2b0bc6821343ada1f231ca85be8615461e78a7d0c2c4c15260c170feb894a475ca3470add0c30045c6a4ba18af0830441a8153a184d987dcc87432071174a5f6862f3a79a111a38344c176a17b50fbe85af43fb979a1952a85e72b343080106b087d84130171a18400876ac66aa0c7306b087d846ea96ea18bce85c4c2bc61ee33350c7f743d460a52bd50c35243b5e08d7057385722e5430c010bce823643eb228670fee572862f3a17990fcc97102e94374c123908243473a2161b050d8356c12921e49279082d24114a273d0ef28d5346fd94f2185a487da41a52247d0fad51c8618020b49059b82bbc117e1e8f064f9f484d2427dc0be90c7c94457e6d219eeb8f19a9a430d490635829ac13661db30b7985fcc5fd16921860082d242e2637cf1af78fc1cef821e5b06ad87fac2c361f5b0aed85c1c194e1f871ce8834a43fe2091d1de687a743dd216ed05299e0842da215d106a0855c4e04178218bce82f8c1266)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ed92c1cd9164176d6839a3ac826cc18d650399cf287f0ac0736ed9177a91362ffb308a53bec9bf66176e1d85322c5df661a920b9d058997b648eb209b30fb98292c18d608230fe18290c3c86175d04d5876ac2f660c7304f9823ac10e634710b498fec410921f890ba98ec742b6215c8af6cddb64ddb3318f05418d32aedb33fb1226c55b663e4a66d98adc87b3a8db31f7305a587e242d6a39150bb889b542eaa0c5f1111834bab9b315b30439876cc18e60bcb0ed59ad6289b308010f5a8becc2d6968d9860082d2496b24a590498822c419624359054b824441492173733acc31b47aed475985ce8772c2d566b59a16485d7296b308a531ac82e14166d63599dc990d663e4a7999063285e94c2314d5985ce87acc2b66087304d9876cc18e61ecb05e5876aca8b15159840082e743d6a16b50b8a87c5491314e599a6587a0c16260bb312e78b42c2f660c4316d552966ad320b9d2fe0831ac14d609b30ed98772c2d5609cb2a2cd0b248ce16459860082d24122222ab06369962487a2304f1ebb8933cd8821e490b0d834a43d0e1f8705f8971a28f3317ad11109f622b7330b9d058982d2c3e9635b304d985ecc2d56176b0b358208c2d061e831f695966610023fb12b005e666173a5fc1350c831ac2cd609b30bd98772c2d561f4b216487ad42e2a175cab4cc7c942b720c650bd29cc64e5320b37308c5ca66166e42990488825da85335099224c82d2c13661dcb38b490b243d064c68a24cd6264fe320ab6ac4cdc264d8820976a44cc33548bd17099a39082adaa1330977278c9e4c4fe3309ad04ef9bc66162a6bc0a78cc35241696174b04d9876cc2de609cb0ae482c54f4d1731985a485e5cf3d26119055b831b4cb126c4121e88c13c7aee161b0694879243d0e1f8705f88af1c639d6119b50c9f7a4d0320b4b0fa5826cc2f6671690b3587a0c98d20a430ae15a866173a3fb10f59856cc10e609b30ed9831cc16960bcb0ed5995a42e2a16350bae8290c18196819840083524fbd20b4b0ba58232c13661db30fd987acc2de61dcb04e582bcc2b9208490f58822a413020b75066a8330c18197de9840082e743d6a16b50b8a87c547c1245e9846a88702f3d30b9d04b08b07410220bd10ee885fac14360d1b055f85afc3fd6161b058d85efc3af60d3b05fd8351c3f7e0a39043a8888410fe15bf05df831fc2ffe0a7f05ff859fc3bfe15ff0f7f82bfc11fe177f25b4825fc3cfe1ebf061c82c2c2e1609b30bd982d2c13561eb50b5a85c547f654b698abf875fc16fe1f7f067f85bfc13fe1dbf0bd687954162a09beb2b4c7ad4b2d25a691fd8565a63d6a1f35046a9c9a2e2d30b130ee585dac2d260a1d0f2182832dcd30c01050d828ec3c8e0d410ecc8be4af4d3176d0aba569a66c821eb2b534db1046a0e1e48b934c2e747f62163504398e73c3ae95c6995e383502d8d33a570694531a6173a0b4b0ba5826cc3b6616ab04e59b802d0d3080106a487c943ffe1f010440832043e220891064885a4413921ea70bd38559c3ece0be70ff38285c1a2e0cc92d38976a2fb53222131c4576a63e4a08a505ce94b24bc525ca9069982ccc4e4a1f170bb587dac11d60b8504d9876cc2f661ecb05e582aac13561fb9395483234c5921ee72a1485d72e5531fff2d2482b9ce20241013794572a6ce5257290696912a415ce1fad0f8b512a6403a08a53a948be9c3d5a15e70faa8b64c3dce0c8d3b948319ade530c670f739dca6454e362cab94c8074da516729845282ee418cd7b29926790f447aee52d0a594c2e2c2f1609b30ed9831ac3d561f6b17a95b4a6114a55293a94c5acc3e2d55298f8b822943f72244f0b0d8bd04e29248c93664544a62f3a7be10b01826f42f695e2984b09f724c8522c1d050d8586c124e3c010f8b82294170a2c1d068d82c6c1a8e222116ea83234e2921ee72a14c5a0cd9916429845282e741a6627250f8b85dac3ed608eb05c2826cc3b6617b30f6582f2c13562c1d05888346c15ce0b1b06a3888845baa0c8d3164919c43dcd7dc98696987244e4a1f170bb5823ac3f5a1ead04d985ecc15ce15e705a5826ac542961c9ad6487c5c16261fad0f5682b9c112a3689125582a0cbda21692ad64c7c5c173a1fad0f569ad22a5930919045258b26531242c985218235418195cc98eb6855d2d9930c8d14c487b9c7fc217150f658b75cb19309b30bb589c9291931683063389bd43dce0c8d0f28878c42b36179b0ff58246c2c4e08471e008f0a43b396b4985738579c9a921fc3052185d742d5609b305a589ac29a930b9d0635859ac136617b30b5587d2c2eba0ad50b5a5c526173a0c8d14c487b9cac921e830411831ac5bb65170ab24cc55ca2e27240a324c586c14366248ad24c7eb4d4935ba11bba959847a815249a3b085672c4930c010f7087f841a815c498ad082602d8930d490f9282e741626175d062187ef43db2090b0685826cc2f66176b0f2585a4c108a0c450f3253e26100216ab0ed5826cc18e6090b05a5821cc3db216b512538b552c713091321c4db6241a257d8984899e6241a256d898bce85c4c2dc609e3335059626143628ed12275e6262f3a17130ed18268c3fba0ae30529586262b8a2798a0c4cf70410017e8996ea97a26583a4108b744c35243e4a16ab04d5826cc2f660a4b04f98d1c450914a898f9285c4ca4121e933f04876bc3b3e1df7046b82b9c3dde179f2d78822948212090d20448a13c114a15c504275022618020b49045285c4c2f8a09650b1985b3c1a865909057e8244c2f8e0827061387fac2c36091b0b4d82e6c7d4e163b0bd487f443da208610fec564261a9221e10fe18572418d60cd11ea850426689e2f40bf04c2a34169208a51bba999842c361e7b0ec387e1c48a2159d0fd4878748f815209aa7882434f811420984938f3faf81329890546832343b5e1d9f0efb8235c2d3e1eef0bcf9efc415fa4f7118278933c489e4ef10b0d8244c18f61d8735a882c743bc61724bdf8c5c4c489e161b04938294c2ca643f0b1f8c2a3413dd43f1845285c4c9ee2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f1585ce87cd411aa175d0b4182f0c3bea4b78ad8ac208c3f86168317d087d3aa62b2d651e0058c56cf821f24a18ac2004173a1fff28ac82d2c119609b30fd987acc3b960cab0b5582bcc1302175d0fc485bc41542161d20105b856c9f22c1ca70ac20041a921f2504529f79412620d31059887cc4134e1e970b2b82d5c2bae08370f1b828041a027be504449a94412321fb926609ab84b7320961128385c543e6a0b37045285acc170a5a510f5687d543dad7be584528325c3c321d85045287ee4122259c5059b5f796114a638504b0939143f720c0105a487c94114a09193972822c419620ab137728fec49cb20a6529b25bb96114a0a970ec28292412b60c1b04dd96b96172e6ae592338229295cb45a504525cb963e4a5b65053289c949cb2176b0fb5823ac7f6209b30ed985ecc16961ecb063582f2c1356080105ce8bacc2eba08d5052187cd417861f15053a99e142e4242c8adb2c2294130a158d36325cd962f5a4108a9b2c7c94173a0b131fd882d8411c21eb30ad982ecc10e64e5904d9876cc2f660c730adc825cc16961ecb063582dcc179608eb0ed59c5142e2a16350bae8290c2b861e830f3a829d42d264d590ffa8287415a16c6584009cb14111269a5058a8f9e4b7321f35065099e143e82174105ce82c4cbf821f55046a831ac14d63cd304d9876cc16161fcb0b558272c2c560c390f4685d74109a16831ff08228c17ea1693346882b3a8b4b16c517765e696a84a1f24acd2c56e42b9d69a5840082294173a5ec52a528263c53ca16b3063682c542c76091b061393ac4b7325fc10f9a831ac194208d504d999e142d561741046085d742d066424aa52c20041a921f25045282c4c9f8a5dc50f9f85acc18da0b153b1287cd419421f55331299e1415be16ab0f55826ac2b560b410fa0826cc3b6617b30fd98e8bc14560c6b0af5827cc11d60c2b2fe087a342d4a084d0bc687c8c12a6176d0f0985a4c2b921663267c5d8963e4a54252dcc5989610021f2505ce832843eaa08d533c282b7c2eba0b410ba0823042d063a2f3212950962b7217ceb212c2c4cbf820a6b0ed98272c17561775069e8254c2eda1f23156b8598c3c254fc5845285c4c2f260cbf0b59831b456a617c7051387fac163617eb0fad85d6ca5a15dc5845296714107e79c5047293b44193a2be2bce2db4843e4959c5845285acc18da6589182790f44499e5d053dbc57b1618020b490452829043d2209910f0b85c5c112e16b3063694fe2e58b7d45058a87c94d98a1f35226296e62d98b0801065099e143e8217413c62513162b720ab6bc62c7c94173a0ab70adc8a33411aa5fc10635829ac13661db3058587f2c2d5609cb0b15830e43d1a175d042685a0c7fc208a305fa8a172fa8b3fb1047087acc10e609b30639825cc16961ecb0635876ac162a71458f9a82e7411aa175d0b4192de43bea15c2a722c2d24114a17130f228251416ce09570f7b856bc16de0cef048c87ee42dde16b305c28779414f61e7b04bd87fac2c36091b0523828ec86617045ae508be4aa08b097d0f02581162f3a17430acc834e417066b85045e95fe418756785840082b84706a0980adc2c56e4119d6b858ba19e404170573858ecc82144127163858f9282294aef209b90adc831942f4a52c9244285b94116616b3055985bbc9e0a0c0105a485c4c950a08b10658828a4146e0d37054b8294c1222162719cd82922950b09770488820fc3e7e0897065f89e4c193a171305298589c3fd6083b14f282a7c9da168859aa48566a910b08a504c29a412a10b17c7041387fac2c3617eb160e8f5029e0b0b150f5a82d2c119609b30fd987acc2de60af3277c5cc16169208a50b8987914128a1de4ae82c2d242e261e6d04b685f9c2c1e081f05ef87f7c8409690585a485c4ca2b20b4b0465826cc3f661eb30b7982bccf00a1e6d04b685f9c3bae160f040f82f7c3fbe083f3202908163d3a0b870fc387fac2c3617eb160e8913ac80b0c6d277c87edaf00b48050be792fe2d00b161b045d520162f3a1713069182c8c2e460cbf06a796fe43c261fc72bfcc306c13762d66a3fcc7e24dbf20848adfcc31b49df21e76a5fcc233c3cce43f8a9fcc7f444aa2244ea1fcd97e4185d7df984bb82444f2616df984008352413621db112f8597e69d621f9734fc5e7e612223d770b245a7e69df26ef9056782adc122241f9b2c48933c87a24778b77cc31b4156d4ef9b87c87e22edf30d4905a482c4c2e260a2d0f16824743c3a166306948294c165216530ae485a4c99f31e431bf35d3e62dc61e1d0616593e614362d6522bc5e3e610020d490b788f5c291f3357104c05c3e610020d490424856c4762a25f0afbcc7c542eba1ed504c05dde614362c1cabbccc52ca2b16779858a87ad28ef3304f3dbcc586c3d0e1f873ebc52de61a92168316608ff8415521790bebcc3004169228ed33ac9b1043c922bc73ab0515e62fd60d1b0ff582c6c2f8e0d4723cc545e62f8e0d473ed4505e6ddb244b8bf3cc7c94114a0b9d064696ee410ca0a65139285dac3ed608eb04d9876cc2f660b4b0f65831ac17960bb304d590b242eba48792f6c913645d6616d737ec521e610020d490452824c41a620b310f98828041a021f49056b92584166e1785335c56ee6f872080106a49aae412620d31059887cc414020d010fa482b5cad7209b323ac85c54a372174b0ed9855cc2f2151b98f5a87cd412c21f550f6b88074aaa21ead059b55ae612e61790b35cc2444aaa209ad378c87b5ad57378b923ac826cc16960c6b225c9b2e4adb25038b65cc2004a2b2174104c083354623544b9ae6c82e72f173080106a482c4cdc7241390b4185c54da720b4b0ba587d2c13661db30bd985dac2ae609cb05d5859ac12ea15c305548790c2f2216930b608d2cada73080106a4945643e6a1741066a826043d6609b304b987b2c2f220aa904ba504e62dae56d918a59ff62dc7308010f9285c142f4a314b376c97b6489b2174104c0833543e6a17150b6b960e2f87368d9056b85b5cadb2314b3fec85c14d072) (ReplayFast.packedGroup 6 0x96d054e5bcb61802179d0bda915841769672d8bb48d5e28e5b165106288c802b65b1e0317bd8300414360a3b0f7d87f64176a17b50f308c75a9a5b1631063083502aa5b0b49045285c4c9c5a1e6d04b6904b4db9a169d0b729e0b2825b08a50af282b94f05a0a9ca716c22948c5a0ae525e689c828c5b08a50bce94f34905a16e504018580cf4c1622d8452878643b0a1e48ae16c796c16b61feb048d85fac148e09fb3a265e0b6a66a1f86ac16c249cd799682db69883502905b6b4d39268f0042c4e09270ff58586c15f61e4722265df362b6a0afb0f7d87fac2c36162735e6cf0048f194bcd8fad9833419b553cdb9269bb32c79b17130f7b8583c2d1e2166b6e6c2d242e261e6d04b68583c17be1fdf052f87a743e1a0b870fc387fac2c3617eb052399b32dd9b46cd23c6969842c3666cd8f7d9d1328d9b68cd04525eb366ea62d0aad66c586c3df64acd8f01826d2e59b1d9d0af688d4ac59b1fff0f078307c10ee341505368567ae99b0bb9052755336114a0bb906275133612ee086d042f5633617721d76b466c2794780216270493983363fd6161b057d934d2be9b179d0b898768c134634e4aba6c2d2419b61f872f3087672b69b1efb33305ad363e1a5a6123c69c9342c361efb22265f5362e260d1304898268c7fd1754d85a485c4c3c3a091d0529834a41346225ca4a6c5fac14360d1b109387fac2c360b1b0be38249c1a8e4388ab26c22942e260cb30f998294ab49b08ad0b9687a7a949b404d3926c286c5712161b066d8249c8ec22450b626c22942b0a52d0ba26c5e74809a26572226c30042f3a17b505da85e543f2a504db2b087f72c09b5b0d0af750136b26a0c00bfc6c3524155217290bc653e3616920cdb363455e362bc62254b3c6c278c44a9478d866d87e1c124e5249122852e36cb1a09612ac68d1c42de609b305a582c443dde08ad045a55636122209b6b2c6c2294e11a0afd0fdc87c948e1a34710ef485bcc3de615f30ef9826cc3b661fb30639825cc3d960b73064582f2c3e160aeb061c85e443aea15750f4187d0c3ada37af060685fb451661e9d1e4487e1c2cb22d7ab846c7c94f61a470d1a38877a42de61df304d9831cc18d60aeb389a51c36f21a09b6bd86ced5411495b0dae8693432d61b0b130f658272c13661db30bb5829ac5fc15d0d845282ee42f1d4d0db106826dc1222790d06368327af21b0c0105a48327ccb126759182790f442c361e4904a482e6c3d0e1f8715e38949c639d460d85898772c179609b30ed9831ac3ed65534b106dacd43dde47f5139285dac3ed60aeb04d9876cc18e60b4b0f6582f2c3be608ad06a487cd415861ec30eba825d4155215c90ffa855a4181947f586a482c4c115a0c9f38fa82584116a0b4b0ba5826cc3b6616f30ee585dac1396162b229a901d42d2615c9050e8debae3eb65b528fad07d4fcea0beea0fac7ab4489e304f21e88933c2c360c7b0fc383524162663750b4982f4c3c8660f504d985bcc3b9637af060685fb4143a0b510f4e85724a7f21d6d203a876443c5632a90aba583d61692097305a587b2c14561f35203a906243ada178f0f4e8d074123a1725069493bc4d4e163758bb587dac13661db304b982d2c3d960a2b05e587cd480ea41890eb687a742fda1ff5040687d0ca1697e7586a482c4c5b265db504d987b2c14560c6b2fda87d0c80ea44750b4987fb46f5e0bcb0be5876cc2f661ef305958572419e209cca23ac35243ed60aeb0ed9831cc17961df331008572280eb15b10bb685e32bf6b0d490589825d42f86176d0f2185a4c3ed60aeb0ed9831cc1a561df331dac572419e2081d04e6576d616261dcb0bb585a4c3fda37aeb2dac35243e4a0b130f419d2d43d5a0bef229a82db43d9609cb0ae5826cc3b6617b30b79824ac2c96174b0f15822d4171a178d06a982624151215b10f32827343ad215c8ba5adf4d42f860c6b0535826cc3b661dcb04e583034a16b1d7505a887644a7f17f358b8987e1c124e3ecca79ac30343fea0b510bf6904c43d3a1d912e645acd6151a5a49064f5ccd65e8253358b0d98cd63df64d34a19ad2e8418017d3586a18333aba6b084918bc87e229a6b512915765d4d615c61fdcaa9ac7f0c51b60822a29ac7a0c16da0974ac9ac5f843c220d40a49ac26cc3f55713585898208c9ba23daaa09adbac473a17e35acd087b64d86a09d8a71ac32fc56a63f7b0413598d6114a15b7053b879dc12ee08b7054b82464151a5a48a11ac5ddc185e5c3585469a922d86b08010fc482124134209c104c0510d610021f2505ce99f542fca1fe50b5787ad4169609b30bb589c94af820b132b6a898a2cfab66d5067b9e752f7ab0c010bce8286c14761e4717c9888843bb21f59046c835043fba17c10fe082e8c772145d59d9887dcaf3ab51d5139285dac13660b4b33bc5475616260b150f5a82d2c1366176b1a768da24adab28db1ad959b563e4a1fff3aaa82f5c2cde4cd50b8a87ad4169609b30bb589c945dae6a54a66ade3543e4a0b330b99829948ea978d58f9287ffca2b22ed72dcc5c35614362c1d373458356171a2b310ba55fd562fea1df53f3c5bd5616da08a304695dd56173a08d5146e97f028eab080105ce82c4c2d264e590bb5823ac136617b305a5826ac3d6a5f790b5a5d5561a920b130b6c938543f0a0c450b228759c14ae1e570b7b87abc2ade1f6f056487c4c114a09190fdc98c54c32a4a5505775a9562e2a3e88a52ac7c94114a0b9d05c299e54122216b7058a87ad416961f4b04d985ecc2d56166b302a821943f863e891eda581563e4a0b9d3c4a85d7414861fc30b328ec54862967958f9293a54a2b20b4b0fa5826cc2f6616ab0b3596c5410ca16650fa782004169608cb04d987ecc3d66088b057987e2449926470a8caca0341375619584528258415de0b853b4a93a56b38a16b6bb4acfec416c208e10f59856cc10e609b30ed9831cc12e60b4b0f65831ac16e60c8b0ed59a254162a1f351a049e2562d0625e505e15a256173a0ad1378a85c542eba0a43225c829d41785))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd41160e831442c6220cd0acd8766c173609ed0af687fac1836161b1c018291c100e08c7051d8eac45f2562838bf587fac2b360a310f288213a990716cf06a18770c19065c7d05a485e742e262c1d04e8820442fd6081b050d8346c3fd60c1b0b0d82c6c10761d7b0ffd85f1c3d3617db05fd8249c1a8e1ed1043a8888415d20ce90f7a8cb341aaa09bd0b5e8294c3eba1dd90b0987b8c15b1610385a096374ebfa1e9f0b4f99074c7fa53fcab01c77ec17f61feb0b0d8566c14362c1d0b185c80e114a1fb905c29fa2444421e4706a38586c16362f41068d8b07288071665139285dac11d609b30bd987dcc12160bb33f1a5fff6114a09e51e009a214146177fd852387f72affb17130fc982c449c697bfdbf5e82292b7fb16f306798342c68e27e34a9fec3434bf8163fd8635859ac136617b30b79833cce95975fd85a4822942e260c752c5e85acc85fa1e6d04b685f9c3bae160f040f82f7c3fbe099f04ce87eb4170e1f870ff58586c2fd60a470f7d90cd4f342444ca17ec3004169208a52dbe829042c821e9104c8858a43c2e17170b73943f43f720a30a87ec22942b360b9b0bcd87fac2c36091b05238589c104e084705c28f952b6fb08a5223e82ebc173e1f9f05fb8335c13de23f105c2971f4583a17eb050d87fac2c36159b0b9d82e1c19b60d3b353e9b9f413397e7d86aa832f413e96e7d85a4822941472084f0f28828c415d2618906945a9f6169208a504f6857b41a525bc11a8b5f1f611fa1612ae3eddca4109d6c7dac169c9342c362c1d05c28913a88fb08a50bce85c4c3f5a42bd3bde8577418a60a370fdc8229416220b852d965def618020b490452996f43c820c29069b87ee416220b850f018913c6eea17b50b0d82e6c48a208f511df596f6169208a50b8997af43c8a09450f7b833bc47e26aad3f5ec2e14509d5ebd845299af416223d930fdc938d2cd7b724d2d309aaf4a5795abd8fb4834a2d57b08a5255682e147d6952bda19a9e684905942bd860085e74142a16150fab856bc1a3e089f2d66960b2f17b165118a8562f6112e0a9f04529e4f413ca08b30559820fc18020b490b898217c3e7e16ef0b9b8263c197e0a530b138249c164e1feb0b0d82c6c2b360a1b0b6d83504866a23bf372e858c2f27b083f0f9f85bbc2e6e0cbf11f8830041a920b490f92822941626171304c782ec4c83a085f06179f774162209ed0af6938b42e3a0b4f19a38566c3fd617eb0fad8576c2c4e0d4106948294c18d216d105e982c943dd217710b0490b84155e1f73067987f14136617b30b7985dac3c9634710ae485a4c198a1e64beeec3004114a555d0b5682c4413be0b4f1ae88cd1c2b361d9b05cd87fac1836161b0bf5877ec100e0d41256e85e243de20aaf0f4287d644bba08033a9852b7619e617b30b358350c10ea1dc30641827d2d9bb175d266ec5aac135609b30bd987dcc13e63f08ac6ec20043e4a4f5d0b3289c942ed609b30fb982d2c78e20848a7aedd97468e216f304f9877cc136617b30639831ac13560aeb2eae58d76170a5d04a1aed698444427e88aeaec2c346ea66c70a6aec7ebceabb170d221a55576e49a2c1d22aec2d243b3a2f0905c38211c3fd6091b0fad85e6cfcbb16310f189b9762da23a70a72ec2e14d639765d840082c34d9c2314b1b0e87ad2b4bb161b3bbc5a976185e38cd2e2e90974d0ba4b9ca12ec7c942bd232d8ae2ec2334583a17eb392687fac190e166ca22ed3274b53a5b9d342ec56c410020d4905869b38462961f890b5a94c7411aa3d6104c08d6ac3cd21df520bc56e7610920b0d367052e76100208490fb9823cc19e60af304d9876cc2f661fb30f5987f2c2d56162b0435859ac119609810f469ba745f421dc31c6d8260add3b0801044a82ad4c3621ea10ed08228c59395a9d8f92857a43bd234711eb085bcc13660b4b298e572763dbe1ead15a9532763e4a5f1d0ef48d1c42de609f304d985ecc3ee60b4b0515822ac1766082b378e57c76161a3b14b78ec2c4c3ffe0bb1064a85e24572a1e8d18ca56c763ea60a4cb58eddca42b1d4b1d8b1387fac64b9531d8586833542d69431db9268b072fa3b1eb3268e82ecada3b59ad05e153476136617b30fb9827cce959451d8f92984742e1a4f053aaa8599418ca4fa0b08ec797c3fee0b5f320e95b64114a175f0b599dfb43eb60cdb0ff58586c2b360a1b160e858c416a20b0d18a59df642d6a1df5046a8d6aac83b080106a487c942cca27250bb5823ac15d609b30bd9831cc3ee60bb30ef98e5c2efdb175f36f695b64102249ed05a4878c43f220d2906348cb643d9d43ed8f678317c1a862d18b6f6c30043e4a175f2d768586c14360d41059099b64add949ed8acd85e6c3fd6091b0b138211c95da6eed85a485c4c3d5a251cab76c7b3c161a2a89064a89e22b5db0b9b0f3d9f3b295db0c5f27b687c943bd244713d365f3b63e4a0c4f2db68319468e209f30bd9826aceeda2c1d04528346c16360d4705c288884fd121ead23368317a9edb33553d365ddb65e821ead05868317c62963914adb6c3004169208a505c2935b4583a0d410f18858c42da233f4a6b6c2d24114a17eb068d87fac1636083b06a388884fd121ead062f8cd548cda1e310b188c03410720ce90b1c877928cdb6a6d3d36c2c3462962a14b536c7c94114a15b9063292eb42ebe1ff705af85acc170a2c1d040d8786c1a360b0d060d8246c16363b150f838241c1a8e098d111091b64fd1209b30f5687acc2de60c5f3a568d6c4cb314bad861798eb42eee2c1cb1d6c20bc875b724d0f568273ceb5a53a10b795d6b6e95a0af30fd98232c161a3914acd6c31ac2cd609b30bd987acc2de60cf3277c5fab6161a1f5518a585ad29d5b78f90fc45dab6d00a0938ab56c56e4179d66ad85869a1a28d5b0c750b869a1a4eaa96aad858882eba955b0b1105fb5cab61a1a165ea956c3004114a179d064c8b2a2b95b1e9f3a56876da995b724d219a5d2b668e243a0aa56c22942dca3c011ad48792448fa1626a456c2d242e260cdb0fc389c843cda) (ReplayFast.packedGroup 6 0x15c5049c515ce3c623c2922ae565ce114a0b0d18a585ad411aa35ab0efa85fd4efb20a770f3b822dcd8fa0976b339c2004e4e60b9cbd39c2004173a15b72c6e9c9ce161a314b2e6197b648bd216b4ae39c2e1c108e1feb048d85e6cb8a564738b4794ab288e7269d041c5e1ce2d6e0c6d05775a1ced0d2170d0f735c1cefd5a17b70f56825da80e716510f188566c3b361feb060d877ec16f60807043a85e742bda16513f3e8ee62a7670b3706368325a876709610452916cc18da1fb7054b87adc3f722792a2d9c2bbc166e1737041f825dc114a1fb90ec282c345f4d7eb38592834a2bd6747a305db5bace1a920b1304449c4cc188a164504b38295c3cae0cf70b7b85abc3d5e0a6f04b7855bc2ede1f6f0ed782bbc114a1ead043782c343eaa533304b08fec43d660bb30fdc91ab4170a09b30bd985ebc16960acb352187cd43f6a0b51044a912e2a66716b505a587d2c136617b30f598222c2cd61f4f040087c941a862271179485994c8e17133840082e749fa61e81068c82c642e320ba704cb827dc141e0d0f05878223c191e1df7058687a3c114a1ead04078914c3eaa1fb905c2831d4906609613c19c5ad46b660d4305bb520ced4860b5105bb8350c15722d190645895c44e494fd385ce82c4caba61e5d058185c0c182e1fd70ecf85cfc3d5a0cdf058682f0c18d663fd04d987acc7f6155d3ace98245cd0d279d3858682b9ab3a708a505ce82c4ca2a6095d06118288c2c461e230b1b824dc151e08ef0f8f85f7c167e179f045f87ab42dbe435304b082d8411c23fb10f59856cc3f720b8504d9876cc16960a2b069582c343eaa15cd0f9a87b3419e20a89058a85fb47ac21f8d06af82ca43ada7729352182674de860b870ff59514a86a708013e8e9e54c130216f10b6a85734125664c306955e54e17620c950426986c461120a2aa8a9dd64c88a6085ea0a9c3004169208a50b8985fac3eb615db0b139514c1a820d2905298782446c17253864382a1c3fd6161b05cd9714e2c621e312629c31442ca2545386008b774169144538f9f8263c2dde5f9305b082384166e0c9f04009ea8c13015f93859b8327c153e1737065f820fc97260aad2dc9dfab413bd6b93863a9d5729727641d31c99d5742ebd6393863a88fc4d4ba08a504c282c344e5575938400835242f5a1ead3c4985a0412620d31059885cc43e621e970b2b82d5c2bae08370f1b83404119208d7352887b5ce5260b0d35705ca4e114a09610fdc82c343eaa314b0f9a822544bb5749385d8906c4c9270bb1064a85e32f127080105ce9384c17ca17e50ff282054182a17570afb826bc3fde1e1f0b8f87bbc17de4b131a3890c4c2de54b13ae899644c4e4a176b2189c26cc16963008ae89c3524156a0b4b0465826cc3f6616f30579974d2b22708a504b087ee4170a6e130af79044eee52178ebf09c56c43eda178cb709c5c34e3e94e13a6918258447e20c0104529804c12ae1ef70ad782dbc19de0baf235682e143f5e7305053d879ec12f61feb0b0d8246c2fd60a47051d85e6cfa4654a2b009d7f8ccfc646a304f757f8e8d460cd6b7f1c7c9416261e65066288122cfc744a33dd191a8c10020d490f9287a7c2d3e16d906869258cd2c65ae305d289c942ed61f6b0575826cc3b660c730fb98202c17960d2b05b5877cc96c62c352771c5d043e820b890678857242eda3258ad71c20041a921f2529fe9183418d60a6b0b35826cc3b6617b30b7987fcc12561d6b04e5858ac2ad60cf325b18b0d42e821f41066082e2419e215c90bb6934842eea47638526833143e8a16830b5152d8e10020d490f9287c842e420ca105c4856c42b92081d05b4877342c1a1e25052187d8ad2c71ef120b15258e3e4a16651a388eb94a7f94163840083524b8c6272529fe831ac2cd609b30bd985bcc19e60b8905d8856c42f622c350ae4822847d0d5c638400835242ed61f6b047582bac13661db30bd9831cc3ee6178b04c5877cc17120bb10ad885ec4586a15c9043c8228474e947a38b869d552f74708a5235182e7c3f3e0bf705c29ba8cd4860c01043085b449b470b4924d187fac3eb60a4706949528c2ca234dca4d1c566c10761e310aec87f642ca21ffd19805ba8e18026a433b949750cde860d40a351cfec4f5471eb305d9821cc136617b30639831ac11d61dab3a515728e2d621799057c5328e10c254a2ba51c2c34f59954a3845282e14434d44a3860082d24114a17130f36825b42c1e0bdf0fef8267c133a0b870fc38211c3fd6161b048d91ab4170a17eb0523828ec2f360a5f10d39f48e2c621e3104308d3229a470c0105a485c4ca84653c30f36825b42ada1dd70b078207c133e1f5f04ce99074fa3a4ac32b6182e1c2f0e2a150ff58306c2e1a17eb04038297cdb860b210b6a83504156a0c51068a85bd2a8470c0104528255c3dee15af05d7831bc9aba7d1d320e88fc4db860b2105c29cc1414f6097b0ff58246c2fd6179b06a08b07418a21e30a9e1dd70c173e0adf3ee1d2b0cad8630dcb6e1c20049eba0980bae1d840c47e251c338e18275c181e1edf0bf79830ae3874ec304005470e3f3e09ef04009a30c19ae09d72761df474b9860980ab61c2d2c119609b30fd985bcc15e674aca561c7c9456aa4470a961c7f7411b24570a161c7e6417460af8ae61c2c346296531ca661c5e7411fa0b790b095930e13661db30fb987bcce95968c3b06182fdc8a3a641d2fa15830ec83a7b83228e97d0e18ea445cb7a1c31443c62159b0ecd82e6c3fd60c1b0b0d877ec148e08070463828ec10ea7f8317c95750e169208a50bce85fac10360d1b0ff58306c1636159b041d829ec2f8e1e9b06a3878c43da2222117c98594419d21fd90ef282de4f8fa3300b521c30042f3a16313b948566c3b360b9b0ff58306c2c3617eb0efd8291c100e08c7051d821d444422f930fec9fe0c80872acd06a05fe0e1802174306288a2c4124216f50f7a827b42f057b83840083004114a1e9f31fe9f474170a0981059094ff42d3e4c832b01821d42d9e0d430ee18320cc506)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161b0acd820ec14f617c705dd85b1c154e09270ef282714fb360a53068e9736c145e7ead05975736e2f3a17430f71824cc160a177d05a15136e3d5e1e2f14329856c2fdd48db85a48229486b67c5b20ad834a411d2176935218b0742fd60a1b0ff58586c2b36083b053d85f1c659a7d9b0ef250d6e180208a504b29156c44ea09e13521821849b45455b85a482294124a0ce9051782cbcd486615b84b09fab282b70b4904529f16c1a527a5b0ff5829ec3bca09c5292d5e96e2fd615db0b139514c583a2568a92dc566c107617c7382d5f16e114a1f5b066d87fac2c36083b053d85f1c14361e470ef28b074e735705b86008bf442e26081b050d8346c1836161b058d8776c124e0d470529834743dd209d139cdd268c5f26222121cdd330c66017d9b860085c4ce3360d41040d8286c1836161b052d8249c1612619b05295c66e18021fa11f185866e18020b490ba1823a42ed216310bd08350410360d1b060d82c6c14b616c705538351c2e1222210f718584c12660b7905a1823643bb1649b845285c4cf636409b0f0287b8c14a609c513248d152813708a50b89825941a4a0925052982c242b4620e5062d5ec6e114a0d050b028304c142609650eec9465411f17d1b8f188f02453c96d1bb35683004169208a52cb599eac3c8209410498822c419620ab10614828a43cae0a37069b9686c2dca3c010b1387fac3d765ae4ad0dc5cdce4361e5105cb5c86e97d6601b11f882294170a48eb3cfc878c4152e0961043a82c343bf617fb0ff58246c170e0d273a755806e18da1ead054b8275cdd6609b9043a82c343bf61feb0acd878c412c273aaa5f5c2294b6d61fb92bb5977aa87d708a50bc285922bbd708a5058682e14f3d648eb0f18597ae3e4a1db924f95e7ae114a0b85048882a5ce5d61d9d3a7582bb42c4e09270ff58586c3d761d7b0ffd87d1c2f8e43730f7a9ab949ae572eb8bc387e1c1836161b04dd82dec104e6ae533355d3ae2e261d9d0ace827b414a61e1d39d58275a91d7159b05cd85e6c3fd6161b048d8291c2c4e082704238fd72aed70c6d0f5682a5cfb8609d6adb5c7c9412c223f10f188566c17361feb0b0d8291c1476082722b59782c2b721f96a2b5c2294170a2e76acb5c3004169208a50520859043d2209910ac88269c3ace1e170b8b87ee4e4d5666b84038231c9ae609f50f7a82bb486e5726b85188566c3b361feb060d8291c3e760a670bce9deac3fba15bd05868799c3e4a08a50adc8c52c4bc255f31fd8825843b4e1d852f625deae2b060b99059c59eae3e4a79cb04dc856e418ca0acf29d55ceaead863914a9d5c5ddc2b9e17cf05a485c4cfa5676ab28d587914168a0b8f160e879442fd61feb0b9d89e62a3572c1d048882adc105e0c2f0bcb87d3c875976ab8467820bce4a64b1d2e398f0049a56158f05a4822942f3a17130f28878c48ae6159b0ecd82e6c3fd60c1b0b0d87d6c12761dfb052387b6c3e760807051d821d4df9609ed0af682bb48ec20a390529834a4164a402b14d89ce143fba176511d85f4ae12c2752b0417934ae9cba08a4ba95c20bc169208a50bce85c4cbb96158f046787944e4a64b1d2e39915cc3c62159b0ecd82e6c3fd60c1b0b0d87d6c12761dfb052387b6c3e760807051d828e410ea6fcb04f6857b415da47610529834a4164a402b39c287664536217651714500aea8a641531ba6859b2df970c0105a4822942e2616f504ce827d43b060a53068e834a42b8a08690f108793480e55dcb8ac7879443c62159b0ff58589c119e3c00bce5d5b2c14de76cb041f97b2c114a7ead0faf87ab49d955ecb84529782c9d971fb931ae5db2e76ce08a4ab65d0d2c3f0a16f70f57855bc3ede54cb3e6585adc99966eb3218e5f32e111262493c399c932999708a50b5982bbaa99708a52c6582794a2963c00ac65c2294819616b73c3987614b6c208a4a065c3004dd66724d2c16969842c360a3b057788fc48aba45730af6831447a620d412651858c2869708a53e2585b9413ca16b3045982acc8c9609610b779992ce2960a9f28a55c52e3e7e564aa8a5c2d242c4e0b271b6487fac1636159b0b6d9f972ac970cbf1e005992e3e1e63cca325c2cdc94957a4b8fcc8ebb410716a4b853082b6294970b0d18a585ad411aa55f306175f12e16921713370582584bc16604b0f22825143dee15af05b7833bc89e616eea825d3e2c1739604bbdc58347c113e78bd1e9895e2a9f172ef5301c9d62aaf1708a50fdc8f7443c617b8b845282e74f31608370fdc82c3462961f3f05c289c4c7f625ed93ac5c21cc5a160c7305218a252f3170c010bce9d42c95160899064c85a3c19ba16dd2c168586c14761747045285d0c3f7229e505ec82e1412054a8b84529322c47e23d410b0d8209c197e0b851eb35322ee49a582d2d308586c147608a50fdc830042e26455d1dae915ccb8e609ed0af6831442b3a0a531e98835043c3a163105908218416a254a30f928277c185e0b0d13a78350c2e662d18ba85c20041a9208a5069882cc43e621e970f1b828041a021f490586826148aa15e0bb75990ecadc17520b0f4b8595c16ae08370f1b82cdc94166eb329d95282e114a1fb9363e5482ea9e60889257997bcce816580b0f87991cae8170b0d18a585ad411aa55f305675602e114a0b0d18a59fab42d6a08d52af988fc4afe61f3f0bc29dfce12222712abf9c229412223b5d1ea0971cc2c36159d0ece8209c13da6df3065f85e147acd6df38b898294c3c3a09ceaaf9c2e741a8625e11ad5913646d9a2724a4f9c2e74161a314b301c85ad49f123fb2af79c31b4135a5b92a779d8924414d76f38be38209c3fd6161b0bf587e1cc49272cca579c2d242e261e4504a287bdc2b5e0b6f067785bbce9e70c6d2279553cee1e673730f5b513ce114a1fb905c287794443a7bfcb879de9cc81e66eb33839503ce173a5373139285dac11d609b30bd982d2c176609ab058685ad489b23fb2b9b9d6374cce55373845287ee4b2e54373860085e74104225bf06aa535ce65c233311828555ce114a) (ReplayFast.packedGroup 6 0x90f0b37879bc143e15df10eb87ee43ffe4527230b824fabc2f08a50fff8e99a9c2f0c010bce87e642f32682ca30bc2294a2ce0b85290b5a85e16921e49362096af2a42f1fff0b6c9a05c884e1f5b066d87fac2c36083b0f239105e5f2621a72c0bd0b9c149d6817bd73831d4161a1fff37f38773c77423fb12a035bf9e3ffe08773af3834ccac9a1dcf18a59501c44e20d430635826cc19961fb51e5587d5411be1dad1af75d79e10021fff3393876b411be314b0faa9fab43e6a0c9533c2822842e421dcf0f928350c90ce17331a708a22459397ae78fff8597ceaba170d272c8fec499ce0876a173c5e74e1aa0b99066c87f7299cf1f25045287ffc2e86314b2eb3834cc16ca564d29fe9889c2c4e0927063587fac2c361dcf04d9820ec180e1e4734a38350c111654a30b4685cbc2cb216310fe28d672bacf0b49045287ffc162a1f350faa8237c3b5a44f321e89b104fd667e30a8b3c2d24114a1fff0bb287d9411ca096526338597ceaba170d272c8fec410ee0b1518a587cd43eaa08df0ed690f447aee6a68a633c7c9418ea6ba7043287ffc161a314b0ee79219e3ffe54071dd08350c44e23fb10635821dc136667270665876b43f6a08df0faa8f2aad74f08010fff9d49c11126d2704868c52cf38e67270ed68237cfd5a1f550f9a82254192a67850590822842e4248a7052782d243e4a08a50fff85d0c3ca215c5386a904c42c360cdb0f6385a9c683a0d290574824cc3b9e084305a18ee846fba34e10ade8269418d609b31b945229e3e4a1fff19df9c3542c36341d0f7185cbc3b9e0d430fe289a4ace4f0c0105a48933c87a23d773620879241a520bf10bb48350418a253f8b693c7ffcee520a4eba93c7ffc10ee46a339b95149e3ffe09612a038773ad24f179d0b898244c1a2616d337508294cd44e7534b713c22942c4e0b270ff582c6c14f616db221387792d44f179d0fae87af415b21dd8b113c22942b36179b0ff58246c2c4e097b2a13d59343bc96427a20187c92884f0b490452830642fd20d28a413c594c2d257027845282464d98e090d06469a1a4eaaa7c470ef782d7c15ae1ff70fd78257c14be17af04f390f1c2d66175ea1e3c22942ebe0b850f929bb1ccdb208a518a59671cf98d79c7a825997aab38f5ed9256382004173a16b50f5a999cc11aa15c1366e5bb1e3e4a08a50bd28219462961fb9322c97acca58e4ac79fd88ee843d9d52c78b5a82354feaa35aabe63c2edc3f726458b663c2294d88e7c47343991e8c3bde0b5f056b87fdc3f5e095f052f85ebc13ce0985045287ee42ebe16b320a39cd9482120c6d0f5697accadb278930f9282194110a0d2f34a38586c17360cdb0fc38249c2c626eed05a890fb2d28f0a1b051d8791c434e72a117c95051e3e4a096104888b074dc2a5eb30bf58286c8a3a1feb0b0d85e94170e0cdb04939bbb4fd5a0c5ebe23c7a9c8f4616d6b623c300416921f250452831d4da3617050bd282194cd5a57070f2082504126208b1065882ac418520a290f2b828dc1a6e1fb928c385cdc3e4a08a50b599b61c152e088526c38315adb0f0c6d3cfc5361e810e161b0f3d8249cb90e7e87050187e6485865195041c5461e12c209113b8382a5afd0f08a50bce87f74148e16470ff58306c3d760bbb2943824143bca09c5197254a1e114a171304b2834945e9d5c87845285c4c11b215e30ffe834143b761feb041d85f1c3bb216130ad182de4635140878bce856ec2f761e47216194b0aee0f0b0d335d55c1e169244070fc282d9c2cae1ef70ad782dbc19de1fc9368382584a80e08ceb683d381c2ddd4d078bce85fac10360d1b0ff58306c1636083b0f5d82eec1a8e6e070fee82364a08a1fd8b703de92c2f394e078600822942d6623f13982829ec3cf6097b0ff58586c1236169b0523828ec2f3616310f6882184434d540785868c52cb7f54407845285e742e2675fb04ee8577410a61e17041b855bcd7f61fb9138982c3462967bfb1fd89f8eaf7f73ba10be756fee5b6655f2b5fdc25843e7e08a50b598b0741436161b3f5682b7c3d5a574cbafdc22942f3a171327bd8777417ba17930b8b878dc3ede0cbf0b5997dec3cee1fb9357d82584583a17eb0ff585f1cfd5a5c9cb57dd03ec3d5a48fb0f6f54bee10020c01327d8350416421f5904c08341417624b70b27dc200416825ca304c085bc485c148fb85869fab47f623ba10417503ee56a637131ea057dee18da76f315a953dee114a797b04f285acc11660ab3054f8300416921713041f8294c124e161b050d955ec3d2209913ffe555ee8af6098f160e515eecc96514abcbdc2d24114a17133e3d879b412da17e70b078207c133a0b870fc38211c3fd6161b048d85fac148e0a3b041f888843f72627b960e909eeb9420838be3dc3004169208a535dd822248f760a410b2087a44132215910fdc824441462159b0ecd82e6c3fd60c1b0b0d8291c3e760a3b2c9d51eee114a1fb92dddc244455256bbbb2dd85adc116e15b70ed39b6ec12c27073218e5b6ee114a1fb915495d6ee114a1fb93521596ee3e4a088511f8982ecc976582d39268586c147646bb05ab87abc3c5e2865058682584cd77314b3f1d51aee161a52bb04c782bbc166e2c1d15d554aee86ba1e970b7b8a794629609610b5a82354abe61776b25dc300416920a410b2087a44132208972475828c2c1770c0105a49a4ec148216410f48826442b2209a70eb38225c14620b0d18a587ab42b361d9b05cd8779c3fd60c1b0b0d8e454148e1f3b051d82584b2774ae505335a4eedc760aef059b82c34629635333f1dd99cc192a1eb4b71dc5eb43d5a44db391d85bdc181e1d773f568794412c27d1ab91dd40ec8ab6683b04088b07486b617eb040d857b43fd60c1b05c38561c8c82099cb41dddca4de86407321ad540ee169208a529ed9ef6c583a17eb050d87fac2c360a7b066d8eaa2f7b70b493b949bd0c80e67c5b069454f6e16921dc932ed9a90cee52176937a19236c70927a5ab2edc22942e26096104088b0742fd6081b050d87fac1836))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60af84529953c2dca09e51e0085acc11660ab304938586c1436632ead97c26a448256b2fa8a592cbe1a1a175eb997c766417325c40b197c30042f3a752f050a85854bb6e5a4eba97d14bcbb6e4aad31e6514be583a5db7042f9a4be151a46cca497c7c34ef99712f8b79877cc906209b30639831ac15d63f92a717d07e4f261762f86a182ae2ac5f08a505dc8593a8c5f0b490bf58863457121feb04748c7baa45f1f2506628dac2845f1f250f128307416d16c2f8f928350c144a16b8aa17c2c4c4d0e682ea217c2c4c6702674f3417c358c2d25482f8f86918b2e05f16e31e7f540be4aba0b9cb017c35243e4a0b130f3282094184a15c90b49823b4cc8147cf8400826842eb15bcf8400830042cb21f590f5c8350411a25130bee7c22942f3a17130ba182594138a1ec527c68294c3e3a35550f71824cc184e0b430bbe89a3afd9f0d490f9290f44d9ee7bfd063485f145f1215c8bd67c7acc176608731685826cc2f660c73063589d2af99f4ccf0b0d8286cde9d4ccf8f3d87e1c48a2159d05a4822942e2641351ce8878cc6ad950cf85dc8253ac19f0d13048982e8c2b4632e4b7a7d0134c6694f4fb4b196b8aee9f1e4704138a482ce9f0d490f9282c4c3cca33810fa285a4c2b920c1d243850d3e1802179d050a858542b6a09eebaa7cb2d43bb1554fac6682292ca9f5db73f2782fdc114a4aad0fdc8ad1c2c360a3b100e8a792fc9f4e4f05ab9cedc11ad4e4f860085e74d76e478f050a85854b49f63f104f7822943f720b1119cc5893e169208a50688856d467320afb0b7d87bec13f60ce50bdc87fac1836161b048d87d6c2c4e0c9b05cd87e1c48a20b5b0ace825243b5234a4a3c7c8074ed1d7b8f8f9287a0c118a27e6a5c7c30048ae678f722ae58e3e2f6a0bb526c782484137a504ca6c7c30048b1e0bd90f30835028b1f179d30c785ed4176a0bd9062a9463e19fa1fdcb0c7c995c2f39418f85e185a0c2eba09591a7053a3e3de25c62bb47c7c94a1ee5a8f0adc9dddc2d9d5a8fa7bb95c3c12c2770f0ed78767cde1e4c8f0b4f83234e4054c8f84888b0743b6e17eb068d87fac163653fd0be38351cc7fa22210f4f8244c13c6494cb787c2444c83a1db6bb87c2a34b741570f8f9295fdc1666173304d282e942cca630f3bbb876bac61f0b133bfb85a4c2ed61f6b0475833ac15d609b30ed985ecc3f660c730fb982fcc3d960c6b064582f2c13561f0b0ef99183c47e2660fae1a85b3a8c1f080106a482294ccee72030fdc9325c489e090d0646876dc2c36169f0fc38350c178616830427830e468122f290b5c89e2419a215c910388847419821675279a5dfdeeeee1d9eabfbc22943f725c350ed78767ca7ed6bf7840085c841942160ca9fbc3524e4064c9721e882434191a1db70b4f94ff492c64e590635829ac2cd609b30ed985ecc2de617f304e5858ac2ad60cf3367b831a42b922071040087c942b62176d05c487c8413020cc12a7b91d8c42396cf785a4834a416524a88aa7bc2004198217410bba5e3de2bda08f506288f4c49a5a15b4a87bc7c942f4a0865055285694aeee4f77842f9ddde151a63b6abbbc7c94114a0b130b89999dc3b5e1d9f39019e9dc191a1fb9264b87c8c2d3e1db729fe8221418d60a6b0497826cc3b6662370ad185dac3dd62c1d34a38586c124e0a5305e9891742d256677854688fc4d4917a778f92822943b5e1d9f390182434191a1fb9264b85a7c3b6e53fd0442831ac125e09b3311b85dac583a69470b0d8249cdf6e1e1306138946c5c216fb7858985c4c2cc61de30f7187a7c14a65fd124135aede3e3e179f39dbc2a34403a63b7845287ee416227334aedbc2294173a0b130fff830d484ae0c2305118588c3c46092304498324c122e0b170b1b824dc151e08ef0f8f85f7c167e0a5d0b1f824643f7272b6a55bc3234b05972b78f92900dc2e0a17a5043292cdc12c26037245b912dce06e1676a25bcfec43d6609b306359df5a916f63370b3b8fec413121e890f59856cc117e09b30ed987ab414560d2b0b6f821342c6a15cca59bd78dc866e1677319bc31b4117d4337845f87ab42dbe0b0d0faa820042d6a0b4b0ba5826cc3b661eb30495858ac2b9a16890b788e85410995e378f92980dcd06e0885045f822bcc46e2c1d208482434191a0d5f2aab9df5ac46f17eb050d8346c3fd6161b058d85f1c124e0d4711108344cdd420912b41bc59dc12227037b6209325ce9416037b7eb82292806f08a5292b93f5cdfaf16b3045f53f5ebbae08bebbebc89c43f9d57d785a4822943bca256d0694824743dd14bd78fc49175417f153d7863687ab42cee43530b6f5775e114a16d905c292c5c2cee4b5704b08fec416c208e10f59856cc176609b30ed985ecc17e61e0b064585e2c13e6170b1a3882d243e4a08a50fe78ae741a8609a505d28253c187222a7065c85ae42b3216c51df6859642eb20b5106688576472221ef10fe88c48414760a890b6f8764414a2161b0f5487ab41a521d6d1d8b52d5e3e4a41570fe79855c121a0c8d06af9555c44e2166527825555e10020c6b0b35826cc2f661eb30fa587ad4a63a3724b0abdc4cc82114157960e85fac14360d1b0ff58586c163643530be38249c1a8e16df111087ab4c71152578f929895e2b721fcea12bc7c94114a0b9d058987ffcc62e0d03058185c0c11060a93060b8585c3fae0c370b87875bc123e1ddf069f8217418ba0c3f048c95ab4f72f639705e756e5e18d6166b04d985ecc3d665bfcb1cbc7c94a92e0d3304d2821942cca173f234b8f64c992e0c772b4b9fa5c114a1fb9208490d74dc2a451cbf4bc243417860c6b04d98ec544ea95697b89982434da394697845282584b92e0c771fd8897843f720b85048693f4c82115c97845285e14992f08a50fdc92c5aa92f25290635826cc2c16088b04528593c2f72173f2b8b831dc63e25f178f9282a94150a0885238b55c5e114a17852d8b51c5e19722f290bac56c5e114a16b3258bc31b4122267272ce258c5e114a1fff3813828fc3c7e1fe7040b82f5c2fae) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc27051387fac1836091b058d85fac148e09bb0b1d85d6d84020afd29ef88fc564032c1d382274806173a175d05fe924d42d55c20185a485c4cf93eac010f228251412ae44f2d600c7c954802f00104dc856e444422c1d39af8be4b48030c0105a4822c419621757061b824dc19ae1649054b822b4e04df0018452a000444422c1d0fdc8be4c96be094ec000c2004173a4bff0bf287f94102a0c150b578587c3e4a0c8d160e9577a97ff53ff30575cffef3be1d9ea9ffd3bcccbfe08a50fdc8b0745f26222125af822b4196d65ff84528b0743f722f93111092d7c109d71ff8b558e32c135561ff845285ee46f557eff8fff982bc195a172b2c648f6faadff08a50b899d0fc9afe0baf306f9f6a4b3be0a470b238251c3fd60c1b048d87e6c3d761d7b0683823ec3e0e16bb04839c1fc131a7d7f0529832343f722c1d21bf87ff454320c0105a48778c10260c79369f87724123a7641245f913ca86ff7c3f06895f5fe2dc609130ffe9ccfa9aff080105ce85c4cc77e17e50ff282054182a17670b57826bc2c3e0b1f306f9677c136e08ad213f8294c2dc61e1d04898784c3d3a0afd0f91875b4c1aa1f34a13fc7c94114a1653064687ee4583a15ef31ba89c94af8251f4ac3fc22b4c15e0afd291f5c1fe1802171339df8294cfe6a09a30b769f534ea9a1e13050182f34169a174d0fba8788412a973bf8b718bc9cec7d63bfa91f82bf444420a030ffe8291c2c8e094706a387fac1836091b058d87e6c3d761d7b0683823ec3e0e16bb04838346c18020b49045285c4c191a1fb9160e976dce60a37cf3a9f82634e67e0a53051c9dcfc42220c79369f87724123a76410ef2922fe3ed20a2d0fea85604a13d40bf858987aa49a420bf317e089622ee7f0b490b898334c2da60ad31d8b834a4b8e261deb99fc30042dc61e1d0616858b42cc21fd4b69fc2d24c8be0d28ba9fc2d242e2617433b1f8294cbe9a7f350b768784c123a754d05e6834a43f060b4d05288a6faec7f16e30f0e8784c3d3a5a9f0b268fd9c185a1e090fea548fe12260d130b719f0fe114a17130fdc9cc1479fd743f860082d2411620cb1061485d5c186e0937066b9f6a4148e1feb0f2d90fac152e08ad33ef82bf4b7bd67df8b898244ce05e0d12adefc3234f88d6bdfa6ef876aa97bf1e47041390f7aa7bf08b1055896b9287bf179d11108244ccf1a0d12a6efc31ccd0e24cdcaaefd81342bde166538465e77e115a0c76acefca3b4973d69df84528b0743f722e76a8efc7a94971961df865b822b4109d7edf9b678767abdbf0a67045282ee42b3216c53b568abb28dbf08a5048c8f87486696adf845282464eeed72df939087d6c19b616db0ff58586c163617c70f2382c9cc71164df9f0e9d27c866a161b0f7d8791cf3426f2ca86fcb594c1bf17eb068d87fac16365178b7afc20042d422b34bbafd9d7c3b75575fbdaf82292cebf1feb041d87762f6bf16c50acc9ef52d6bf31c1041d52d7ee65e179cb9afc5e74e65e158eb1afc7c9415fa34150b0985aac3b5633550be387f1c13660c73044287fac18361f730439832bc2fd61dbb04dd94beadcbf765f06a75397e3e8a2d4ebb2fcb59c3d7609bb0ff58306c2fd61f5b04ad9b132e4bf0c010bce828542c2a081f068f877bc925e09eeba2fd1b34f99d545fa22f83522c8bf172527b85117e2de60b0b04459567c2b91485f8f219c17e3fda0c32a82fc2d24114a0be9040c834a2bf3f1feb048d8291c2c76427aabcfc2e743c7a0a3d0f3c5ee7e180221a735cfc9b04d4954b9fbecf8df3c4441539f85ce82c4c3e061fb4becfcd7bc6f9e7b3131c45367e3eaa08b4bacfc350cb79d559f861c9b0bacb3f08a522cfc5acc89e5799f8f928796c16b61feb048d85fac148e163b0fec98abc185e1659055795a7e1a8654aeb34fc22943b0a1fb93c9856a7e16920cdb0fc39327ae53f08010468822844012762ebe4fc305c122e6868b64fc3234893d4c9f9b1487a72e93f0cdb0fc38249cddd9449f91f8832fc114a16b305c2903eae13f0d0d2c845427e16e20cf8b04fc77541639409f8bda82ed43fb208390f30824841a81571f84a492c7c5d5a159b0ff587d6cd8994b1f85a485fac14361feb0b0d8566c19b616312d97878c2ea3f1e490b1d8246c16b5451f90d8911caf23f08a505b2823942dca09e51e0085acc1566716f24b78589c3c4e0927069382c9c3fd60c1b0b0d8246c1636159b041d85cec3e8e1ddb0f2382cec2db64cef044e9207c14722eed065b5607e2f32681f868483502903f0d4905a487c94fcde0aef0f96822fc2e7e0c8d35c285d7cf59e49632cd794ff47f620c6b0535859ac3cd609b30ed985ecc3f66177305858222c2d5609cb06798252c8dde7aef0557828e4185e0a250ae482ca41a52090905a787ba42ba21738a377d6bbcf5df69af061756bbe1a920c2f06a18b98411a20cd113c4877c42b921eb10ac4533bea29616310f1882d443b22097706a487c9416261fff057787cb4117e173f0baf830bc44e259af23068350c18d60a6b04d9876cc1616088b065585dac13962e610512858942b9216930b0e823b43d06160d051a85dd2d2df09b316da525be5ff608a4b8b7c22942d6668af115f505be165a17b6bf37c217c3e5a09deb737dd9bcf4de08bebb37d99bcf4de173eb337dc9bc15de7a6f8546969be114a0b8531db529be2e5a1ed6b937d32bc905e7c6f06869d1baf8df08a50baf82e14a99a5c34ba37c31d4114a686f059b82e14f5225c34b437c8fc43e4a65af0adc8978443c253fd0635829ac3cd609b30ed987ecc1616088b0b558272c129675af24b19a6bc9b5e7daf845282e143d0a0aaea6d7c2a34f99d75af9dc9938bccc6965af8452830bc170a4234acd7dc4bc162569af8400835243e4a0b9d06a187f143cca0c39179485ae4197209810668825642b92175d0b54832a42d0609950bba58abee2e20838a157c28ec3c8e2aed30c79c5c2995f08a50b729a4baa95f1fc51ce0592be10462fc10b4187a0c6f3d68af845285b94ba6170af850d94c548c5d) (ReplayFast.packedGroup 6 0x91b0523858ecc55da5619a0e855db8ac30b49045283494124a0d29277890dfbd2c31f250fe28e5d47912254904d98322c15160a4b0635876cc2f661f6b0fc589c943bf217c30f328598c190617450489855dc2f8e1fc70ff58306c2b32093b0f9d987fbb4c30c010b89996241222161b33ac90f44609e24cf063d87a1c3f0e09490f248af1d98c20d411dd382fc43d266d3ee630c300481a2080917366d186114a16c51a6895d7bc8c31f251a76aa184134a27250fb5876cc19163c8905bb6a186114a52c90b6c82e14161aafa1069687ab4101e376d1229831d53f421f553c1967e8612c20c8d24196be86114af5a10fdca36842fee08ad35c98258487a2244f18278933c2c360bdb0fc38249d17422453040762e8616ee0c010f928350c573a157704d98222c15720cb905a885f143f8a57d72c989a07c3eed8da1864690d73eb434c970f9b6d6863f120bb1136a656861a5a7026f2d0cf004e2de46490493616866f020938fcd0f6a85d341b9a1857eb6a84169ee9a185a4822942d8a15990ef2824959d422c1d0bf58286c3fd6161b0b9d8336c1a760d29051c82944aae5cea185a4820e477da083b061d834a43fd60c1b0528824ec3e760a392ab976a8614f61e7b0ff58586c2fd60a47051d8b074c55dd2a1d5c08586c17360cdb0f3d87a1c3b0e1f87049389c859141eca185a4822942e2616c50acc87795b7020925051c834a41a72093904d4bb48419a616f930c78d0ec3d75c8a185a4822942e26b3210f62827141a520a53068ea0286151a6adf0588858c42da21e3104ce82eb42d5a6a415b60a1b0411ea081b068d87fac18360b1b041d82bec11f60d4730c7876d43fb208d9041a6cc86169208a50ef2b6e04124a0d290ef682a34d5be099d0b5691903da430b490b898566412720d3904d48334c2df21ebb04dd87fac183617eb061d901344b3999218be38309c3fd6091b0523858ece089b1218fad8336c3fd6161b057d85f1c3c8ede2155c082abbbc431fad3ed0678862b920981040e87d4416d18e218f9287ffc2cca1ea50fd28d1c42de61ef304f9857cc13661db30bd987ecc2b161fab06358322c2f16098b04d587c2c682a159f4a108586c1736d4210ee782e741a8617c3061eb4804177a39c0ea10c2435004194218fff828ec489e69470fec856b42e5e1659046f87bc4423617f9043c82d8c2f62579f05fe640863e4a1ef10fe28eec41711802185a487ffc3c620ba906868597d0d821feb041d85f1c9346439b041c65f063ffe091128b3834b4973ee5c0fde0c229419b61e7b04939417ca84dabc1b2c49437cb3bd8bc1aedb834b5c781b3c1a21387d6d3b820cdaf1e0c22947b26d5c104f2959342c4e09274ee0c7fac2c36083b050d8791c3ffe2c1d220b757063ffea5c172e0c2cb411bda5c1c8e087ffc115a0877048892e7bb38308a5048c822943ffe159f046f85864bb6e1f2d043b64706114a1fff29648567c2c325db70456821dbbd83179d30c785ed4176a1fd90bca9463bed83571f0f246db0617360cdb060082d242c62472d11df61b062c624c5311df6eb078f020c32ed60c2d24114a15650492b2b0674e223bec560c7f343fc5f2c185a48229579820929616085acdf181c2c18452824643f72f640de60fb304114a1ee52a967b30799826dcd231673306114a09e52a967d306af1a0912da60c22942d3a15e5054e793063fd617eb2026713071f02a78123167e306114ad0c10fab856bc1622725f21a7857947b3248acd860c5c44192dd0c185a4822942e2696410f22825141a8a09570f7b82f243f9209930ec982464d55a08a50fdc82294b85a8e410b7298cd42c36099b05cd8761c3f0e23bf0b188314592821feb041d87aec15f609c776a082bb4172a169d0ada9827c3da1ed41f4a087adc12921e4917569c66cdc0e0d1b26838298c1636334f047c8351c9c2e618f17aa7a50611126e077f2072506180217eb0523ab9041a82618f0afd8218416361e3b0fec7f9063f361ebb04e382dc414c60cf8d720c5fac148e744cc720c2295ec83098539828f144c66996418600822942f3ac241044c832642b2e0b1179208579415ca1ee51bae922b3e483582d0b0d828ec114a1fb904c28576384830c0105a4822941622bf810bc085f24123208a50fdca5104148e2e590b2365106c31e9841057d87bec3fd6161b0b4d82e6c573198418bce85ed4176a17950fee833f4403a1fd9051d8586c17362451047a878c3ff0335f10fc46fe06114a0919231667e06a2963c0125c76be06114a0919265663e06114a4a4d0af2922b42c360a1b202669e063dca4e2ce3c0c30742b9187819e00bee06124e161b55c076e06114a17131533aae061436404d215762e0655da618f2e506ce0611421758e9c0c3004999e70af0b0d8356c3fb60a3b0f23988b412921fd931579ae7b9b036adf0ed76360617623358fac0d82bc115afe80eac0c229412eefe81057e8d0543f7209110f55826ac3b6617b3064585c2cf33e622d04a487fc418120c0105a4825c42ce227f0ff40c22943f727df8ef40c2e748a3e15d9041e859642eba77550b3e6da063e4a0a25267865a061a860cd11aa369a0619061774e340c20042b7a08d50521832d43e2a0981794082c849c2e15d8f940c7c94a7fa460d0635859ac136617b3044585aac2f560cf3524082a94110a0aaf2de7830bbe903159905a76d206173a175d3baa8c6d41355a481840083004173a179d04c082c8419aa0d41065a834542e2a175d0ade8290c3fba1fd5042c857642cb2167d0b31abc042b1216b16b806bc06100217710550824b42fda160ceb80c348410a20b4ef380c20041a92f1010b40824c42d921657046baf404148e1e4706a387fac2c360b1b053d85f1c124e0d1b2cef961fc192dbd018452888843f7299010b138249c3fd6161b041d85f1c143669def280c2e1c3f0e1feb0b0d8291c2c4e08273ed466406c1be7da906138246c2c76b200f880c300416924bdf0b0d8266c17360cdb069d822ec18f61e7b0fc38331c124e08a72b7f85f1c3f8e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5e0d558c2004191a63f10ef785bf413fa34150efe85aac3d5609ab0ad5876ac13661db30bd987ecc18e61f7305a5828ac18d6096b0f058322c2bd609f30b85823ac18560873139282c5506621e8d0bf7a00451e6215b71fd88d1c4115a95e1045a8335413020bb132498213416da16a2c798c2d243e4a09117808878bd46620acf0b2c87f143fb2083b051d87fac2c361f8f0fad87eec2e0e16271a0e85c943ed276f8d198c7c94ad3e0acec198c2cb43eaa08b56e8882b3b3a631f550f96893735a630c010bceb6f4411320c99054c85e9c2e1e1f810b6eb9f44121afa310607b24c4c15e0b2d47e8724c79fa20c8d054687fdc17ee0b150b7e8d054165a1f550b5587aac135609b30ed985ecc16960c6b0f058322c2bd6170b0475822d44e4add110bbb7e8c6119a158d4e18878742dc6f7d13057a40c4fdfe08b7061a824442bb2083b0ff587dec2c0e17070fea8bd933863e0313057a40c4116e98317c1882474122215d964088aa5c10761feb1d4b7e0c61222b031441885763306309115818857643f9a88318ff898f441475b03184889d47c2bb190318456a3f43c0631713057e877641076163b0ff58246c2c4e0c2724988294b9fa31dfd47e8c2a3417edf7d1857e8244c184e71310eec79f467322bbd105fb9d53c15fa9410dde8c780cea9ddbd1e5a8aaf44121a7202d5e8d70d415ce08d70ecfb73843b6e16d97ee878f463f8608230b4187a0cd891fdd1b901a3685ce02169f0f4fa37442e5a60aec6e8c2bf4b49afa510f9282e74489e43d118278933c2c361e870f638249c2d4e16cf53688350d2da28cd10497822143de21fc531fe85f0c2d06d20105de876f42ff20b8b0bc5826cc3b661f730f79972b32da31f250432990734da30d490f9282e742d9e0d435268b4804177a1dbd6a68a3344125e08850fe287bc4d9ee315d063482e2c2f1609b30ed987dcc3de63471152c8572319a308a562b09f73c3bc9d4d18f928269441c22724d268c7c94173a083d0b41828f5eea2092f044287bc561a216652e3189c9361a317c30635829ac2cd61e6b04d9876cc2f661fb30b7985dac3dd60cf304a58d1c5f6a1f751845285c4d8ac22e110ef28244c1a2616d319727ed463e4a08850f78980bc171217453f6772d4610020d490f9282c4c186a0b0d0ac6b9145d2a216913e4f827f4682a16ab0f55826ac2cce09b30ed985ecc3d960c8b0475a36843dce0b15229a85a4c591216251f2e7a54722a260af264bb4545ce023e1d2f4474546115a416ec8a8c2bf51b42fa51045285c4c489e304f0b0d87a1c3f0e09274c908244c1a2615a30529858cc14661de50f4e87b14d481fa51845285c4c583a09e10bf58206c14360d1b311b87fac1836161b058d820ec14f617c70bed821ec124e0d4704898344cd24e1de50b1985c9414a60ad31d8b791463e4a0b9d058982c0c2e061f03060b87f5d1f22dce1063ba0e44e7fe0afd46d09fa243cbee701058a8337c3eaa08b50fa595b0c2f6608650b358fc531f2309616bc8b738418edd79186a48fec507221eb30ad982ecc1a6a8da12084826cc3b6617b30f2fb9c043d960bcb04f9825d419be62010bb6857230723bde130577f64618725f16dec8d3ab499b9dd9184b38295c2dee1eaf04b7970d43b5ef99104b09eca42d6e08ad1fd888254c15df9918586aa644115a2ecf55e085adb532360af057e8d0551b427e890b5585ebd7d2209b3058a82d2c9b3dfe918f2c87d3b7d23e701043777a479122098f057787c94193e1e8f0f8b82a7c2e7e08bf1eeba624410bed89104868323417a2175f045282c4c2e26f5811a0a8b0742d5609ab0bf58286c185e09b30bd987fac2c360d430635823ac2e760d3b049389c94147217c3064187a0c169e16930b9c82f4c71d9d891ad2e9333b31230a8d219a8cfc4999dc89184c787a3dc8220a9f064fa42463e2e0b370b9f822fc15de085f058688f5df2220977334f85b6415fa16fd1a0ab4e042d561eab04d58323413661db30bd985d7c16960c6b0f058322c2bd6170b047582c544e4ad58104ef88afc3eaa08b50617b744610021f2505898350c2f861e83061c85a4c525a16250ff68228418660d630bac7e4479822080106a487c94162694110b7e827f43bfa34150b5587aac13561dab0617826cc3b6617b30639829cc14160a4b06358782c191609f30b85823ac10e634711fd8af0445a660d430be187a0c187216932f8b858943cca6af1179487d1419521f2904c0826643e2a0bc0de08d333c2c360a1b051d897f4169dcc119392823ac2f6609ab1a0aa5046115a60aef208c30d4d5be0c010bce828542c2a63f119cc6604610021e8168f0877db90230a090ef18d99be0230a091dcd82824444590118ef9966bc18e60aeb1392600462dc674f90489975442e0d9fe1840083524d7be1f89047882bc491f1b7e1addd856dbafc316ab04d5826cc2f660c6b047589c94a7f9bbe18bb5823ac136617b30635826ac682a502ef9f0c2214155db3e18f9282e7416260a230b118788c115e088529eb6f7861a5aede104449cffbdbc30c7755e09fb7b9bc36bdf0ad8911c3ebc31f250442ad68499b995e18f92832148ff1a5e1860082d247aeeabc104a4879244e4e09a915476a786184231cee4f0fc404139d89e185ce8593c129e175ce8f0c2004114a0b9d0fff83464163217190f8c82e9c3f4e169704cb82bdc13ee0a0f0f078343c161e088f0647858041602165d0f4785acdc8c20afd05c28d3b43e4a08a51bb682464161aece16e7087cdc110a1f777cd0855dbb9c30c6d46d0b6983d9c30b770f92b2d841a5a0c6d0f5687cdc101e9b61547087ddc3f8a1ef10afc87e2c2f660a8b1e446a3861a920b49045285c4d76c2161b066d8276c124eab6104b283494124a0a5306948594c16521ded13f68b2b42b9209b3067887dcc171216b10434829442aedbb61850d8b074d28d9b618f9287a944a91ab61da30855db96c38da106a1b69843e6ee9610fbb988ddb5422c1d21e88913c2c36092762b0a95843dc609130be38309c3fd6) (ReplayFast.packedGroup 6 0x9195ee4879dc170a1fb92bfe87e7dfb933fb14ae46f726114a17851eb385f1c3fd617eb31249b97beb9308a5048c8bb55301195c9845699073cb9308a505c2a0b238b930c01045285e743ffe0899064c82a6410ce15970f7b8583c121e1f0f0b4787e0579920afd63648263c2d660b8547649553c3bb26b5f638463b261a5a1fad063687ab417ee08b757848303b8d93170504c787c94114a16b34164831b43d5a08b70442823dc3f721dd9041d87fac3b761627324d60b26114a09194f446f3272992acc8ee64d4b24131e16b36a646b326131e08a50b5982e14a592d4c98fdcaefc329930d2d04c787eb4e04e0bf6c264cf75448a1f8c9a964ae32647e264bb4c046632618020b490458832c4f3f20a96f864d433d3a11b0c98f92a7524137215b9063285e94a592c3494c0887f3c3cce08a547a485d5dba918f498b338300416923d937380bcfc411620cb10558830dc19ae09d705cb9b61c191a0a970b6b87cb48f460afd06899ab944cc21fc6e1a4c22943ace1e570bb7b7526170a9808cea4c22958a921d670f2b833dc2d5e176f048c82e14114a1fb96ec871526100208a54c08a252419021f110f538245d2e120ae6c4a4c20043e4a08a505cea8e242e0a1fa56b2485f943fca0815060a8239c1aae17570b0f82c7c12320c8d302675927f71208a55e248585c2dce09190fdc94fe412221da77e248d0542dfa1eab04d5876cc2f661e0b064585c2c3cce0d437ec87f126115a5db6de24c229518920c37048ca74242f72164ec624c7c94a592e70167c4bde24110a0c0105a482294191acf090fdc822c419620ab104eb85b5c18ae1f2d204391e8c2c360afd0f3d8249c1a26bf89ae4387f1cfd0e0c1b04dd90b0b9f1308a5066ba7623ef130c0105a4822959e121fb90458832c4db0e0a96fdc4c2294173a0b1305118588c3c460893058b858dc126e0a5d048c87ee5b211a3898452bb624162e0937048c8f64d3b131fb94e847b626100208a505cea26242fca1fe5040a8305411ce0d570bab8587c3c021701048c832342bde0b854bf887c93131308a570c48585c186e97090ecf78626114a8f092964bba2419ae16e705c2a7a263f729808f744c3004169208a55644856443f720b8529fc824443b4efa894344c22b484adfa89857e8d0541a2616ab04d587f1c136617b3060d831ac11d61f3b13928799c114a0d430be18320c14ce16c50acc87ce359130c0105a487c94114acf090458832c4191a1fb905c285b5cdb0ee70129fc82a5c13ae09610f969ae4c682a16ab04d5876ac88e209b30bd9831cc3bd21f7304f9821cd7b21ef0986a1b21c35e13cde11a0a73c27ce1208a4c784c2294126209a7046ba5c261232e70985c287ee596a1c7099390a60230e135d510bf57ec26885e338113d876c26bc2e1de4cd84c22943cb60d5b0ff58586c2c4e1e7b2a1374c262db643d1058d82c9cac99c3098fff8567d1782236ede84c229415ca72dece84c2e741626de914c04825741aba0a230b118788c112609170b1b82975b211f9098f4a85db41899d909ae1a85e7d42120d5f064692adcb4c2724d0b0da44261476082734ef684262e1a08010fe7b73842cee08ad305782bf4fd12e7010b6f87d541a86b2091a3885bcc3de609f304d9876cc2f660b4b069582ecc2b9a3fb10b788dc941169b209858abb0247f62e2098f59856cc13661db30515834ac2b9a0a8904267b026116a0b4b0465826cc3f661eb30b798582c1616088b049582bcc2b9a78f97ec882123301308010f9282e754fe2bbf105f285f943fca0815060a85d9c1aae15f70b578587c3c0217012be087c94b86a8da10f77857bc2e1a97f1ad8685994a3bda7f1868c833dc13ee5c354c086efc63e4a8ef10adc831942f4a0acf0fa7bcfc727e2177746d087b3b27e383f1330782fdc151a6abcc1f8c30d42e1a0bcf0b3385ddc2f2ed5f14a0882bf4fd12f1f172f8757c62eeedce1055b797c6682a16ab04d5876ac136617b3063987dcc13e6087340f8a27c63e5abd90f8f8cfec410e60c730ed58d054c15e1f2d40f8c5ddd93c1fef18400822b4162a6bdf0fc4822d417625c48c778c30042f3add915698828542c2a09150bee87d9c16ae091f05c08210415bae2f104869333c2c361efb058692b3413dde2f1c9d8982bd39e208ad04f798fc4162258f0ce78c56dd19e209ef31f89893b19e3fbb1063aa40449cb20911427882b3b49e30b6d0bb6a21c309e308010f928c52dafc20d434f38b79c43f8ac8710635829ac13661db304458772c19561d6b0bb58272c4e4a8b71059682c542fdefb710bf68f7bc3d060b6d5ab8832d419aaad7104c07edc616920c2d0b8387fac3cb60b871e278f15b16e3d571040083524165a0b1552b8ad5c4196a0cd504c0ab5c42eda15c906689517b5ae3177504ba82e4417ea545edab8c78d5d2e1d5718b4187a0c4e8e5240d2b8c2e7416261fff0fe985d8c2c3a0c7d4b407a5c610020d490b069afdc19a209810ae485db4a9ede171bdc79490412c627471a4e85a0cad61de71d738878bb3ce316636738ab9c7e02286b0e738c35243e4a17130f1787f150d6208cd0b7182c55bf620a530b299ac3510e217490bb6b21c418d60a6b04d9876cc2ee6088b05c587f2c2f56176b0ec5858ac2ad61e8d13928f7bdc8e20cb5046aad2042bea2cc0f238c20043e4a729f04c087d04a9ee0c4d0b4185a8c3e0a5c30e438d063c1739887186a48572455ae0cd1139287dac19d61db30fd98322c3e16559eefd8c2d242c4e1e27059387fac18360b1b0f2d82e1c178e16db04a48792515823066fdd8c2d243bde0c8d255b9e2f42c363d3106ad824443c92672d0b1864ec615faaab126678b2d42c361fdb0f7d8209c136a09130689827bc2cc634150b5587aac13561dab04d9876cc2f660c730fb982d2c1a5609f30439820042e26e6b104568fec5b5621e2f0ef187b8c2b4617ef052987d542c4e08b50ff583254170e09810ace85bc42fda1dccf358c56dd6fc2fab14358c2cb42fddfab18ef1824445f3ddab184568fec468e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4505e487f2413266aad048c82a343f7263350b0d82a6c13360b9b045d8331c2c621e31060087b442b02604506a866966cb3e16eef52cc2d24114a17130f36825b412320a8d662cbf1642d39a2598f86b130384b308ef0befb7163f8b30b871a1d9863bb8b3a85904526716699ba15b1194a6b167e5821faee62cc229416220a8d0fdcad304170e1f870ff58586c2fd6b328fc2cf21641a5ad859865f82a7c3e7ecfa8d42cc2614d5bdc85984528246447e2ed9906177416610020d490f9282c4c2f620b890fb9823cc19e609b30ed985ecc2de61ff30b0582e2c2d56176b0bf98762c1a96162b0f758792c752a542f5ecc83294184a08255a8c85a4c2b927b8f0fb68328ca45e0a4d0f60876537b330d490f92b20641625ed998f9287f155132d19970cc87bc42f62902105c487d14118a1f730479833cc13661db30bd985bcc2ed61d8b0f25950bc5a9dd199ef4caca6323330879554c78666197e0a9f0f9f8217c13be16ad47d477a662ed61f6b0475826cc3b6617b30fb985e2c1766098b043c832fc153e1f3f042fa3ea42d5aaa990f788277b5533080105c48846c17623f54d94cc32fc153e1f3f042fa3ea42d5a0a8d04ef87bc519320961045285b65d7d1cc99b5978f00319331f2519aa87e243ee608f30679826cc3b6617b30b4582e2c2c561e4b4ff48799351331f25045282e7416261da51a38877a4dd1216f30f79827cc3be609b30ed985ecc18e60cbf054f87cfc10be158b063585bac2f16098b057582c451f5216ad05468277d24321ef104e1af0642ebab519043c826147222211b3168859642d261fd937aa820ec1476175f0ff58586c2fd6b6c0da8cc5ec4af3dd51985a482abcfb5eab810b0d82e6c19b61e7b0f438761c3f0e09270b18878c47802d4e90ee482ea47d26db80d08cc7c95f1d2ec190f528d1c42de61ef304f9877cc13661db30bd9831cc18d6178b04d582bad24320aaf3ed7aae042c360b9b066d879ec3d0e1d870fc38249c7802c8a0c90cc2e743de22f530617af0644e6a175cde0cc2e74177a0b630bfc7b06725d21ef17df48cd543f121f730479833cc13661db30bd985bcc2d160b8b0bb5858ac3c96a0190617720663cca338118ae87d142d266f5f21178572340331f250589a3da43f8a1e657d84a7fa6173a0b13126a821e45b6a0bbd1c8882ec42eba62d10aca828f50fd35b1d0b497efa6114aa8e9274782bf5d7d3098551f48f00517d3092706938586c12361e472e508abb347d30c010f9285e74185e1fc56b74a57a42c360a1b051d8791c55da1fd90bcc9010b2bd30b490f928229413360b9b0f3d858c416a2c1e905d88b0d45b6a0b2104d98292c3cca17450ef2833a43da1c1e986a482e243ee60cf304d985ecc2de60b0b04458792cdfc63033307875ba63e4a0b130bd882e2520421f73067982314136617b30b498792cc5a21f250fe2a408467024e5ec974c2abcfb5eab810b0d82e6c19b61e7b0f4387e1c124e16310f188f005a9d20a5105a7753a6169208a506948249415d280a10ef27e3a63e4a1705044282abd0f02d2a0d474c7c94114abf690b728f004124e514b0b0d85d7c143642af79f093d3b7ed31f2552b4822143de24e8f0617a3da63e4a1fc54db48ad8418d6166b04d985ecc19e60b8905d885ec45b699b698f9282c4c2d5671ff04d98292c18d61e6517e085d4c2d25a3698f92822941a6608650b3289c952da208eb04b085ecc176659a1048c82a343f724e8f52b4c2abcfb5e8569d890aae042c360b9b0f3d87a1c3b0e1f870493b2283e2d3085f2964bf9a44e4a08eb0bd9826ad02d3341538137f9a63e4a08a505899095c3bfa34150b7e87ee42d561eab04d5876ac13661db30bd9831cc3ee60c6b0f058322c2bd609f30b85823ac10e60c2f523485c341a8617c30f41830e42d26162514968bca42eb2d46904bb826b413be62d1382f751a668e23fb17234ebea43e49a4698baf832343e4a08a548348258412222c1d04bb8286c68e2161b04938f005bf5190698f9282294a2963c0113c98d1c47f62dfa984c2ae684155eafa98442a7f839f5352c947d4c7c95cb5297a90532b9ea32f53fd2973d4fb6a42e0abba937e8932bdbd21bba98f92822942e22404d04bb85fac143608850ff58586c155e173b053d8336c1a76092705a78f0041772eca0f6d4f56a4809a0d1b058d8351cc31e9328ead4db9bc15fa9328f2d4c217c47aefd290452a26a43f722c1d050d8586c124e3c017994626a6114a1fb9058687c95b5522f410b0d8286c11360d5b051d833ec110e1e476f9485c143f4a90911e00952b4a29609770baf8221549520aaf057e98abbb553fd290f9282294191a175f6f9485c143f4a1fb948488f0042c4e1e2704938349c3fd60c1b0b0d8246c2e36083b047d87c1c14361e47525482bf484f5a4a98f9296e649cb2d7e13057940bdcb420c6b04bb826cc7f621f2d3f37822142f561d6b63408338c185e0d437a40b7a03be5308a50fdca3ca4c15e791f659463ca6114a0afd559485b947802162704938349c3fd6161b048d820ec3c8e8b29041c6aca6114acb2984c2a424316534b5f05a77cca6130ade90d994c30059c52179cc994c2294151a1fb90600b78a42f39fd29860087c94114a179d069982ccc2e660865139285dac3ed608eb0575826cc3b6617b30639831ac16d60bb304d5877cda8521f3f065f82a7d245209195b1482bf4682a085f0fdc82a35bc530b1117a08586c1436ce29851d87bec3c8e638edb14c22950c52085f0fdcb7a45fb923b92c314c2a3447e2de9105888bd042c360a1b0f7da7e04f8de7daf7784830bb245308a504868246447e29c296e14abe04965ddc2985868217b38530b0d042f8ad1c2c360a1b0f7da7e04965dd4298bceb6f243dba09dd045282e14114a09190fdcadf24173e34153813bf72414ee0911138982434191a158d04af82cb415be17cf77848238c3e5e88710ef182824165232e6dbe4c30043c060a8d05888f5042c360a1b051d87bec813ddbc9845285e742e26e5c90eee8348c2e46) (ReplayFast.packedGroup 6 0x81f044fa5564153de305f6828339c3eae0d1f044f827bdba0bbd590fd682a7bda0bc90504988269c2cae15d75a82c20dc3c6e08d71803b30e561820b37045285acc151a0919326f929bcca9dc90585a4bcfe5fc0a0a29051ba4417820a0cd6f082c21b41a22cc38e082e0de5020b1fad0b9b7f816114a1713640285acd4c0a085306298785c173e1fad048c880743f72afb8d302c2d25b40a1e290b7387eb51ff1da05e50287f7c133eaa058fd6afd63940b92057d1ca3d651c720b110fcf64816114a0d2d0fd687ab44cca1f9f05d7b67043d3e347165fc82e143f72b005160e85fac1a361feb058d829ec1a8e22216f3c87c94110a092f74d08213b900bb7f9042f620163f6e086d5fac6c016114a09190fdcab9e3c00b08a57d1cbbfe414ee1e19068882a34403af238f7fce3d6598720d110f3b63fe62e2ef7f98588be0e36ff308a5044b87cfc107e0cbf0b77a3d641a5a44cd1a38824643f720b11663c72fe63e4a0a85643c7cfe63e4a0ba50432859944e4a176b0fb5826cc3b661f73040582f2c1a560b6b4cfc85cdc112e1f3f041f832fc10be16ef737c834b42d5a44cd6cfce8da413bd99f985a4ac7e414520a37066bbc7e63f5a8378d8fcc20041a928ef90b73b9be41a5a1ead13329909c3d3e74ad274792d8c9dc60980c77cc2d243f5ae6f90f148785d06f1e6f9fd1cb18e5fa51c6f98f9287ffc147e1e3f040b82f5c2fae090f0f378287c2bbe093f7ebc834cc10ca1665139285dac3ed609b30ed987dcc10160bcb069582dad4ef29779061a82c45c9f3080106a482d24114a1fff5b1c834b42b5a6427046f9d2b49d1e3d930fdc8780c2e5edaa15db08586c19b644272f0b87794124a0d2905948572419e20b890fa092d8c130197798fffa1a242b3da779845287ffc10ee17850b0ca8de42b3e42570696b2de612221fb91ebb8c13da6126a174be08779346f30c350536a0de61622cc38febcc7ffd86120c3566bc821dc14daee78e6bccd1c447e20b110fffbf8e41a5a15ad046fb15e6114ab9790572acf0372f31f250fffaf9e42e0a08850b97aed843c06b2d90b0db6a841a7608bb049395935d9420a4edf3cf21e5bcf353fd27a798ff3dcf30d117f1c6b9e6114ae4791a38976dd98f21fad0b5987ab43f3e16cf0f4f992bc2cd617b30679a29e590f24f4f3a56629e616921f25045282214125ebb610b0d8336c1a7608bb051c8213d38f3b4610b62856650b41cc79842fb8664197e16ad0546a61e550f1e479dc3c825dc899a0cbf0436bf9a370f31fad3aaa8999330f3085f065fbe3a350f3a119643cd6684b72e71a171e86c1e63f5a1f3ee83cc5e742e26fe39645c87b7410a60c530ac9a3ee4173ed85957dcc22942d66b7c8c7dcc7c94114a0c353aaab40e42d6699b90fd282a942b4a08ad5df094ff48c1a0c6b0535859ac13661db30bd982c5411160cab0eb5827ac1396084b5cdc82004162617cf06a1a03641302d8b90b49a2dc510e23e17527887ec4172240bedcdcc29e42db21684ccdcc22b41a920b490f92829dd77c253fd2594b5f842b1a0c6b0535826cc3b660b15059685dcc1116168b0bd5827ac3b1609cb05d587bac15be17cf06a1bb2e43e5e1de305048792465ce1e5b05ad8772416521feb048d8d85c2b9217eb0b1d8784c144a5bcf6408855e42bb1ecb9840087c9416261ef90fe2a03641302d8b90b4999ac5c2e20c7144388f85cb861d8b98f4182db4a9eead71065a722e6114ad0b9785cc20fc2d665d04e85cc22942f3a1713471c830d4eaaab139681c85acd5a620d23059185c8c7ace6e5f0be38309c3cee1feb048d8d1c43e5a17eb0fad876ec2c761edf29feb5f8418d60a6b0f35826cc3b661fb305858222c1396094b429c820bc1a920b4904528350cd35e0caf5b408572416520d2904928242412098539860087c94154a08850657820bc1a865bcf0aec9607c1a09b13985a4822942e261e4504a2833bc8b3e16eeff1cc7ffc147e1e3f0f378577d86120c355b1c638e77eb2cc390fcf6d8e63ffe0a3f0f1f8577df072159ee31cc2f7c3fbebf58fd1cc7ffc3cde0b6f0677afd63d4730c0105a482e6c19b62a42f91cc229414ee1fb90f27bdb043cb60d5b0ff58586c17361e310b188ac3414a25452e61cc5c4c3ffef8390fc985c5c1a6e1e3f045282a341232449efc1cc7ffd35b280390fc28795c2cde176f0577bc0e6114a0b8571ec740e6112e0b376c2c780e694de0c96d01cc5d5df1920c9ec01cc7c9447e2d7d90adc8875c3cce08a50467824643f2e201d3a2f75f6618020b4951ec87a4413221d81100eaaf659bb2161b05cd830c357b30c310acd82e6c3fd6161b0523b5b653db1e3d9e2ac8229347b31fff4eec85f5c3cde201d5c6c88dbb3bb30b495fac830a56bb1cdd9851d87bec3c8edec0daecc2294123208a50b9b85acc114a0b850bce96d346eea161b0fc38249c48a2159d0f018e064176a17b5165a85f1c3fb208390ff5833f4137a77fccf6cd863c2f3a177b0f7d8abb42f6a09bd05aa75b662f3a0a3b0f7d8791cc31e0bb50bda87f6410aa518ecd6cc7ffd95b20a8d0beb72b6785b21fff0546824fb65b30cdb056da4b662c36091b0f23a2e0385b30c0105a48229559b21e910ac882e14bdbdacd98fffbd364151a1e6efa6cc2a347b26b8d8ea6cc7bc42e5ad058f26cc286c3fb60a3b0f239ee7bf1b3a5e106946e366114a1e030fdcb4c24884e8be92b2685c4cbc2e7bfd4c908344c122615a3192f6036611a21e590f5c6fd673eb2855904cf67d671eb2855905d76bd66114acf59848c913cb1eb385597bacc2294a592d3590b72827947802162704938349c3fd6161b048d820ec2e760a1b0f2382cec583ac358e9acc2294130aa358f1acc2bf5f0b1a3599e86a742386b30a3925728213bfab30d63242f6f5661802179d0fff828542c2a15af040f8287c114a09192d27655662d66e5c8f2aced46578320bfce2acc5acdf1918559f52caa564d55a0a8d562c831d512b1a959c4aca896411498959900e9ab7c169208a50b89879141a8a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf664c1b2e759416ae15af068fbd9933acb08a50b8987ffdb2caa4250629828fc3e7e09195cb287ee4170a08ad7cb2ddfcc14edb965e2a282e7bb2cbd7a56032a25941a3217a77f1262596169208a50b8987ffdecca1e4504a282bdc135e15af0f37833bc2ddea425048c85acc1a5a44f2fb32c7ffd3b4a08a5048cae99417ca09f7044fa3e94153dba658452a8994191e171f065fa90942d660d2d5932d127da4cb08a505c2a5f145839a2658400ad19411020c813e4fa9094f3a60c356a52b84142bce172d0ad36d196114a0b9d743282d74193e16b372e4834b418da1fad27e9826dbd0cb08a55832a6045708a95596c2c6c196186ae0654832f84943d1de065d722834b54849c0658400822943ffe0a810b408595c17ae1e37059ba3e97484a16b35bd2c34b5cb91d7a5840087ffc121a7c9f75d282a043d2e165705eb82a35f949eba5e5d283465fc49cba58fffa0e9415ee09af0ad7879bc19dea4250696a5c13074b08a56ed282465ab49dda58fffa76963c7e1e0f060f8287d8612a425061ab2893ab4b0801045282e74151a0c8d4c08a7a95484a0be50bf287f94102a0c150b8f8327c3dde1f350b5982d2c3f720b85258b826ccc09a208904db67a96114a0d2d7b5285c7d2ab20c9efb52c2295b0b216b35582a6a95054a179d0b898348c2e46bdc90f3b66a96114a82a50fcf82d7c3e5a7acf480887ee4170ad0b92e4ea1c24583982a5e784bdd63f94b0801045285a0416ae1e37059bbc115194b16b30696a3c23694b0b115e92752962d5a46df661c7929767020800d252fe684109dc4a58fd6832fb094b0a7b0f3d825ec3fd6161b048d85fac1476179b12ce878c3614b08a50fffa829412321e3ed052c22943ffebf25048c8577b7e4b08a50fffa991412321e6ed792c7c943ffe15ad50928237da9b21ef10fe2a3b15ad89c7258b8987ffd964a17130fff82e4c3edebd250f1f72c97264a08530ab7828fc10dae004c992e8c9414defa24d192c7ffd9872086d0536824fb7a4bcd250436b1495aa4ab925661c734963cee1da7054ba509412edd52585a4878a43b4e086d661c7149619ce1f57044faf893724b1fdf7d12764963e4a0b130fe287bc45b6a4bd70f3282ec41ac687e8c892ea8142ddde125861abc7e3424bd1457fe2834b5f071fe258afbb17237c4bbd590436856db3c4b9011272cb1be35c4b08a504f2bc9131c4b08a505dc85b1477daab810b0d834ec11761e7b76507e8963ffe1dd744028577b344b08a504f2bee04ac99ca258696a0de3144b0c3568f07c896114a179d0b5987eb5284a1ddd7ae28f59b044b08a50bcebf9142d661fad4a12877747ace1e77661c85f1c77027e60ca12ec5155409e4258b8882a5b484b1fff7fe2830d5804a9825381385f5b304b1fff64129c09c17adc8258fffb1724e04e0a3f0f1f879bc143e15df6184700963ffe70270ff37ff163ffeb7c50bd387d9c17ce1fe7050b82b9de3f21f16dbe2c5b65cf89d7c5844fb74132f8b87091eb379f163ffeebc5049887a5c2cae0b570aebad41417adebc5845285e742e261fff62e4b3915ab8a1ddd069182c8c17261793069b878fc197e1e0305c285acc3f5a16137ae2f30e5c98217c6eae2c30043ffe86455ce2825042fae0a3760826e7163ffea9c5050f8347dba09a9c5845287ffd8a8ab2c5049f85bbdb0b252c90546913342d5a0b110fdcb86654232cc990452826156d898ec58bb593a3ca741b6c5c92282d3bad8b0d490f9282c4c2f62902105c4823143e8a1f730b49826cc1ac609430b79827ad7581b2c58f92822943ffe1e0305c2a0de57c8a1fad0ad6879bc11be0b110fdcb931413d21ea50ef48773c3ffe9744f262c7ffc3b9ead452213b6315718bb2452b2676316114a1fff406285cbd5702daa10b0d82e6cbc2e1de56d608597c1a1ade78c062c7c943de21fc549a2add15de8b1f250f32a408414960bb134b76dd163ffee1854ba2f2d14149de74584f5857ac3bd609b30ed985ecc3ee615b30f4587e2d2331cb458fff88a9c668e165f06a19c27b268b1f25058985ec520420b89046287dcc1366176b04f5ac1135a8b1fff0fad8336c3fd6161b041d8791c55da58170fec71516114a17130fff8314c147e1f3f0b5987eb4170a09190fdcadf23628b1fad5eac745163ffe15df5502820fb428b1fff5f22824fdfc8b44cd6c2c6f9163ffe837951bc87eb410edae45deacafd639c8b1fff0acf827bc173e099f066b87e7da889a645d96c9109b8c8b1e176b42619163ffe1dd7040f8577c17be1fdf041fb7114bb6eaa04f922cf005648b0927496c8349b248b08a50b628566455da161b751c8b1346019dc458f929c09c13de0b9f04cf82fdc15ce5af16a22e7d65708a090d064685a7d20224e5964826e1161a5aa84504b79c09c3b5da8458f92a41142b72d044f822d76dc11adb045feac85a4ba08b5db70b6764116114a5db7046b827bc175e0bf70ecf82b9ded0a09190ac6ade143d3e1ead78b46de16119af16905a487c94114a17130b599384c2e0a0885049787ee576c2161b066d879ec3b0e1f870f638249c2d4eed850ee487b143bca0d251f498294bdb0b0b49045285e742e2617430694824943bca09c50529834743dc6093305a187d743cfa177d17088584c12f20b793baf87813a30b0b494e3c82293c30b1f250589856c4198a0b890fb9826cc2d160b8b0bb5821e4d05e3910fb42c9995e2d1b6858b77bc5a3ad0b0c0105a487ffc148216410f8887a441322162904d38759c102e1617058b85c5d050a0d2d5142830d4e04da2858b73b0a163f5a0896c142c2295710a09b9048ca9214151a16e738138225c2d660b8529fc82444115a1da6d242dfff4114a089705c2992eb710bc885048682c342dce0b11401c72217210ab08504f37c2171ff216e6d842c225c191af038c842c229418ea9011272cb2414186a7555044b85acc123208ad04528769c2f0a23f16b82c2444a7f1970585a4822942e269b050f22825142dde16b367ac66c16114aeb05caacb40e3560b08a5067387d5c2b5e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80106a4bcad485c29cb505d8856c41ab209810ae485b54116a0ba10ec68d453e56b08010b4485bc4502a098104cc83254178208b50b669fe33b96bb7a54a5a672d610020d49217082ec42b6209810ae485d446b8994b5845282465cb921fb90f56b82d4165ed8b5ed50a62d776c2161b066d87b1c124e16a769aab42d6114ac0d50b89782d7ae6a168923e78a05416523d330ba7b6a8576c2161b066d87b1c124e16a776c275cd610020d49217082ec42b629e20c39ac20041a9208a50b40834c416621f3105aba1954166e34150b5985aac3d5609ab04d9876cc2f660b850fb9828ac1a5608eb549ab972416260d2d0f5690b843dae0935069a85e342b9a09cd042687f4c12a62420d49ac2294192e53b30f0c960453a11d135fb1a82d5c11ae08a5059b85acc3f5a0b85661c9013414367a910b0d8336d8e11f635cb1a827bd284a0a9ecb1ac229572aa0afd51aa87bbd3eb20d2d71aaaa8d4170a085ed51ac22942db209190f9282295986a0d330432859944e4ab6850f5687ee43d3e96d12747a9294125dcc358f9282294173a0b135b4285acc3d5a1e9f7c6aaf354125e1ef11e86b2b542f8a09654aea8769468e216f30f79827cc2be61df304d9876cc2f661fb3063987dcc2b160a2b063585bac2f160bcb05d98262c105616cb0575af065a4020a3d061e858f56a320879108d82fe41ac6169337aa85a7c191a16cf0400879641a8609810be182ec485c2084d04b08b32c199a75bb05a8884a32bab0a790b6782e75de8ae1854762b7b5487421f730479833cc13661db30bd985a2c1716162b0f25821e57832d201051e858f5b249ded584b0adb54136616f33d50831a555aa084edb6ac7dcc18960b8905d88b0d41642084f05629c35555aa16530b0d8d45b55ab1599675072b56114a7bc1796ac29ec3cf6097b0ff58586c123617eb0523828ed6401bcd5f66a8f43568c2084ef66ac22942aca0d257a6a6335614a22798fa6ac5c4dc9aae755426a9a51bc9ab17135db0b7d5509ab161b21047e3563e4a08a50b8982214125e1fb96d50aed842c360cdb0f638249c2d4eb355606ac349414a615a373aab7d5613c22c1d0bf587fac107617c70b09830142bc64e170eec79d562f3a99210b09830142bc60805050287f6410761feb0edd8291c73527b1ad9aac2295a6ab1de50f62bb613c6ab2665042f68d570aaa9f595502834b42d5ab4a50452b67e412320a8d52aaa7b95c6b208a50fdc82c45aa31a5558b82b8d64fb5d8555c1bc87eb4193db9558452a19543dde0c9f0fd682a3412325a6ef8aac7bbc193e08a50b59b97241a5a1ead063682fbc136e08a5048ca39542bde170d1c29639563e4a0c8d389982194161a28cd0667699562bde170d30266195774aaca54fd2ac5bbdb0b1ba55860082d2418821e290fd3b191394ab0c0105a487c94114a1fff7c8a834cc166617330432859944e4a176b0fb5823ac15d609b30ed985ecc18e61f7306358202c17960d2b05b582ecc13561df35bca8250412620a290f538265c2fae0a37069b85cdc1232df95069687eb4bb6ece44efcafbe55eff20cd6f7cac2294bb6e1fb905c2822b53191b7958452a0a54186ad1e12edb834b5032a091945cab8e54166e1f170b77820fdb0b18b958b898214c18a60a17041bbf4a3c72bc3953ce99f27b872b171376caa36542f261f930f1bbf4a3db2b0b570ad78207da8518d95eaca8595c2bae8f08eacac2d24114a171348cab50a43cda096d0f4e82e1c3f0e1feb0b0d85fac148e0a3b041382e14d3bd919585a485c4c3c8a094532cf60656114a1fff051f878fc3fce0bd70f378287c2bbe093f694a875943eca0ae50f729109c2c326e270fad8336c10ee1feb0b0d87cb42f8e1e473ed48237ba52b08a50fffa5de410ee178565bc60a56114a1fff6f8a828fc3c7e1fe705eb8783c3cde0a1f0aef8567c127ea14541bc834b42b5a16d9046f8f64d1d8a1fb905888780c2e5eb0a5727cb6a84d28e161b05cd8336cbc2e1de56d609cab3be2b08a5048cadc5413ee0a0f0587bdc5720ca1df6db8af6c542ace1f6705f38285c1a2e1f17057387eb4f4dddb158bcebcc5413ba083705cfa3be43e7df315d68aa74541a5ace45432287eb42d5a0a9f065f85bbdb3f2fe44ce8af9be4113eae44d68ac595c16ae15d70f1b82cdc11ae1fad0546b8415a94ae0393f277e45610021fff770a82a041262165705ab8575c17ae08370f1bbf85411ae0a8d059b87eb5e071fe158452830d4bb6e8ca5059b7b85618020b49045287ffda42a09410614828a4132e17d7051b834dc12329105061a9c09c2e6e0d2d0b59822b4152e17857bc474856114a179d0b8987ffd202a09dd04298314c142e0b0f051f8246572ca08a5061a9c09c3e7e0d2d05c2822b4114a0a776c0a87ee5f2c9d81584868323412be5b99480893964114a1fb90488b41e3202b0b49045285c4c3ffef3e50f36825b4141e081f0aef87f7c12328be5061a9c09c107e0d2d0b5987a74170e1f870ff58586c2fd60a47051d8209c7b2669dec5f2f4514133df3e58f92822943ffeb8e549b285c143f4a8de5057b8783c191e8a250efb82465f3ca1e8ec6f2c22950dca09196cf28559c1a2e66ad057387c5df3cb16b30fd6ae323b3cbbee56722b20941a5aab0505a485c4d43ca1e4504a2833bd34b1a1e58452b61642d66b26567846fb96186ad7c54f72ebb9419de9124d772c7c94114a82250442bc894155e0cbf0fdc82c455c4a8568c372c7ffc3c7e1fe70f378287d86120c350f92822943ffe093f41bc834b414da15ad043b8237c110a172f0fdc82c443c06ab814d12ac29565b284a50b0d82e6d09ca165f6d60b6c2309cb0d0d272cb15e371cb1fff04869f27db2ca170545b2b03943c7e1e6f050fb0c24111a9e250b2f70396114a0919054683235d6cac8250696aac15eeca0cef4b827dd96114ad8590b59b1d942fa2d2654c0471d97f6ca0b5f41647ed96114a9011272c87ee59171eb658b4fa40449cb2e304c5b2c7ffc3c1e8a250546877db26cb83650b4b82bdc161e) (ReplayFast.packedGroup 6 0x1e3f040b879bc143e0a530b138249c1a4e1feb0b0d8246c10760a1b0f23989ebb85b1fff049f8225df4a9ac2d8b87b1723985b0c0105a487ffd6b9a090d44168250411620cb10558820a418520a290beb830dc146e0d376f26620b6173a0b130fffa7735d71a8fcd058185c0c110616175fe6c75bc123e0d3f042e8317507ea0c3ec7e6c2d243ffe8655057ea1f342c5208170b8bbc0e30f9b1fff5ee6878fc3cde0a1f7c268d0542e6a16ab04d5876ac136617b3063987dcc13e608731a38a49337b9bd48d0586ace333b9b179d0b898277410a61e170586ae5936b9b179d0b8987ffdfe9a09dd06818214c18a61e17051b828fd0caa0afd70e6a273668e209f30bd9826ac682ab964f0e6f1514173e341504fe85bf43bfa16ab0f55826ac3b5609b30ed985ecc18e60a730fb98282c16960a2b0b398202c3c160c8b0695827cc10e63fb1626687c94114a1fb906468257d3a620adf7f7882a94110a1f2f0ef18244c2f8e0c270ff58246c2fd6163b160e87f64eb3e17cee266c229412321fb928428244de19a89f1056f8778db5621f2ef866c7c94154a0c85044287cbc3bc608ad6b5a82b7bfe9b179d0b8987ffdd71ac94d0eee82c8c2e461f930b8b834dc1a7e1e3f1eb3a19542f8e0c270ff58246c2fd61f5b0edd858ec4e42b94d71a6830d4866acc38f1a6c22943f3e34150b5587aac3b5609b30ed9831cc3f722c1d0fb982d2c19160873364f8fec416be9d310f6fa14e5fde1b94d9a38827cc2f6609ab1a0aace33929b0c0105a487ffd9c9a09410458832c415620829061485f5c186ede4dc32a82bf5dc9b938d41bc8335b9c9b1fff5c26830fc102e1e6f050fa195415faf84d1a0a85aac13561dab04d985ecc18e61f7304f9821cc68e23fb14926c22943ffe1fb95a26a27c411be9c4d6d5885cbb389b62370ef18b074122617c72fcf8309b689b1f250fff822142e5e6237160ea6484c19df84d8fffb4e33709b0c0105a4b52342c821e9104c8858a42c2ed685784282004186a34150b55856ac3b56f03904d987ecc18e6b0c9064682d2c14560c2b043987c8c13ce3fb14e9887a34115a0b15045aa36041099eb8d8fff85f9c3bae15df0fefb5233671bf2250fcf74e3706f2159ec9c6c7c94114a0c3504fe85bf43bfa34150b9b85aac3d5609ab0ad5876ac2d660b8504d9876cc2f661fb30639829cc3ee60a0b05a5828ac2ce6080b0f05834ac13e60c2b0439b32347f6234717746834b43d5ad4694af0ac6d413adee8d8452ada34121a09190fdcaea336d1b08a5048c87ee5751ae70106468275d3a6216d6dd46c7c95251a0885062bab434810e161b0f3d8249d7f1284c8c946c20041a9289f10f468275dca021d9d0eb6822b4e926ff81266e73236114a0a970f0c831b5ef11d48d85a4822942e26a90d0f36825b417ce15d7050787fbc103e1ddf0befa195517ca09fd0b7e877f4682a083f0b5587aac13561dab0b5982e1413661db30bd9831cc14e61f73050582d2c1456167304058782c1a5609f3043982c35661a1fb70f0c831b5461a1e9cd986cfec468e2a50d4e86a8c36170e1f870ff58586c2fd60a47488467436114a09190f4e6b4362f3a0b870fc387fac2c360a470413bd304ee9da50d8f92834b43d5ad4694af087d7d7b220aa56b5a6a4361002d10d0f40827dd144af714e886c2294173a0b134e0682574144616230f118224c122e1637047787c7c14babc0d0bcf822fc2d66ba0d0b3b8786418da178578646e836114a0b850452824643f72d909069687ab4bb6e16df057eb0835b16ab3e0e106cfec4126a0d3571046f036117e1fad612c6703610020d496bfa8320419220a910b488559c182e0901432aa603415ce1f170fd682a35e071980d8f92822942dfa34150efe87c5c3d5616b30ed982e143c160c8b05e5a0b243d5a16670af3bdfd42d863e5d1bf882ae3efeb0d430faa83033afeb08a505ce82c4dc9ea1e5d058185c0c11061fd70eb78247c10ba0c5d41fa831dc3c32173f0b59831b42f0a562f477860fd73bea1d9f0b9f87eb50ab19df58452830d42e7e16b3048c82c34114a16d905c2b9724179e1fb9069687ab4f72e0cdf057ea3bd47f62a1f50be1831acc7fa09b30b058222cbe2da1f58f928269410ca16652b6190e843ee609b313aa832549b3d8ef58f9287acc2b660bb30439826cc3b6617b3063987dcc18d61e0b0645827cc3b563f152f8b8d1c4134a74ad065c82585c94a16590fec87be43de2083b061d82e243fd60c1b0b58832ec13760c793572a2783c9eb0b49045285c4d16ea1e4504a28595c135e15af432a82bf576eafb751a0a85bbc2d5609ab0ed582e142d6609b30bd9831cc3ee609f304398d1c47f6208a5048c9967c3f720d2d0ef2b91a5b542162efdbae4494175dbb75845287adc3c3208a50b7785acce9e58b758452b44d4186a8735713aa29d50caa34150efe85bf42d561eab04d5876ac13661db30bd9831cc16960c6b0f058322c179615eb0b8582b2c11d608731392a25d4153ed2750adb625d7436a08a50b5982c356f4a967572e487ab418da17b7055b87d54100208b5058a83254a73e098106a18234418199675845282584a592e5c90fdc87ab418da17b7055b89e4c191add1105db629d6114a09b7064fb49d62d660c6d72e4789d610021f25045282e750f6a0be50bf287f94102a0c1578aa82bf4193e16b305c2b41d5ff6a09610b9a824643f72b0750af7a99542cca347128fa85bcc6c824534d83ac32348225d075869682cd43e5aa03905f7af425ce01ffb5f2e487ab417de0d490586822d41696174b04d9876cc2de6092b2eda858acfc2663b4c3dac7c94114a8655057e8d0543bfa09fd0b7e85aac3d5609ab0ed5826cc3b6617b30639829cc3ee60a0b05a5828ac2ce6080b0f058322c1a5609f30b85823ac10e6347113928fec5c36a0a9f0b59b97241a5a1ead7234a57842fdeb1b5dec882a95236b0b0d6b5a786d7fd6aa1b5e81c94b241a5afe68ff5ac22942d66ceb55bd28200472e20d48e75ac7c942e0a0aa50442b72d3ad6b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc35045282bbc3f5a0b8566c06f377beda0d2d566e85e9d18d9acdd860082d243e4a1fff4dae831043e221e2904738205c2c2e1e17058bb5a15850a16e76ad6827f42dfa3415044b85aac3d5609ab0ed5831b43d5a09b30ed985ecc18e61da70ef3829cc3ee60a0b05a5828ac2ce6080b0f05834ac13e6087366f08d1c541d99b5d860082d243ffeb95d04a0822c419620ab10614828a43d4e17570beb830dc146e0937069ba041419ae1737063687ab4152e09d7381387c9415fa938d1a0a85e959bc1b95d8f92aa57417be59a575c66a5763e4a1fff70ae8287c1a3e089f173cb5233c2bb1f250fffbabb53cba0c230b1f9895da9199e5d8fffa5fb4187e1e3f0ff3879bc183e08a50fff85b65653a159f100e9d3343ffe093f0fff856b43c060a6d046f821dc3e4a0b115f92984c42b7286555c6287c943ffe969d462e822142e5e8e250527631763e4a08a50fffa2e743d4a1da51a38877a42de61ef304f9877cc13661db30bd9831cc2b161fab0b7585e2c2bd6098b0575a50842c360b9b066d879ec124e8e210ef2bde75a16a172efbcec2d24173a0b130fff87bc5cab2bc1942ceb48042d260c3d0b299bd546a2ecac10b2f62e775a8ab69d2f0b87c94114a0b130b8987ffd233a1fc50f78abc95ce8aef45796aac915c30a1de542ce85a4c2ca60a53052782c9555a9859d86a48250c1ac60c33060e857243de609f30ed985ecc2f16098b216864676169208a50fff85cbd76c2daa10b0d877941a7608bb0492828e41a528cd505276da76114a1fff5d4e65a763e4a08a50fff821942cca27255d4ee3b142e5ebb616d508586c124e5e17685a87793653b1f25045287ffc46de0b8511f88773c2b728655057e827f42dfa34150b5587aac13561dab04d9876cc2f660c73053987dcc14160b4b0515859cc10161e0b0645834ac13e6170b0439a7c742c324427043b8336da8d2161b5db085cbb3e3b1fff558e82444583a08770bf58286da8d21feb0b0d85cbc2e760cdb069d8249c1472564d68c28293b563b0b49045287ffd8a3a08df0ed6821dda8d2172f0ef1aed85b542161b4c908336c124e564d0b09b42d43bca1ec50bbc825e41a52090926c3714763e4a0c39588e8d1c5a8d23fb14e2c97c5d2bc20aa50b61b5ad3623b1fff043b87c94114a1fff0ee7856e50caa0afd0b7e98b342d561eab04d585864122209b30ed985ecc16961ecb06358782c19160bcb0af5827cc2e160acb047589c943ffe0a4f045288a9d183a0b65047295935f7820d270b0d8246c14761e4725af820e3183b0d4905a4822955fda090d400e82c55e5aa15990b62aab54425a1de506348586c19d215c9069d822ec8262176d051c834e43b22a680c00ec7ffca73e165f0f2887f4416a2f7f4d7f6c7ffcee52165f058682c55ba224d9ecbf6c7c959d5a1f25425687c9537da0cef2dc2b523337db1f250452aebb5bdda0c356d7685acc3d5ac3ed0f3b91315a919c3ed8f9282294173a0b1305c2b97b4160617030441834fc10ba0c5d05e7856e507e9e5ed8f92b27b5d3da87b56e22856e4682acde104e77a7b63dbecde140b4727b63e4a179d0b8985e943f4ad48d432a8348c164617230f6f8c254c6bddeedd776b5235894a1f9ed776c7c94137215b90b678229412320a8d0588820bc403a158f5712a491375db0c6d6d76c32fc47aed48cf576c7ffc1a060a170f0f82cfc147e27670f92829dca84a1f25432aafdb5ab5a09fd0b7e8d0543e7e89cd0b5587aac13561dab0f56826cc3b6617b3063982b7c14e61f73050582d2c1456167304058782c1a5609f30439b378541dbd4691fd882a94190a91b4dfb6ec1e4173ddf6d845285e742e261fff7a56bc9b413ba15dd06818214c18a61e17051b8787c167e0a3f7056829dc3c32d36d05cf834443e4a5425639274db610020d490f92822941626d5ad1dc987cfc122216b30fdcbe594121a0c8d04af9e6950caafd295df082bf42dfa34150b5587aac135615ab0ed5826cc3b6617b30fd9831cc14560c6b0f058322c2bd609f30b85830ac10e617cf06a185f0c18721e830b4985894525a16b9179483344130217590ae482d043f62fd590f4682b7df2123a2f2f587c9b6114a1fff66368775c2c1e1fef0aef85f7dd71ae0ad04dc87edca5921d85785c731b768da8c6d8afb82a3d5859b46d860082d24114a1fff5fd68250410520c290bab85f5c126e0d37705682a5c3c32906d066bb90959871906d845285cdc772616b36646826e53191bfad845287ffd2b5a163f0f1f8205c3cde0c1f050fb82b410ee161911b785e1412221fb96984a4eb416ca08e54d84bef0412921e490b0d8cd9dc9b193ad860082d24489e24cf1ebb8586c12921e4905cdb31856b5a176905f8aa784a7f1b5adfc6c82d23ab5ba0ad0f92656b618020b49045282465c35a16410f4882644162e171748d682224112e23f11dc985acdae0991addc568769bc35b08a50fdcbbab417ca15af048f87c7c113eeb04f756c7c95ed5acead8b8f95f05a919f6ad85a485c4d755a1e4504a2875bc11de0cef32cfbe953755b201d045285e742e2682ad06118348c2e460d3f681c85acda4ca6e5f5c56879db055b1f256a46856e418ca17a50fe78229447ae16b379f87d2b63e4a1fff0f8887a9c2f4e1fe7050ba12b61a2e5a716a466e2b63e4a1fff70568239c2eae15f70ff78307c3c3e171f2be0b5fd3c15b201d4056682b63b721dfd432a602b63e4a08a50fffad4b4137215b953968219c2b2e1ef70b078243c3e1e168f6e6469cb62f9e08a50fffbacb43bae15df048cbc2e3d65b1fff05e78773c3f2e1e670452a0cb42b5e089f054f85acd0591832d85a4822942e26fa550b59bd4b43c8a09450677abd63ea5b082f7ae46d4b6173a0b130fffab0b5125aa92d068182c0c2e0608830b0b830dd7f99a92dc32a82bf5e259892d85efbae33e25b0c0105a487ffd5c5a09410458832c415620829061485f5c146e0d3777266b8b63ffe962d051f87cfc114a16b36616658b6114a17130fffb70b5985a09e50b59832cc3e66) (ReplayFast.packedGroup 2 0x9670eb38795c2dee16af0f57829bc2cde096f0ab785dbc3edee2dd0ed782bbc2d6608a5496e82bf4682a0b850b5587aac3b5609b30ed9831cc3ee6178b043982464114ae5c90fdc834b43d5a0c6d043785adc7f628add0400bcb5595ba0a2f0f78857e485c20bb17f488260395bb98b5045262b763e4a08850517be6843b1d92ddcad0b9723c5bb)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd190fd38265c19ee1e0f05878323c49dad48cfdeec35243e4a1fff71ee824c43d9209a70f4b82f5c106e1e372660b5233c7bb0d49045282c4c3ffebcdd0fc283114148a) (ReplayFast.packedGroup 0 0xf9287ffdf7ba))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 1 (by decide)), ⟨(sz.holeEC 2 (by decide)), (sz.holeEC 7 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 9 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 14 (by decide))⟩⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scStep1C 1 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 6 1 (by decide)), (sz.scIncC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scPropC 9 2 (by decide)), (sz.scIncC 9 3 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 11 4 (by decide)), (sz.scPropC 12 3 (by decide))⟩, ⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 14 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b87 : f 87 = false) (b90 : f 90 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 79, 85, 90, 113, 120, 145, 169, 174, 181, 206] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| neg 84 ||| pos 87 ||| neg 90 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 16 : Nat) ||| 2 ^ 44 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 174 ||| 2 ^ 181 ||| 2 ^ 206).testBit k = false
      have h16 : (2 ^ 16 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h16, h44, h79, h85, h90, h113, h120, h145, h169, h174, h181, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b39 b42 b45 b56 b60 b72 b84 b87 b90 b103

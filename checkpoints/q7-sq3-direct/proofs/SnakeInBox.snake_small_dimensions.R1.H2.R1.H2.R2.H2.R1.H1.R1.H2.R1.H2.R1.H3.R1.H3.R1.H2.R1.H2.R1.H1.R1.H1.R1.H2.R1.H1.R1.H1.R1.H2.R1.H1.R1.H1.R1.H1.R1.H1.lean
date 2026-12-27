import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 22541129293831) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 1155085)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 114910844559501) (leaf 114910844559497)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))) (.fork (.fork (leaf 18143619768341) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))))) (.fork (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251)))) (.fork (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 15944730714125) (leaf 33537051025429)))) (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))))) (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))))) (.fork (.fork (.fork (leaf 103915460010125) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 135802505322675)) (.fork (leaf 100617327796375) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))) (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))))) (.fork (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55530236715013) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871))) (.fork (leaf 47834057990151) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 1679437) (leaf 51132458639373))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)) (.fork (leaf 114912724033677) (.fork (leaf 130306155323533) (leaf 121509793800333)))) (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843418185) (leaf 62127843418129)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020455122562727954))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327403610133) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)) (.fork (leaf 134705007239381) (.fork (leaf 134705007206597) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65426915254295) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))) (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)) (.fork (leaf 103972048137830297449857048) (.fork (leaf 123709622509781) (leaf 119311441764553))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 119311441666201) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 139103322218653) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825364418639))) (.fork (leaf 52232641437727) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758)))) (.fork (.fork (leaf 123710025212113) (leaf 141302345490653)) (.fork (leaf 141302345474257) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 7718363235)))))) (.fork (.fork (.fork (.fork (leaf 6913024067) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)))))) (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463)))) (.fork (.fork (leaf 149311710749391465442230478) (.fork (leaf 149311194236051052899713198) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926084186217) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))) (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306045013)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 141304358985975) (.fork (leaf 141304358985951) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4260143) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4243797) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613)))) (.fork (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615))) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4407727) (leaf 4456879)) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4407763)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))))) (.fork (.fork (.fork (leaf 4424157) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424165) (.fork (leaf 4407783) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))))) (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 117657945423896) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))) (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934)))))) (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x53447ff993e909820e7e03af03c780f308f36079de3f7848fa14d11ffe64ef4230012581cee0ebb03b823b980eed8fde0a688fff3259214681d1c0748076781e400f9207ca07cf81f410fa40fa603ea81f58c98407cc656181f610cf009ef236b81300c98c8a8719d7a2cd8c98e64c842cf01f39a14ae2ad436a037dc0e00073026790f7fb13d077e82bc52b5b26217351c9542cd86eb933aa158e64b74301192e1b0d604c02ec801f39167c0b5772555c110efd07d845af019e0b4fab75ca3170534722b22cd8c95a873ec8690401424823ffcc93a8826049f03a5c1d4c875503ab01d60b97ce49f31d6074e85af0180875b410050920853447ff99215082c093b073b03b580ee28ee707771921d158e0b5e05af81de50eb88674028a027bc0c0578761db48c06675f053447ff99184c8fe862231fb87f9829a23ffcc8e80fef03ef027bcc75861cc43f4a180816b63fda0a68e40d323498eb40a6890fe315621fb11e1c8b5e30e38ffe82d802d7cc8c607ea03f60442ee6ed2b0c1ffd90061ffe0c0f03f001ff00ff0853444f798731c7580fd645af47ae82e6a19451ffe63ff321c22eec0bbc0c0f065b819700eac077403f001ff0175c05da03fc390680f0a897f029a38eb01fac857e043f827bcc39886022e7aa1466d4a590d91e5f8ea60a68e432479301e7b1d2c10051ffe6426420b03b580ee28ee70777190680eb8e3ac2e088eda87ff990641fde07f903ef03ef8c8340f0771d603ffcb540887f0fd30907c7d704017207a10501d2e07582e5f39041180c5c110e9d63f61cf50534720623f1f1fbc14d10b9ae40145df018881fee09ef30e6230180fd8dc11c80110fec55963f61e1d053447ff811001cec073e03a921d501d5e09efc559053447ff98fad1d2e0ed6079303ee80fbc87e007e3827bf11ed8e910a8a63a631f0a3b9c0a6889ef30e621808a58e1de60920853471ec224f80eaa07562e5f227bc61378e3a0a688fff31d498f3c1fde07f804f79873167df8e3a0a68e3c94607827bcc3988602b4ff053471e218f150fcb8ecec7858eca0a688fafc767053442e6a1945158e5a7d58ba21b410da20e5e31d521898189c0ff71f1c827bf0e6427bf151414d1c75a07ea03f6027bf102449540a6889efc44710fec545053443fa027bf15a414d113df8e0e21fc05cc432838e0cc73a060831ce61cc83fa62b487ff98e5d0ee2e3930301077987ff98e490ff0c7ae433c638487ff98e39c7088678c705053447ff98e181d4c0ff6433a12b0c0a29773a0c040eb6c3910646c7010f37a6a907fa07df62bf82e6a19451ffe630445dd8303c196e065c03ab01dd00bb4065803fc385dcc3988bfb30fa98db4180c3f5a0a688ac70513012410c000bfe0b15a35d91aee86bc46bd235ed0cf40cf7067d033ec19fc04c002bf01a200d4406a6035a8361c0d2206b4036301a380d9806a10359019f84e76631b07efb34f18f5e632c436a036dc1b7e06ea071d02e5d172c85b9049fa2598c65a0f7a431a8327d1cbc8731436881b580da0070a070f0c5d07c6c1031445d227d8226c30dab58c100108028da7038701cc062e80c9f42b6218a40c6a055607bd220bd338e0425040ba8579d6e58c60193c86410f8d0e5e439821cc50da206d4036b01b400db8071906df838e81c3c317405cb22b5d206285c01f3e813e824e249720b9ae2b4317a22ef80eb20eef07fb8cf2dc3988e5e436881b40c5ea8ac718ba5a7d860307ec8200a12411ffe62c4420b0119408cc08ce049d01dc51dce0410024d1873117f60c06076d215f809800765716c21b500e0007301c36a79f143480c7e65630e36071d01cd0172cd2ca472f21b440de40dfe038b18b1d0c821c04428721435157c0a5e136f0b8752ba031f8286c3ffcc5740fef07df18731180c053447ff81fa5144d6c9a0802e2ac420a172f9180c1601c55f0fff03a883b7c1fcc87f6c55907552d93074e98ab59c6b15121d401dbc0f2e07dd03eec1fce07f530e62301aee8c1001c5188816073d83ae81e3e079203cd03ce8bae00f2770e638a440ef4853443010289af7a42d7cb4fa8602079fa19e30e5c17310ca0e24d45d303118188e0eae03ba83eb80fc8626907ebb2b0c0ffc8678313c81e1912fe057a999d45841a6882bd8c4d48b3602cf01fc109804775284fb429514fc06d403980b0007c7416b2511c14d1158e625203ff219d034d25a7d421905dbc4e520c8f46c721b290cf40cfe033c81a301a2e62552e088786a85681fc10afd76420cf00b5e2d3ea130069a2dc6e0800e23d420403a3c1d2c0ea730e6230180e9ae23e433c02d78b4fa84c0166eb71b8301075a82e6219410c106232476703e581f2e61cc460301f350c05761ec4448ac731129888d080085cc42a481528152c0a97040381018180d879a0800840a060361cc82002247dc408840a0230811880ed4076c70e6388481d6e8b5f2d3ea18080ef08678b83d05344513018082c56877846bb219e016bc067a2d3ea1a2008640486425ae12a829a387f50a920fb66eb203f390ce9789ec3dae1f803ed156550b58442ec3e85bce02605431aa1a962bb0f9219e1394587c116bc9ca2b4faa7285889518bb0e621f69c3ce07e6433c02d7ae10d872429a414d10fb4e1e230e487e68323019e00a6884c030ea03bfd144c043a2fae2502d1b2c867a06ab015e82b2c14d10a3261cf2fae229eb0e6c14d114ec0af664c361c4c37f05192841078d8513e1c683ecd434833a5ddc829a219d2faec100509208826049f039fae74410050920853447ff984a50ce406740537014e414ee0a7a0a05a36591b2e86cc4366a19e819ee0cfa067d81a000d100d2f069d835580d5c06be069f019f00d780d3a30c1a105808c0093b073b01d780ee28774077781de509806191459b02d786bdd73bec2b20eda6d3a210c874de1634026f226f91d8eac4a03b2a1d89a6ee04fab6c361584563929e06bdc8b3630ae21300c2e4077803ad01f641fdd50d20ca28cb7032e01d501dcd4fd2c2e0b39681f1065170b51859d0cb40cb603bb53f483b503e5c1f774f560800891f70aca118408c40ede30af2241c0af51c9e1d6e9616090d0fff03a901dc00af54c421ffe614803fc01fe80ea4077003cc01f441f7c0fe603f4a3fd9ba14e149459b5d0fa8b9db2682600bd9cc2788e8f074b01d400ea80eaf03ad247ec0e9a8b5eb84105cd709b22eec1dcc0fd66dad0ffbb098984cd16af73beb6a487e5b9e10ece03b503b780eec077843b622d780afd12ae0800891f429a23ffcc20484090230012541d9c076a076f01dc11dcc07760260184500ed8857e2e0897ecd144c3ade0a688ac725618d7b90ef0df5c459b019e0143e4f87453f028980a200eb743b223b1991a2422387570401424823ffcc17a841602320119408cc08ce049d024ec1cec075e03b8a1dd01dde04c03064b2b0c675e8779459b019e0c1b2075c6961214640dc886e546e7a1b441b4c0daf06ff038f80e28073203b2a1735434841d70bc3053442cf01db9144c60d142bc07314399922120b9ad9c6436a01c541c5e0720039814b1e2a3c3b69b822075c706181de516bd83060a688514bebb05346d3ea10c8144d7d7e0b9a865147ff9820117740bbb065b819700ea80f3605d7017680ff084c0305203f590afc5fb3450f85dbc1ff68b5e029a22898bec41e16158e4ac319d7a3fed166c06782d3f014d1c12e8a26021d17ecd0af0ec8a0f0ae0812fd9a14d10c3c051007bd382190da206d003740b208652cbdb906e721b580e4d820e0c3c0e47072f018180c6a327e0af1333a0920865147ff981010b640b6605b381d401e5c0fbb07f321fd80980604465618cebd1fdc8b36033c017251c6e871c471d238ed0da20da6036a01b580da00716071f01c500dcc06e0302b98130c0ac8f0642bc0b208b5b4ef8e145c1f12c0980f0642bd0b208091c891e6d6d05e3d809409f61e9f05cd42cf03f6d576ac4be02f0a319c17ac16260fd0ddde6de717772e7dc14d11ffe5ff12fd9a287cc068879203cc375c01e4edc110513077a829a380050980602b474b0cbf40e9adc110513073cb004173bd95865d5a459b180910af57a46092085344328b804114760a3e07d781f650cf00a26028803bf90f808f6f700a0b20a21c5234c1f3c8b37057b4464829a350d10cf060095fff2cf2dbfac397a0af37aee158e176f2e961800d1f5f761e0a688a26badf053447ff81fe80ea407d107df142e1158e0a27029a23ffc1fecdff342d8c7c2ad50375d2ebdc15e081f05fb9450f97ef0bb0084c002bf17ef595865d5a459b17a44bfc48fafbd775434433c014d10b9a86516fe9222dca0c68c4e05d782ed89eda86d1051301b4059043c3a0a68dfce051303c3af5dc17350ca2ad8e16cd16ba5999c8a7e027d031380c500baf05db13db50da20f8f4379037fa3db4b66ae1e43ffc0f30dd70bf690fff2fae32b0cbeba879842bf0f2787ff97e94bf308eba078f81e480f308f362eb803c9dbe82dc110323177703bd410011ffe080e074783a580ea487542fa0a191895865ddc2648b704439e57e4d0ed40f9703f117d76fa0c3ffcbf188b362eb1b79a1beba8b570ee10fff2fc023b380ee08ee603bb17bc195865e686d3ea21fcb84e3ade0b9a865147ff97d74beb8860903050305c0cb80bae02ed01fe11ff684c02fb337db108643b8303c2b028964157d080f0a85190e19227d8be881ea61facdf6103c2a146410ff6a520af255a402bc8ef1ee0e4191af3357b4cbde05f57426081cfaec1c3ffcbe828e8f078f83e581f2e07d147d781f65bac684c02f79219e0166c5f43428c8cee913ec0f4742bd404a877f210e9dc1c3ffcbe7a07fa03a95eb6826017cb90a920e9603c901f941f9cdd636f79219e0166c057a202501e9513ed51760b9a86516f8c231381d5e0f3b07e382ebc176c0ffe6eb1a19e0166c3ffe421916f200fd8df19428c8b209204d3db677063c3a0800df0e4407810200eb4c0f86eb1a19e0166c44ab672d040042e637be50a940a96054b81750100e040603f3219e0bdfc8b3602d802d7867343bfebdf607da58895b268563815eaf4dd7bd896f63be4bde50ac72f7923cfd5e157616b9e08b36bac70400448fa3ffc0812040a024a83aec1d9c076a03b821dd80ef0dd634260019e0166c5ede6255bc9d96cd170f1158e4ac4421911c9d0b3c0edb600521b503c1133e608008fff02bc103e0bd908409075d83b380ee084c002bf5e83af6321306ec1c3ffcbd748f1f07cb03e5c0fa28faf2eb1a15f8166c07cd539c5c86af5c21302f5743ffc0ff4079803ef03ef8a1708ff66eb1a2b1c67df75c60afc4b7b2f549758d63801f6a080085cc459b17a550a92054a054b02a5c1f8e0807020301f990fb486782918a14641dfe843a18dea307e07a550d10cf05e9047db29ce2e32d7a1cbd1a3be3a9ad0f0e599032a28398a06c14928d391af42b7a103f65535908753ada0800891f429a2102808c2046203b501dd80ed887786e67a19e06640bc5e059b11c9d0d80843a0243233dc9a54853806a314af50a3006290cf38ec6832313228080085cc47ff978a50a92054a054b02a5c1dac0f9607dd01f790fc00fc704038101809805e3645639792d0af048f012f9a3bfd166c48f423ccd231af1ba2cd80b4426be477fb26d4312a48f416410985193500a87045fa15e8088a1fff4308830d80f4898391ebd057a4be707da42bf178a962e88c3606d3a3d792d2a06d4166a0400834874296348769d295865e2147ff83b5c1f7c87e207db37772ec5d78751dbe07f42eee5dde87ff978590ee28774076d37044a9321d721ffe5e1107eb01fa5bbb924e21ffe5e0a641c977a50f0a87f845afdbad8328377c8675a5dfa6efe23f7d0b505bad539d976f42278372e2e738e189a02577708f31779e1ffe07f803fd01f440fdcdddc0783a2d5aef043ffc166c5a992ef501fe00ff45de02eee0f07adccdbadaef322d5cb74573c21ffe07fa03e883c1d0c0405ae2d3ea10ca88f41fd8bb1c1fa20a688fff048381450bb9e8750079703eec1fcc8fe703fb01fa116af571624aa040042e623ffcbb8084c2078f81e480f308f3b0793a18080afc47926ec8590887ff976a40ea552660b988650434621a350d1c9702433d033dc19f40d2f06c701b180d7804de6ed521738179c0c8f43340c7a8b8705cc8301152651d1e0e96075781d3581f0857802601766d0a8a0b572d3eb46b2852d766416af69f662e88c3606d3a1d090da804fa039a0400816af33320b5044adb4fb0750076f03e7eebf415240e980ed703f2dd8287cb16f383ecc2b1c16bd6c9a1e4d4d52a8f68b5f0f014aa516cd5b5087ff83b7cb7643f9a1ffe077103e883fd91e0e851902d8d187829a2289867df6c9a166d6c9a158f2dae0b9adcf5433c02d78bac88bbe19e5a3c39b4fa8e5e48132757ae7e5bce87ff97541158e5d522eaeacebc3b8c3ffcbab4b3af0ee10fff29aa0cebc0ff007fa03e883ef81fcd42e21ffe33af0ea50fff2ea0239d80e7c0e8f074b01d400ea48754075781d350eb4c0f8433c02d780af170820802849047ff9741ca6a85cef6e98210581276077143ba01de516bc5a7d5999821fc3ae43ffcba568fbe43f101f96e7ec19451ffe5d23465b81fe11ff68b5e1999dbad87ff974701fdc0ff643ec950d16678cace0ca28fff2e87a19680ff4867805af169f566780f0e428c89d5da43acf2e1ffe5cfb2de701f4466780fff2e7c21464783c3ffc08c00ece076f01dc11dcc077603b621de116bd288e1f9c8b5ea8f70fff07f336f387f743ffcb9e80ff65959d43487ff96c99b6500b5e1e0f547bab8b0fff03f4a3ed81fac07e8076d01fb2e6ac1d5ae5f436590d9886ce433d033e819fc06880697819f01a3ccbde0a68b3af07db03f580fd0079403a6827bcab2a8b362e6821f48675e1f3221fd733a6bdc1db26bdc076c03f501d34b984853445a7068ed0b58542b433a0145241cc14d12964542b433a49dc8200a12411ffe0827020a01100110e0444024f039dc0e900ea643aa81d600eb25cab459b0cebc16ae1d3a0a6889ef2e4aa15e00af4074e6d2c37281b6a68534451351fe829a23ad90ce80a270260021fc66840e7a641c83a7da36f26a65b345c1c6561814d12e565c89453b8502d1b2c867a06978355a98853ad50a688a6fa51f5c81426005cac99d844671dfd05346d1334fd00cf02d8e2e3ca44d8144cef8209804cce1819814d1a094dc684b4a25ab50a201615077d218d4a4ea2793436a042e90bc441fe2e564d161daf53788200a14d10b9a854c02a6815380e980ed707cb83eec0fca05d805db92f49a876067802600b6382e565ac003c0214649fec89f6027d01e951ebed2d34b0a814400f8487b96e20a22dc95b2525b0fb92793431a811c80da80715162f5c3443a601da81dae07e203f283ed916af51eeb8388460073b83b381dbc0ee603bb01db116ae5a7d6e0fb70880ef0857e0260112b472548b3e1db7067802bf01302255c21fc75bc1464a1041d920920db8a197516fd51274093b03ba03bbc1db4dc0f03ae22d7c10ff69f60980057e2e0522d78b71e1de60a68da7d4219028989a2c3b5e03b125abc0ec0dbff2a4c8779833c14b1c2db60765452f015210a4c0ec7566012a29d37c14d10b9a86516de0219e0b7ba860903050305c196e065c03ab03f5916bc5bad4260015f8b7be5afc427d03d99144d6e620a688a26b72f0490429a36f45127c075903a736e8116bc5a7d42190289861374836b79a87f603f422d7aae2d6f0cb53254de6d5121fb162e886d04368839787c747142166c0b5e03e6dbaeaddc01d381fac07ec03f403f69ab8adb8f93b95b8e6dcc96e80b76087f403fb03c1916bf5716b75a8b36b60d04c0b61905cd6d4c96e8d175c05da03c2a25fc10fe057e2d425a95aa6f369f510fe3c3a0920893e03ab01d641cf48b5f043fda74aca50534939dcd1682190c5d11b4e86d4268b0ed781ecc96af5c150b36b6110eb607f701f64098150c20a688672033a014e414ee140b46cb21b310d9a867a067d033ec1a5e0d3b035e034e8b6ea0779075b03f6916af6d4a0920db5f449d81dd01dde0eda45af169f5086404c0296393458137c84de5d3781d890ecad377186d83b1d14bc3a880ec15b5a03a716d49166c333d2965049045af16d49127c075603ac969f56137483ab5325a9ba877053447ff81fe00ff40ea603b801dc40f3207d107df03f98b62a0ff66d92a29dc28168d964366219e819f40d2f06ab01af0b65adb2e456396cc10864333d5d3782cd8588f4626b5408b36667b0fffb6530fff0783a1464b65053100fd30ac702d89483ad3ec3ffca170db200783a16c6d86c14d122785b1642190289867de520d459b0d03c6e5d382216b76ab20a688646033a142b1b2940fff0783a16b810ff6ab2b60cb5ee2d84016b2a18414d10a296bfeb6025b000787acacd16bf50aa5dbe52ca9586f2de0c928b4e0f1d9a3b829a219e0206286d4051309cec1b4e3be71daf03d990f529839436f21b440df007c6452f0279909a92f02092086516d6a216c816cc07f62ae2b2b0c1fdc867802e4a38e90da8172b1df0214d1144c0510078323ddd20441f120b9a86516d5122b1c95862edf6d5a36afcb44c867827c3a1898189c062805d782ed8195e44950787244d82c02ec8a09208651451d828f81f5e07d9433c129e41f3c859e221f8efe829a36a950fb2867819dd05cac1dfc8a2676450fff03fc01fe80fa20fe6285c22b1ed50568997ffc0678a13f55c56d3e87ec87ff81fe00ff40fe62d3a07e983fa01fdaae2c3ffc0fa287d407d7d8f683c2b1eb482da304e432316a350da85a878137061e037301c380e4a091e6d42848e86df81ba8bcc4181623ac287cb5000785428b07c6aa4c83fed145c1f1a0ca28fff2d3a232d80eb20eef03fd215f80980fffa1ffe58722d32a14681d1c0748076783c780f9207d0426012f180fb086781bae5a5582e623ffcb4b08ba605d383ab80eb00eee07d701fe509804bc62a4d87fe82e6219410c116952a596cab60a688fff2ce4219c80ce80a6e029c829dc0a780a7a0a05a36591b2e86cc4366a19e819ee0cfa067d81a001a5e0d3b035701af81a7c067c035e034e8b4668e8f03a481da0b1ec1f46b39cd9fb2d0a168ad1cfc0f3f42600bc2966d41300b436162b25db168901d6c0778a8695a21473b8782284fc10050920d3a544438c26cabea22fe080085cc42a502a5c1d2e07e642bcb11e8230039d80ebc0ed603bca13002c565a084517014600a323a710eb958784b6d8da1c4e76076244df2137974de076569bb83b1d14bc17a60ec10546054396754b3e08460073b03b58b0f0962b1b43813e83b1410010b98d9e542a502a58152e074a074b81da4100e04068f350401424836779110e0444075b357d445d427d8b3b455956255877882002247d088204420b8787408200217310984098717b3a188009c85ca61ffe0752075301dc00ee20798b15f58e6087f59c28328a38e80e683765217b0401424823ffcb32e8440044381110093c0e77073f03a5c1d4c881f2cd72287cb3600e7a428b0746aa4c8c26c75b414d1b3508a26045db57d4a9323ada1cf4897f045dacd080dbc8dbf437021b440da806d6038501b980e1c0e3b048f22e5d935154661ffe58f32cc881dc00ee20798b161040142483646908c004640232823381274075e076b0103408200499024d02b68098005346ca901de50cf0597a450f8289ac3c54b1c655ad8784b8685b6cabea06d406db836ec0df40e3a039a042f5172c85cd4328a22fd117c844d422aa15e4a58c273b02dc032e90a640b7f066f81521139e09e6426a12f0117f61285456ba39790bf806d103850ac6829a365250a8a1002473321b440dc85213428a5499829a2289c0c0405791975017310ca0d49903ae2245d0dc886e54373241710da20da6036a01b700e320e3e073301c501b7e0706071d042f5117c85b4022ab2a28b006388346bfa19e8b23649b503b7295e8170ea57002a42333c0baa98c1051f8e2a832b414583b2c14d1b1ec04c02c83b642d0c040a2717b3a34bd0d32867a067d036580d8205793c1b0f3f433c0bc2a831c2cf83cad63f1b1fc10384d5581b501b4e0e1703870de1193cc4009345cc9e6a988d8f8433c12f0c3bc5427d978679021d9c0f1f07cb55c587ff839d81d1e07524260163ad0cf04bb70eb5509f42bc903e10c042cdd0eb504f502a302a38150e58e0427d2d348200a12410a68d8b64230012701274075e076b0103408200499024d16301144e0602027d027d80ec48760456d1562c8aa486e44372a1b990da20da6036a01b701b6c0dbfb16f07795956b57d40da80db706dd813e813ec0ada0226925cac40962cd09f45e4a1ffe58ae075301f440fbd595608028490429a3622d110e0444024f03a5c970e04fa04fb022e91d0c874146dfa1b81abea0611036a01b581d6c86e6071d8289c0c040b976ac5816d01cf4891e42bc94b18a9d684c902390744820021731ab8a854a054b02a5c1f2c08070203015e6918c10011ffe04090205039dc1d9c077065e18d88c3bc412411ffe093a03b8b15492e361de61ffe05782c37215f83b8c14d1aff409efb0d50fffb0d10fff2c33a15f83e8414d11ffe57fc02bf03fbc0ea40ea603b801e600fa207de07fb219d0b0060a272c1ca18084e701c97199032a281afe86c04360a19e819ee0cfa034b034fc0d8a0d0f034a035181abc069923ee0671cb0800c367b4105344328214d40c320656532ea16d5e7443ffc0f78d4990783a25f8145e0602199032a28a23cae2706bfa1b050cf40cfa034b01a900d320c3603d92f5e01ffe09da1ed021f15204486d4037507f750920865047ff819480a5c895b0239024fd123c86e44372a1b441b4c06d0036c160280f508c2f73fd0401444b81171114e082f44cf81558212436590d98867a067d035fc0d781a3d66410fff02bf07f987ff81918afec857e1d4d0fff2bf9a15f83e8c15f81ffe0fef03fc81d480ee0079803e801f7867de0fff022b02be821fc572d0783a25f8906004906b9d95e2c5c4486d4038315f0128168d96436621b350d9c867a067d033ec19fc0d3b035e034e81a3c162b12ae024fd12b61062461b019451ffe07b24270014c498aa579e0f510fff2bdd81ef162aad21c0f8b0490429a23ffc13f605102bcda295c0a90d7ab0b1589570127e87c5447b07be1a9b4123a0ca28fff06bb21af10cf40cfa069d81a709c7e0c3603d421ec90a50186a5a1aa336d48355e6117f657512c570490429a32a946640a55c0361224fd19f6095b0354041890a42578614f706ea46eba1b501b5e0720a143040142482b8890da80dbf2bb922fec4e78a55c071f21c85127e86d106d781b901b5c091e4247211e809612bbe123e849042e6219411ffe57510b158cc81a23ca55c06bfa1b010d84893f433d033dc19f6095b06cb01aa81abc0d9f0693012e90c3204a2032b2307c6ee84ac25b59819890bcc2a9e0ca08fff06bb21af10cf40cfa069d81a700d984e3f03d4218640cacd73f429401858186c34350f650490465d87cac96f224fe1ffe054005430ca65a24848e2439aa2479091c86d406d78369c1bae52c40f8b05346963028984e76571e47ff82a3c14fe054202a30cfb567fe06ea436a1460c3e2c3ffcacd6517c45fd858ad0c000bfe06bb235dd0d788d7a433d033dc19f40cfb068701a201a3e0d3b035101a980d5206ae035a8361c1b3c0691035a01b180d1c069c036601a840d64113c2b7aa27d809f407a843d921846a1e43ffcad2e85400543033b865328e664733a1cd10da20da6036a037e81c4e0718072f037fc1bee07122b5ea27ec0f8a8c36048fa14d10ca08fff027015b240f50861125f4331540a6a092f430c8cc1c095c10a2432b2122511b685b505830662ab5f816040c6a064e4a90213400aaa050842c4a11d02de419040c6a193a1ffe07bc427e129ed0f8a8c362b5881fb9168c8641046b929f0286c1001123e8534432831ec015fe569d429a95a810ca4063c2252212b8214485be02c922358f62c19410cac8c5f3427091f429a229ed91dc052109e68486ab4721b791b7e86d1036a038f81ccc1e7c55e1386d87ff959f40f78ce3f03e2a1ea1acfe86d403750377c0e0c07342417a2978693015223cf8c7b970db0fff03e2acb2d0da806ea0383030d81ffe04e003d92297824c43a87422e228fc0a4c04450b8787a887ff819c828168d964366219e819f40d2f035e058ac6d0e4bc05d37826f90f64b0d203e2a1ef15f240a5e1d43a14983d4414d11ffe56332b10a19c80ce8140b47fb236590d98867a067d034bc0cf806bc0b15959010a320a2e028c0e9c4783c3ffc655ad5ec2afa81b500dd433ed2b1a03c1d6d0e07b2427d179887ffd5f6829a23ffc143e0a260513814401e0e8ff643e2a1ef1abd8097e246e04089653206d403751536e3e0c3ffcabfa0f076b0c03fd90c0447db241c9210c3f743ffc67dc55ec2afa95808907c08bf445f215e4a58c273b28b2a2fec7bca870c470f21b440dac0e3e073301cc46532af261ffe09f6027d01ea1a8b01eca1ffe090704bf157881fec85192af6120c2af841b791b7e86d1036a0399a85cccce89146329925bb979183682369d1b5c86d1036a036bc0e180e5e039a01c8641c410050a688fff0323018089068332046bfa1b010cf40cf7069b81a78186c3d801ed0213807afa07b257138f6b40a6a08bf445f2229c088a082f4b878cfa43d4414d1ab2a87e86acd015f8a8728e37471d238ed0da206d4036b01b401c7c06e6038701b80ab3a04c02ad183fb9144e55a707832f604123c848e4bc7a13e8186c1ec6098055a32a4c8feea963273b833c0cab54e780a87045faf79445f414d10ce828441fdd057e2a1ca38dd0da206d062e904904328b53791476051e051f024dc0cb207cd42bcd587830d0dc3c4e764ef8a885053447ff955710ce406740537014e414ee0a7a0a05a1f651b2c8d97436621b350cf40cf7067d033ec0d100d2f069d81ad41a7c067c035e034e82c5604c002bf0c238a41c32ad436a0c42d0e0c054844fb013e81e8e87ae42c10cb642d3414d1aa288602051391f601dfc897f02bf021fcaaa285160f8145cc2aa222768080287c06a8c21b501b760dbf045f2115508f8085b6fbb07ae5990235fd0d80867a067b834dc0d3c04e02a9803dbd6cb40dbf045f222fd114e126946d301b9408e4247a0f80d518436a036fc1c6c08be4453954981e8e8611a5a11839436821b490da20da6037201c301c2c091e4247223ec170e2e1a4587976386d381b980e001e8f711b053443eca19e0a9e08a260260015f8a58c273b184714838655a86d403830152113ec04fa07a3a1eb90c223b5e68c7858ad0c000d76435e219e819f40d1f069d81a980d5206ae06cf01a380d9950f21dfc897f028c815f88b98ceea0800ba34668b21b010d828cf7067d035780d0206991b59821d9109e26eaa87654c442bf54d698aaa1b911b9e8c7e0320521682601531c0a68d4ce450f8289c6cac8678a86954c903c0b51f491e85355a86904c02a5f2180822168678a6ab05346a4c3527c144c04c02a5c0da98a97647d8a8690646033c0dd42825c18082216962b4300019e01aec86bc433d033e81a3e0d3b035301aa40d5c0d9e034701b30227837502825227d809f407a643d821846a21c14d1144c04c02a4d219e2255d50d10c051f620980548f69ff12f0ca848867822580c0cca6b1427e0f02d47d07ed219e00a32504b44fb013e80f4c87b0552aa10c8590496b745fd815e46cb236be74690646030149dc8200a17351ffe054c02a683e5c1f760fbe440f03ed9a876546903c0225fc55a84ad7443f82a389a6c14d1144c2ad40260151890c8c541798cd5434433c151701ebe84fa2a1ed04aaa1e9412d13ec07a543089514d2278d18f63dd868eaa288dc46a21458ad0c000d76435e219e819f40d1f069d81a980d5206ae06cf01a380d980579a8790534432831ec8281051ea67950a2e0f8552c90a690534433a53f48248219450b640b668f4f1a1e0d790ffe07e703feea14c18081ffc0fce07fd83f6916af50961fb4910b682104c0029a3505113de53f4029a215f8a8368a1f02880727910fe2a6c20074c3faa0c95006252cc5d11b4e86d4039a0400a852c3f6921fc53f42a05210c82216405a429a228989320727a0a68910b1c952f271143e0a2602880727954d903a20afc400e29fcac5d11b4e86d4039a040093c9c40e10da80da7038701c825dfc14d10ce40a6e029c829dc28168d9646cba1b310d9a867a067b833e819f606800697834ec1aac06ae035f034f80cf806bc069d14f541ff60ffe0260058ac801c3a79999905cd4328b4e951776060903050305c2c560579298803f590980057e29dea10c862e8963404df213791b4e8f6669bb81b5009f4b82aa75ca73b1b438e9bc137c84de47b321f191ef4ac4729bb813e814bc07a9539517a683c2a1464386484fa04fb03d990f52b0db0b5309ba82e6a1945a7028bbe0627018a0098053910787258ac4e7636871d37813790f688f8f5623813506688adc26797051919e5a39790e6486d106d781b400dd00dcf16410fff9652c057e03df21fb12c5691962c565375539d8da1c74de09be426f2b11ca6ee16afa5a90400625785cc820021731a6d284c00b9589194137c84de4b1a0b11ca0c6c4af2d5f04c029b321465819d418d09f4536229aad35c8200a17350a98054d040f12b5c3c0415e4a6aed20e16aa830d8b56c1ec15f6a58d20afd488e080285cd47ff820b8098a04c604c70263c1cfe0ebe03c883cbc0f32879c079f01038082205d902ee014d1a6508b36299614ce1144e0a2603d0216c077b414d1a65c07a0433a12b0c0f288b5f02d403bd990721e5a16bc33af0f290602060301e8116bc1e52a646860203d033db0a6154c020a68d30f42bc13dad958607a0433c01300398a172b275aa287c144c05102831a3bd90f188541045bc4388b95cd3ea9802287c150e05442984a28b83c7414d10f4086742561818080f28b92a6620221fe613c14d1a5b4867202a002a18151c0a8f033c033bc0cec100243d023999958606d103ca21b680dbc06f60727027bc09208534430f0289c0c040ada030a0275866300f16696d83bd910fe1273445fa12a0226cda3999054b5c098052cc999906462967213d40981418e212816150b95b2d5829a2148194ac13009e5884fa71bb06d4a14b16b8217b4eb2452391f285170765833f25c716cd410053d8e12420802849042320119467a21d72a5608748076783c780f9207cc42600dd70999ac6d71af721678999c1dfa96f645cf0200214d10b98d253450f829d814ee0a6f294d21528152c0a97074b81da41dac0fbf07e30201c080c04c064c30534692c94a4908c00e7703b621300144d1c9ea4f2875503a7214d11ffe0a2606030d005951423c00e62873306640972b0360233dc1b3e527d42c68a93d90a816920b988e9f42ad10030b81c49540a688a260260129e4a4e20eda1b534e9f8603010050920b94716c705caca4bc84640232823380eb8876e59e8a15680dca970346d302a780e282c5e95144cce2695a15689f905c0e0a688758077703f5d09800a26a0e105cc692322e980eb00eee07eba130069a24a7903f8316106bdc859ea0e10400429a21731a460854a054b02a5c1d2e0769076b03efc100e040603ed21300a4628519077fa10e863748ce7637d45ca0a6912552911a3018a44a8460073b8d7b909804727421d078226954b6682e573ad61db4074e026003e19145c36a6a0c72a2e0da151850320031f8652c86e446e7a1b441b5e0732a153040142482119008ca048d0eb904320200a12411ffe51b5444381110093c0e7e074b83a99103e0936033c015f8a3fa087f1cf5053443283478d17f6273c471f21b440dbc04c0022f227d809f40741474325020a31e47b219e52502c1a5e8698433d033dc1aec069e09c7c8baa8efaaed50da804c0a373065168e4a38f91c7e87204368836980da8070c071b839781c2c0734064f2327d6558063205c7a32e9161c0c7b05630568826005c34a388386d436a51b982e6a319c0bc2d1b9436a079f157848c7b05fb07c81161c15a21b7e045e427d030d8743419451ffe51aa433c033b80cea07d1065d21cd10da80da762e904904328b4625a31a890728c5a1478147c093718ba210f0098006d0436927a150da20da60382037181bcc0dff1704a13e80f8086400320826dca43c14d114f53be2a316887f1dfd057e0260274c87ff81f468c3542d03e2d46098ba4369d298b423a0e4142421ffe0da7436a01cd06532508e0f8b0579199029ce0951406c1467d01a6474c05171451701461d38c3ffca2ca8a8f053f8150867dab3ff037521b500e4050a41d3787bc8200a12411ffe061e056d0cd280af23320539c12a289780acc024588ed780d8084d404df2e9bc0f6487a8467b81f15099007bc452f01a500a4c33f61d43aca6519dc067507332399d0e6887354368836980da80daf037b039380df20dff03950369c1bae512c049fa225c08b8c58b445381851105e85e2020c099e8200a187808a804f4422e21871112c34892ca306e4437321b440da80e66038333f087ff8241ca19885781d2d0b66865d4087f04bf0cc8195140d7f436021b050cf40cf7067d01a580d480d9606af0367c0d3250fa428c8ef9c76bc3a6f03d92f5e00f5087c543de2297820448526a15d0fff07fb2f6005c4e091f4248214d10ca08fff1df38ed78137c84de5d3781ec97af03da043d421f15099007bc429a840890a4c06d403750376c1bde50cf049fa1280112e08de0497b162d12b48a5b0306016d00cac86625d04a26b8c60c194112b60cd70a5d50bf07ff8f5f81ffe087f02bc89ce077ce3b5e171381ec97af02d6a0f510544223c21ba90da80da713abc841994cb2ad87ff81fa5a158cac391bd275768412369d0a800a86054701b52471444f262bc3ffc0fd2cac31fed05cd4328a38f81cccca7265e29e4e0a30386d67509e7c9c36b2de0f3e417310ca0cccc43231418d174c0ba706230311c0c480625032a03ab80eea0b9fa0ed386d53981e7c82e6a19450da08dae4f42a1b441b5e0640063f039780e4250770bc3065153abaa4b50da08da74f42a1b440da80c7e072f01cd0412a32ea5ff60fd7457b030186baad06f26670786829a228980874059e03f8329e4312a386b436a037dc0e0007308a1f040042e63413ca096854902a502a58152e074a03b483c980f920fbf0403810180a6889ef17fd81f6915ed172a09820f1e03c90bfee5bdc43f8080285cd667513e1d0a98054d02a7017801d2c076a03f0820780bb00bb702bc93e387254cff965528b6682278501242cf044d80fb8bc5e280b24aa50f8486412812a1b500dd40ddf0383038e80e691e3e0a688715071781cc00b32adf10326a23b811fe49c9031a816290f7288cf028884869c35a1b500e2a0e2f952f05345e2f12a2855a82acb5c35a10c8144c4bc0566001b509a2c04d41d3781c000e2a0f5f43e121ee514bc0635270282c5d119e4a7c24ff0780656ba2b1c0c3c4fc756cd13f7d086406064723a1c910e4c86d106d301b580dd0071406e7073308eee8534428801ee50f84c17b023933d1829a218789f1e0f5f4b95934590c0c85100723a1c950e4c87b943e121b440da806d6073301c181b9c0731048f2123911bc4a3e801817325b34172b27cda19459f584f6d464f21b441cbe8730439921ba01bec0dfe0733036980da80daf038a01c181b9e2a87065d21f0982f605300f61b3d183e1214d10ca28c7e25570aa1c19748e66436883978193e863503dca14409a2c1ccc25454b22829a33e3c1ebecd16428801ee50f84863502390781d162e8c7e955d09da97330bfb27c40e1ad0da8070e02b4410286032ad48200a17359d6884c5026302638131e073e075d83cdc081c041102ec817709e58857827b501e599ed805cc42bf01e5195142d9a02ad0733256dc187a7aa430180afc1e520afc4f4745bf818f89ea4078e430f13be90a600dfe46ffa1c010da20da6036a01c101c6e0e6706ef839580e74478f3e810e47072f1fcb837421ba50da20da6071b839781c2c0e2e02e4a19350b0b166a0f1c86410328a187815f64f3c064f219350c640cba4a950e668328a39791cbe87304368836980da80dfe073301c240e2831b44287232e90ab20594550f386b436a0369c0dcc06fe03800385c0e4a072e039813b45120e4f1203ca219450c3c0c0603030e4a9193c8c9f42cf01e59575e8e665fb7c4ba8248214d1144c4efd4a05a36590d98867a067d034bc0cf806bc0b158da1c1e2c878e452f13bf1142e84b2025832c0a76b4efb852f14e582bccef2863f014c0286414d10a70113c44b78ae9c2c5658ea0ca2cee245fd83279193e8c36078b26a78575c8e66598c21b4414bc0e370322b2a385cbd374c778e0f1656600ed7895143a6f03c4a1e310f1c8526052f16f7939da19f919fc0d7b0b15b859877b33b2110fe272a0d5581239123c9c0225acb81183ca230182550057a275f13ad90864172b484a12cf078b412410a68851003c721e317124093f446f38909de39350e02cd35e00af33a7e0800891f429a217310ca08a7b42960296874ac892f432b22f18089005b6080ca253d74ba15c60b9ab84d0ca32ffb03a681db00fd44e7f44839228c1ffe0582274822fec725485a6435aab492428d0d609d02ca79057d909346248048e448f32de408e23db1436883978193eb2ac51851d294b5bac82829a21e05144c4dd24219139a11ccc86d1072f139d117f736ea778e4d7603d82b300951409be5d37916711f0c87ba452f014999ffcad1d9c5e8bfb0b15a35d90d78867a067d01a201a76068e034e01b302278140b2718a1b500dd40ddf037a01be80e0c0e36071d039580e74386b66ea811649c6c8e5e472fa1b441b4c0df606fd939040f74c6d898df4e3e03d3213266b5c12410ca2ccc3224d224fd9542866e0298ca83864facab00c6a31b4663807ba839001cc26ea4ef1c954a113c26fd0502c76bc07a66710a1b500e0c0e6f1c35ab7808be5383a0e604e10422d0b300951409be67072e9bc0990070543dd236980a4c063506f7013b1211c42ea9c0a4a8a270421b0519f406991d37923e47c3418850c1c0c1f57eb049043822383d309686d106d781ba00e3c0b9745cb216e53c5417350ca28d964366219e819f40f86469781af014bc09be426f2bedc736807a643dd214980a9087044382a1c191c1e86d106d301b501b5e06e8038881c500e604da6438f137540b020635085d335e8326d29e5981c2fed5e4cef1e459d369117f6162b46bb21af11af6867a067d033f80d100d3b034701a700d98067e089e0502c4e760c3603d8213809b6a86d4039803279193e86320633854807c34247d0dd40ddf037a01be80e0c0e561b5ea256c0a621c890497b2a0c0a90cc552ed5072003982bc982e6a19457254ad9a1dd1a9cec2816cd1606cb21b311f0c87b0433d033e814bc0d2f035e026f909bcafb71cda01e990f74852602a426f7167fe07044382a1c1994f206d106d301b500e2207140398018d40b02064d485d2327d18fc0bd655110ac702bd4d738848844f09a2b22c6999c4d3d092a9173c9ab40eb726b42301a30c414d10c22052056670c0626b001e093998055a02b2a17319515003294f2386b436a037dc0e00073099fb0400448fa14d108744d48423081188118c0806020281248180c0a261c952f22914f4140b53ad04868603014d1144c4ac45de38502d1b2c867a0697835588bb6137a086534ee65fecc468b9e4d266699a1e11180c392a42cf11dd47ef41731180c392a669512a2839984d2b42ad400da3ba8782829a216788eea0edb8bc5386b436a0369c1bee0700038901c540e400730092a933ec1d6e0c06267e816049a1e1e0a77ce940b46cb21b310cf40cfa0697b71c8e66073140ab417034200210050b9885cd6545015400aa205d5440ba17c0084a05e14417a10820ebcaed599e43bee180c2d9a02002247d0a68ccec423082318100d1d2e0b9a864115232d38111fe4cd4800f0534451345e0874701e400f942ffb03e6215e8999c077e636b8e4a90b3c07ce66668e1ad0da8073015daa3dfd0b9aac504320886150bf00632031a86199248e853055470907927347750f9d4c3f421913140998087c903e501f6195864c530f990490424c0b7d2111414d1995207e6079f81d680ef00fce07fd01ff813de4c5307ed332c50af0478783d5386b436a0369c5904110b057b0b66839991de208008534433a13285102c079225619314c793c173199368ba603f212b0c98a63f5e0b98cc9542e881f8495864c530fd54c6b25e913228991c8400420412b0c3a6d32302217321e0a6884f898c90400420512b0c3b6414d198fa4ac3249c2145013de05791de38cba88fd0cc820800853442e621528152c0a970403810180fb48af61791227bc0b44c9760a652a0e0f4c84e125f42295d374c2b1c98a6aad41c35a1b500e1c072571350af7195a8e2fd347a8d76435e235ed0cf40cfa067f01a100d1c067e70b50b3e197f848a829a2291a55fc15f862e891d270d70534426081cf81d760790079303cdc0f3c07a06561819d00f2890fe05138180810fe47d81ded0401429a217359818882e026081cf81d760790079303cdc0f3c041102ec817700f40cac3033a01e5113de053445138180872548fff030f015f83cfa86d4070b81c380e4a0605056ba2b190b04058d199032a280af227380d3f835fd0d8086c151e0019e819ee0cfa05a3a1a5a3f04100197fa881603c903cfd95860f2742bf079f5355606d406d38385c0e1c37842f25053465e792f4897e08fc603f321f690ce8060104f792fc45b043bfe15ed23c20a68cbde433a12b0c0e9a10fe0bb78442e562414d10ca08d76435e219e819f406a60366029ed148e5e860a68875a03bc03fe80ffc07d807ed215e813de41ea44838442e3bdc15241f6ccac31f9d0ac725cf92f0897424bc425e3b2f1964b81cf264b83c3e0a6886749787325c1dff44b30a69090725dd26d5966004de8200a173517f61b355d2c8ad7829a219d0976a860202bcc0f8822b12e84976287c997310400429a217319730854a054b02a5c0ed20fbf07e30201c080c0f5e427b09ca00af32e5e0802cb9c0b9b040142e6b2e550a98054d156a134da5c907808e4f4b9699353261830144b182bf079f56d32e7aa0b98cb7442e883cdc0fc20ff7029a2c9700fd4857a04f7c939857b920e92c568d76435e235ed0cf40cfa067f01a100d1c067e65f30400440b4b75846fcafa839aabc28372321121ac529e0793c100108ac4b6a440b013040f240f3b192e03c9d958729e20800853442e632b5096b4854902a502a58152e074a07930201c080c325c03ed22bda563c15e65a5c10050b9a864625a621314098c098e04c7810440bb205dc0e0b26b3cdd649c5939352d250e7d2b1a080285cd6581a20b8098a04c604c703aec082205d902ee12c510c8c053444f7819450b040ada258f01e59965a857e1b4c86aac3f8c9a9e065d26b14dcd41e51180c2d9a0b95873309514055a0b81a2a7896443bd00f19053442880919595b4ef7e1ffe058d0f2f12c5c0f288c062177384b82bf079a580a06e6a0c3c07a0656181e510afc1e7d4939a1b501c2e070e03928181415ae856c458782e5d927e2b1a15b410fe25768c97095e0caf952ae2237c17f64358123d058222130b89c54aaae211b6490b4c091cc4711f0d110b5b05082f4210845c8200a17350a98054d02a701da8103c4ad7656183f39957c07dc42ad01731180c2d9a0e6612a282e5700362a48502e11f61e0195ab0fb6556a37ac847d9c0482e6a1945177c0bbf0313031380c500eaf03bb03f1c175e0bb60657c49584f7b25a874b0c9722e7cf271c25c2b1e5314247d094204a20ae304482e1f065164e712ad0550e0cba431f02dfc5be2871643689fd18713a1c510da20da6037401b96074c389d0e2887154368836980da80e66072f8cab18da4347974b48cfe0367140b8248239790e6086d1036a01ba01bce06f803948b7d98da419450b3c07dc56f892a38172e8589471ba18c89fd419450b7005b9225d0cba86bb21af10cf40cfa06bf81b302816cc82123ec22244ad81150125e84b44234823b8243414d10a22b80a0b1b1dd6080085cc47ff8130409840986073f01d780f240f2e03cc21e681e740f3b079fa43f80980057a2532210ea148c1de90b61119e0800853442e623ffc0c8c0674030092905098204c204c3039ec1cfc075e078f01e481e5c079843cd03ce81e7604c0029a329180ef4851402d1015e9798c241c21fc057a029a323ca3c9c14d10ca08fff2511218880ca80655075701d600eea0eee03cf03eb80fc807f503fe01fe5944e078644bf8d7b9166c40fa647a109ec13df0a860a68851402d10ce340980e4aa1ffe4a0b460783a9c0eaa0772077383cdc1f4e07e107f383fdc1fdeca1322508784829a225fc6bdc8b36207cb23d084f609ef8549049047ff9128493be49e224f2b2809127649dc0ee349fb43a80d7b91676057a029a227be4c8c14d11ffe49dc03a903a980f3207d107df0d7b912fc0b36059d827bc144e49ea24f4a15ea426c3ffdebf415e8936c0c36056d3cb387ff83c1d1e0d27721ffe0f9f24ee07d087ff83b780ee0c93842601273d0e92076803c883e5c1f5e0efe64a5814d113de057a88cf10fe938b0e66439aa1b441b5e06e4928104904328a16e00b72490e9376073c075b83c381cf4077e03c281d7092964993725549ad24d0a11801cec0ecf9355043277870651437221b9920b886d1036a02dfc1ccc714a08800e7703a4015ea08f411790ca286de437021b440dac0e66071db766a4c41263c932a499b43b501f2a4ca526610f200af692994994475d8cbee4a6415ea07c4d7b91676057a222a8534a47a40e882e6a2ef8177e07d602bd1252c92fafffa0b9a85782477925e9177c0bbf03bb01f58675e8b362240a10c80a688a2780b3495224a7a151420048b8e02e3039991cce8734439aae4a90da20da6036a036bc16760b3f03720389c1c5c0da706eb9257c92c0495643c84426875dc7278200a17350a98054d02a701760821c858a6076c7a5a21321e5981d2b3d6778b05cd45dd8177a4a6525290f2007ca2233a2cd99d7c1005928a882e19d7a2cda074414d19272876a1af722cee22ac375e074c38dd1c7486d1036a01ba00dcd03a616b5119e0ed8074d03c0a3f581db4079407db01fb00f9a074e03e6025fc0a6889ef2491a2a3891ee8b361dd9ab209116ed89a0af2491442a2840091ccc8734439aa1b440da80daf03720369c1bae2c8205ad38c39ba685dbc91ee8b361927323d908642c825dd20ef1c0da087b043688ed786640870403d3235fd0d82867a067d035d80d321025426f23e1973680a5e0bd307ba9e5bb92a96c12b3c1c35c4009821ee506166c0b3f88c905a2638747890e9b0400448fa3ffc11ae0469046b0b7f0168c892f440ba16f808a0257e0dd40706039a111e19f84d7b9166d226a1ccc8734439aa1b440da80daf03720369c1baf220e0c8208fb918f05cd4320823ec918e2c820247311a90dc89eb442fc294982e6a1b410da49ead4368836980bac06e4072f037fc8b5e848c4503a1a4829a2194114f68a5a032b218402d8841fe2122113c029a219416dfe47b20310a18680c3048a6482881980761a48620ca086565c4791f2873321cd10e6a86d1036a036bc0dc80da706ebc887857b0b6385b34485119f7921fd151e3299473321cd10e6a86d1036a036bc0dc80da706eb9220c910cac825aad0fff0783a44d9df0414d11ffe47c2564147c1829a23ffc90c4484a03f7216781e0ec85c428801f150f78863502391219d590486d0436aa1b440dac0e27072f038988b5e858183af05cd448f2a4e586b08bd6546b058d199021b0119ee0d9f242d8bca5df0414d114de160107ff816915e522a4f575d218385dbc7f760b988650435aab62835b43ffc13ec404a0f510fff03f4a1fb912fc35ee42cf0f078f0d273c87ff920d07fb43ffc8fb60ff645478cab50da806ea67db0af7718147cb8fad05cd539e0ca644e827a161ffe47d80783b20b909f40c360f6547ee02e6217350af233204e62835fd0d8086c1433d033dc19f40d7606af01ae01afc3d8011120b89c117c88bf640a12039157c05e142f116bc8386238790da206d60374037399e641001080285cc42e6a19411ffe32e642b4a2a7817ac084602f0a20bd0be0042519e98229c0baa8817424721ec90c1c2bda42668dacd0dc8858202f4232f816dc86d102503369836821b440dc83d8002472f81c48f435fd0d8086c1433d033dc19f4069606bb01b140d280d5e034c8e869999c3ffc12fc0f0742bc8ee55999c2cf870c4385819d6819290c92b09d463b031dc1a5e867a3183113c459f01a310cf40d8e03252192518ec0c77310d0a261e0f0401424823ffc88f0048e63db891e867d019f139dc31f80c80cac63d8e1f160802850d4286221784dbc1a996d18353e16749cda16df04060c043fee0da09dff0247224797b7e8a8e7c0f05c845478b8f8677840090b8c0e66436881b901c4e0e57048f2162508e418e20af2c9860a2c1f068f2a8b5f02d50fcf83c0a16a03c14289cc0ac14d10ef4851430df0490452f015212fea093f422a4785a07c218043ad4241c22171e0a0b8008ff20e085c9a07c0e4a90b443b9c03bc03fe80ffc2d9a0e66044d8393c2cc022eebbe082002247d0a68864623932102808c00461046301254092c0ece03b901dd4100c049203b6227bc180c392a63aca38dd1c7486d1036a01b400dd006e68e9d053463a5239990e688735436881b501b5e06e406d38375c67980eb74b0b0289a3a2414d18e8286d42393a2898087427b91d4aa29e9e2fc14d10dd40728073791c9d144c043a02d0014d108ac0afb1d4aa29e8664086c05e2fa33dc0bc42bd80307015401a0c0d5e035c074782e20a62288ce3ade8b2886d403750376c1bbe06f406f781c181c740728039a039bc0e7445da472f2397d0e6486d106d3036bc0da00df606ff01c280e2c0e3e0378837ec0e12071406e791b558e088c061db5053462e791b588b0846d7057d8cf30180c07da03f501e052c568a2606bb21af11af6867a067d033f80d1006b50347019f82278273b1b53010051ffe058205a301225657c08ee03dd31b4d0c7c0b7f02e4b08890b348a6620e0a10b84ce6158a0c6ae1d6180c1f32180c1f3681f045cd8d8b04904328a32e9636885b8052781700127e84740200ab7e112b4a25904230559829a23ffc13de45ef235c81f681fae07ea03e60e4a90b0423c0168d091f4328319b1146c051c03e481f480faa46ae421d0cf303bf42b6808028490429a219456798077e451311a041974b1b44319016e00b8032a8449fa19948c548b2702ca11a4544b28f7f4473811d0105e84fc028721360afc410050b9a861e02f0a18550be0089704ad2233c11ce04740417a3db9084a215e12be09be8200a17350ca28cae031f02dfc0b92c22242dc8299866ea86714206119c40bc28c372bf105cd42eb015880b3488ff1eff0400429a217318cc2854a054b02a5c1f7e0fc604038101a2e54e4a924aa053442e6a19458c32b3cc03c3210e8144c46262321a32b80c7c0b7f02e4b08890b720a662324817850802b37542064648a322267382e6a17580ac4059a447f8f8e8248217350ca28cba58da216e00b8032a8449fa19948c6a8bdb06130e7e2141c18780c2a89f6044b8152112b488e7023a0269c09d4b4c909c5040142c4a2c59221b166e0ca2c61305b78b7040b92c28345bf8caa1678c0cba433281848134ce7e28c2e9cc52e57065163082af188c18aeba0ca28b6f031917f18328b18241974863e05bf9088914cc4d6e0a68865147ff832b88c048a2611e040b79de381001092085cc62f8024fd3414860c166001379137cbb1222f90175524a444df102f0d764ec086bc82e031b48200a12410a688464023283b3c1dac0ee7077703b6967a2075c421d02898778e2cc00e660ec8909bc940b5d8945ad824831739127445d40326a19043b2c18c80ca28cba62db030d83b1511943a6d17215c1284fa061b07ae9930a29ea260c17350ca2c5bf065d2c6d10c6432a85956217a62d7c17350c7c0b7f064f21935844485ea0533043be2d0417350c7c2d67464f219350bec05ea8b410c9f50c2c5a086cb2365d0d98867a067b833e81a5e0d2e035e026f909bc9633225009af82e6a18780bc299d10c0d0c2f89dd08470ab30401431f02dfc165c8598442f856286d381b981bee0700038a838bc0e400730087f45888248213b1660011728b068bfb064f21905393c30187ebd03e08a9c843222b801f340fb40fd703f501f301db4392a47ff8d9647892ad9a0a05a9cec1b2c96a30b4b0400429a217318abe854a054b02a5c1dac07c907cb03efc1f8c08070203010e464c28a7a64d5125522aca3bb81f5c043a225f87868b95a10e88aa41cc5428d01df989763dfe080284904232024783ae41005092085cd62a1a119008ca08ce15dab075c0bc28c7f88d744c00248214d10ca2c532428d01478147c0f9607d383eb81dfc8a2616600137909a814e60f810400429a2173124aa452342a502a58152e07c907e30201c080c40f45930a339d93c41001080285345c953144914ee0a2603c0a3bed0efc07860e628d38109002d8e11e00a9cd527d13f11fae878647c7210050ca2ac0043208d3810900053e029801935105e8632031a8491d1974c28342dc8225c11cecfe208008401626ead3810900082f420c11378778e08175660026f909bc908889d505cc43d32ed79132ccf3689d03b650f6144e0433d035581afe44a0435e233e80d99048e1aec1ccc89413b652bf144ce47c323dfc1df6bbc71d912502d576abadb06cb21b310cf40cfa069781af1d38c3dfc1f0c87a25de6a502d1b2c86cc433d033e81a5e06bc04df2bedc26f4c9e1930cb20930a512ec7c74173518fe0bef165d08fb69c10490473321cd50da20daf071b8375c924c1808144e3a5c7255067865830996026527468260062558ba49e4d0da80da7038701c8062e8a112754ce4aa0a688d764c1f0d778300c00b82002173110ac09ae02b2a2f3c2eac1241127eadf5029884d6d53c512450af00af61f0887ec829a227bc0920c48107ff219e00c9a8e5e439921b441b5e0dcf024727a3c7b6284983e3d0534433a01808144e2d9a1fff215f80fd8bd255db9049044bb025e849fc10050ad88ad744239e158248223d808f8093f437521b50f9fc2fbc2ccc8a9c44482a7f5797058222322301a07c412410a6886516213214681476051e051f03b381e3e0fa703ea03eb888a841200fb30a27778b0678028c910fd08640c06029a2b2090da086d106fd01c100a9084fa04fb01eb91e8e9615196aa14401ede8472661705344603110e01ede851016cd05cae21b411c80c6a7f220b98c0594a05a36590d98867a067d01f011a5e06bc026f2919476240f6f42eaa178949cd06f4850e394121b3a3018080085cc432830f9488088a1f051791028854284c2026203c781e740f3f57b3a3c5d1a5e8698433d033dc1b2c0d460bc497a1829a217310ba4077207fd30a89c954b60987d8053442e62194187ec8ba70623018940caa077503ff219d0144ef04285428400429a217310984098604c383c781e7e8a276739053442e6217480ee40ffa5c95219d2152419180a323124092a814d187768f1e079d0bdd9879e43d7428803c5d86621e365ece8d2f434ca19e819f40d9603608502cf06c3ffc0b1a22a71fda216910dc886e5437321ad50d6c86d106d301b500cf40cfa0374039b81b2c06c10a05c3639c9530dc40800891f42e630e8508c208c6024b02018080a0492217810eac545a2d5b7939053442e6a144085f28ec643b2211c85272891e45eb4358848fa14d10b9a865047ff818782e568438033ca19f10cfc867a067d033f81a1c06a2035a835fc1b0e06cc06bd816910b1a43731e4e2339c0a72140b428e0249811b4437507b7211c83c0e8635048f2a8d51b9cc35845eb01b5817dc07260c0d29cd062fa4eb829a229ddc41c3ffc0eea172b433ca19e80d6a05a442c68d7584ab8f012853042ab4323014661acc18850c2c060c195401725548ac22242dc018f84e206276180d0d460dc88dcf4368836bc1c7c0e6603992bc99c95249547810091f429a219411ffe4315451b014700ecc0926065310ce10b1a05a4435aa35b97534867a067d829dc0cf20d76034d3c3d829a21f390ab4432a428803db91efe84720f03a31f82044891e610f81b518da50c710cf40d0e0351035581b0e0565454f015440aa008da062f8140077a03dba0b98867906bb0f0f51a6c8cfe06adc00d8200214d185e042ed440303b6d0ab41ccc02b2a2a780aa042f91e4e2339c0a72140b46cb21b310cf40cfa0693834bc0d440d87035e026f918be2f92789505344288098741d8c876454ea011c80c6a2a35091d0fff02c688f002d2414d10b988fff2158a29dc2816bbc706cb2365d0d98867a067b833e81a5e0d56035a834b80d7809be426f258d00b48bb1204d7a17550ab8ec4e092086e44372a1b991b9e86d106d301b501b5e06e80388838f81ccc073806db01cc8127e85811388095c9857484711ed88cda43046ee960b9a865160eb895a40bc2b282465d231ec0b88555e1ffe23c00e66016910ab41cbc0acb05346150a1dc81ff4867403008e4a90a688a27789306747893053443282301881d0b92a432a81dd40ffc8a2781eb040042e621308130c0f1e03cd03ce80ca08c0604dda34bd0d32867a067d036580d82140b5ab504322132309ed821e400a0b9886504623017310ca0862507bdab1643d5509b80ca2ac8243682369d312a86d1036a011680dd806ea039a1038c65d42dfc590486d246d3a62551b4c06d4022c837782115088a84b4879a079d01e5584ba8678028cc24e879fa18041676cc2a84aa8545028c908a484a507aa84a04227612781ff981f5084284528678056d0b20910f60877036821b491b4e86d546d721b441b4c06d4036b036bc0dc807080713838dc1c8e0e5e06ef037980df20dff03950396c0e7206ea037a01cd04f2686fc071301c8408b208b702c0c1e987fd303e61085088d0cf006760677c119856d420f824821ba81c7503920ca286e44372a1b990da20da6036a01c441ccc071413c9a1604197485c403190b168300b92a9641221ec10ee06d043692369d0daa8dae4368836980da806d606d781b900e100e27071b8391c1cbc0dde06f301be41bfe072a072d81ce40dd406f4039a09e4d0df80e26039081164116e058120f48301a074412410b9a865160ea2245883ae05e142ac8861582f62df802c52af0842d28cba42e203279096243be0b9a8c6711c48b178248217350c3c33d1446f824fd838205c959412cab112ce1c8902e0818c809c40c3b10c28162517ad064a0b7005c40f95a14f825a417350ca28c0f03050305c1dcc0f3607d301ff0175c05da032c104890c8c0678028c904b81fbe8ada20bcab2090da086d246d3a1b550da20da6036a01b580dc807080713838dc1c8e0e5e06f301be41bfe0e5b037501bf01c4c058102482187810f60877030301564193c8c9f4322a18d409f8417b19e8a237c0b10093f42e4a2e5d14be389244b3022dc13ce26de092089168177312406030b668829a85b920ae905b10da206e8188fa1b50826c84fa81370401424821b901cbc048e448f211c40b10082f4326a11f008f40645449fb03d872dc12410da086d246d3a1b441b4c06d40372039781cb606ea024722479127e8588047b1c3982e4b051d0da0a1c74368895dd151c73300ab44135209ea1b440dc8048e5700295dc82081ba6092086e8038c8c47d170e86d4024c0aa1604dc173109f409f607b321ea52e561615801b058d060303ffc5dbe85a4435aa1ad90cf40cfa06cb01b042816997a0a688ffb433a018045dbead9a059d814d1144eef12822e41167283411147d383eb81f3c87d94300c0fb8328a32e959e01cd20a920e9603c903e5c1f7607e203ee23f390c020b3b72550da6038d0b8786030fb682e6a19450c120c1607eb215f198d42ced9d7c98843ff4987c7fd43a9c1d5cb5fe1b4c1ba60ce8f04e080085cc42a502a580f920fbf18dd07da82482245811be1248165f1e57092104561af7301610865036e24a01726092086514657016e0636885c0049fa14a9132c12410a68c0b6450f8289c393c87c84df121e800fb02c8243682369d0daa86d1036a01b580dc80e270375038980af41ccc11e0102e40fe4858102ad011c80aca848c454f023d824a0162a1ffe058d02c105a4829a302bd0fb0a5ca433a033ec1af4f0760a6885cd4328b02690bbc060903050305c1dcc078547fdab2090ce80da7436a02bd8809407a944fb0b814186c3d9a0800891f429a301ad08c208c6075d810140ef08eb7433a02cec59048edb43682369d312a86d1036a015e0116e045a022c81bd80de8332046bfa1b050cf40cfa06bb036580d3209be42640791880dc89da083fa1388132c3973075facc1076341d853c688cbb51c505cc602d2502d1b2c8d974366219e819ee0cfa0697835581a5c067c035e013792c68057a77ab057a0e663be0829a301251d76079003d0219d016760a27778d12734e80a6aac259e08df0d6838119c523f99829a30050807ac040477303e981ff68674059dbbc6829a2f2710ce870da8054403a02bd4022829a23b981f4c078547fda19d016760fdf4f2f098510dcc8af616cd01b502e563be62063053442bc100891dcc0fa607fda19d01676ef160a68bc9c433a01de01e1e87d816c12502d398a04fa04fb05cac0f6a94081eaf0534450f8289c393c8ffb16c1213e936ac15950aa05af20b44d0420dd40e3a039a33038248219351cbc8730436881b500dd00e3a1f6e093f829a217350ca28622031303138189e0628075781dd81e7607d607e383fdc175e0bb606578fe600fd8bfbe1fea0ff9d09eafeaa0a68bfb30818a3ff90da80674030081b986bdc85a2078721239143e0a2f03df227bc0af41cc515d6a65e8200a1514151c067807ff218046bdc85a2059d83c390fe2848e4f78ab89c0dc885c0045f222fd0da207160938a10b82cccfeb47f660ffe43008d7b90b440b3b078721fc511f63e3e3cbc98520c3c06780818a1b500e4a073066130534427a82a38150e04fa04fb01ed11eac8c061fd003c39144c057a65b305345edc8cf2d0ce80a271edd042502e56ef3609208ac71f0883c397dc4bf79438621c390da206d4036e01ba01b7e0e3a1fc30faa9127e8a8e2ea104014248212607efa885a19e9a22e9151c0957172f1271045d222fd09f411560920bf2e1fada12607ed23f64453f02a1c09f43f6d4368838ddf6e41b880de40dfe19a184818200a217c7dbe0ad75fb0040c5380406d4038abe49830f02a1c0c9a06055f6f07258248218787df2bf4a4258012c8172c8e3a471da1b500dac0725039801b80117c8a87032686058200a1241127e86e84374a1ba90da20da6036a01b680dbc0e3706e30369c172c8b975f992103010be085a19e9a15a5117489f67dc104014241220bd0b2a49360920861e0547019e07e3686d1036f0389c1c8e08be445fa12c07e3a093f437521b501b4ef79a092084a87c930401424821b400dd03f06049fafc38105e9271045fa36f91b4c07147d250401430f0217c67a68ad746dfa1b500e4a1816092084b0045f236fd0da807251f7f211f87c7c10050c3c082f4302815582b6410050920856c456ba217c7dd686d1071b82e5909640595049fa120923c01ba608028490436801ba00e14082f449faf9f0108c43c67db684fa7d2d0ae7089b0730436a038e80b722e5e7da486d246d3a36980da80dff0818a15000a8af7627d20854002a2819e07d383eaa1f618fa4c0c3c08be445facda57bca86d1072386058200a10307d6886de46df21b441b4c070a038b01c500aac0b1742c4af8510b8a1662080288bf442301084162e8e27436881c280e2c3e3324e30401438621c350e1c86d106d301b500e280dbf045f222fd66d2884602108b178200afa54105ebe93045f2229c186c1ed2089408bf5eed06de82ab016e42c4c14d1206286d403708385c0e1c0715071781c940e603e571828acf600ce805141f1c8f9907ce49c027c930abf170f0490436f21b810da206d60374038ec127e8b9642e03e36830f0f7a1092086de437021b440dac06e8071d824fd172c85c003f8a43f998fc100509208b3e03f8a16610b328abf02e0020bd0aac0b174e01010848244287c0c3c3e4d437421b440dbc08be445faf7957c7418167c4e86d11f150f9210b72720a0920893f5f19a1b810dac0e3b05cb217000fe290fe1f1c8ccfd167c0ffe45170f8f85fd81808192e3ffa0802840c0563124d8200a1241117c88bf59b4a2598114c084602cc32ce8248270087c4a24fe0dbc0e37205d04015f0ea38ed0dac06e0045f222fd0842cda60c3c0b9645cba17007c280476428c02c3c0c0a15b20802840c0423b2ce9f07a14587c7cf785151c06781efa2f7f8123cbe071713978f824821b411b4e86d1036a01b780dd408be5c8b08bf824821b910dcc86d1036a036fc117c88bf59e9812c0938c1878091c86e44373237390da206d4036b01b401b7e0e1e0393022f9117e86050200a15b115ae884665a53db903268f75c091c9d014372229f80da20dfe02868f8f9edf8f7507b88f71a0c3c06e44373237390da206d4036b01c641c740e1e039302e590c0a3dbd15af040156ff0490837421ba90da206d40386279a836824259968c124109640595170f057a0fd90490439821cc9389c86d406d7838e81b9e70e208028490436801ba145a417350c3c047102ab02479546a8dce436b038780e4c056c4ba7817a8302ccc810af21a7f1ca3835fd0d8086c25d2d08f000cf40cf7067d81a401a7e0d760362836581a1e0d4606af035f81b3e06a81ebe8f5d90a883771459b0f6017a588f06428b07c487ff83c1d0a2c1f160a8c3d785ebc8f2ede96c13e83d8c3ffc09f41eca0a688fff1e95829ed147e3d5e1e5d8f5b112fc04c01e0f04904328af51d16cc0b67078323f6d3fba8650465f8323d0c721ef1447d87c482002247d0a6885cc43282cc7d0c320656460f81490197e06610497a323d0b7c0c7702c70257d0baa8450040ba2a985b9e15c61ffe3d2f5e6201ec90fdca2a703e2a297811f6048e437321b500e0c05484feea19410ca28652065d832fc19748c8f464307bb063d43ffc1e0eb92a5d533c9c829a212d40a703cbb1e922cf411676ef121ffe3cc35e8ea3f990fd0bca542bf2e1887ff8f3100fd287b25e8a819250c94b9673ca70400432823ffc798c858d02ce0671c0f8a8a5e030c8195919760c1f1e71211f011ec3cfe532ea31582f1285b60280220ec46d412411ffe261d03de224fd20448472052701b50123c8ddb037221b950da20da60388838f824e2071402c0825694ae0e96e4cba8c560bc4a265c0b6c08da0a010651424721b910dca86e64368836980da80de706ff01c441c7c0e66038a016041974bcce466d819b04ab8effa0b9885cd4f7c2287908e404d912b80cd9c2f0c3ffc0b042d1e7282c93a1ffe0f0743be23c180f02857e0d7f8e93996c42cd8663e33d01e5b22d68d30c3ffc0fd28b4f0fdd0fff030f01fb90f64ae270f2f098510dc886e6436881b500dd00710057f17988248219451ffe05b205b303f990fd0857e0b91057a0ed90400448faf12508c208c6024b01dc80eea08060202812480ed8bc8902bd0f2292c2c843a1e412763822b3c85833c0e5040ef085a21d6f3c7d075baf17d545a8519051781de172e63b1a0a688fff02d1016800ef0bc5f55ec05c9c1d7eba955990218380aa005380360233dc1a0c0d4606af01ae0089229cd02b8a3b190b680b6e428c0149819763a574f730c2f78b906884e4a868a82e6219410baabb0d06bb21af1137c867a067d0349c0d440d7f03660188551c4865e03300184033ce267a123e86505dd18f04d146c0a3703e901f54124c049403e621159e114194548ca04de44df258d01edc8f7f426a013201eb68a5e081121b500dd4073414ea012390dc886e54368836981bfc0dfb050f231f819748472672b3c17433d035d878368cfb0361015e9c41c14d11ffe0d260354125d829a23ffc0d2406a624bb3be943c32e505e04c5cad0cf2867a06c7089380ffcb5d668c136041aeb095707808b6c9689b0616061b03d9d77f886d4037a0d0d409c2aa1608028da703730b8393896048e448f21ba10dd28dd7423881b441b4c0daf0417a38dc0df2071a039abbc89ddb24955df24dbfdd1a4ef34186c5abe0af41ccc0e6285cac186c05cc5990235fd0d82867a067d01a581aec0699026f2ec48135e85d5455b815402b2c11c80c6a2a35123d05cc43282daf857b02ca65945257a2f393b110b99057a0e6285cac0ca0b32046bfa1b050cf40cfa036281a6409bcbb120feea194818f4a83a0fd407815ca08eebd0c8c374d1b532d8287ff83f690a320c3603d8213e867c6857811e0016082d34113422e415e1b92cec20773aa73b421d01fa80f98e1667704ee6a0fb085a20f993b8603f501f301fb4857916cd0cba866408d7f436021b050cf40cf7067d01a581aec06c5034a035780d32e86a0b440ffa03ec015e9d91419180cf03b5c43e901f310b3c07ce5db2215e02bf0b947027d0ed781e8cb75c1db3a1b500e0c3b6a55d683db90a4c0548452f0f7f8310a18300c2ceb560e600f7f452f34718c4a82bd876bc0f464b9306268afc418446d7c18860af23b2303f50ecc465c43b3255ec01e9976a08699467d01b05990410010b9889be426f24948099005e5026603e19102e8621562501ee909aa042906bfa1b050a4c07b0433d033e809f20a5e034601a282460113c02432233c0c6a1422763617320b9885ce02e622f9809bc8d2f434ca19e819f4068c06bb01b042278179957eb12551660026f909bc85cc5d890cb88763205d55c068d768200217310bca0bcf0266859658dec2f3c2b2c2f982e6419e52de8867a05f3124a82e6234bd0cf40d76092a85d582e621941188c0625032a01954173c0b9f065383f5d0b4405a0021d016780ffc87f0433c015e86bac3abd03d52eba90cf40d7f0310a30d80c18061607b3ad345d7041a5869a2344d44ed0eb3d19f406c10310a18300c2c3ad5436a01cc075ac3e3a11ac14060b9a86350293042e917aea9da14bcb0020dd40734073781ce865502d6754f10695034c826f909bc84d41d5f8267913f60f8e452f0190430cc86d4030b01ce85ace61aa08008402135f091f47ff8b2890c222c590310a35fd0d8086c1433d033dc19f4068c035c8343c0d140699089e02df9137c849104af01328b68ce970754087fe433c015f85896e9d20b98865043040ea450fb08678753106b55c5406b682bf057e109f4e91a0800891f423081189c9ccea2d151c1002433c015f859a89b560a6889ef02bf3a86829304351965ce9b5150e3a7603bc015e4398a332046bfa1b050cf40cfa06bb01a64386ca73b1d37ac4a8f3ea1b501b4e070e03902844939d81ed9137cb9b409bd057916cd0d88c0ef036690787a9cec74c839e43cfb04fa04fb01ed565b23d5e66408c361b5f16af841d9253887f3a4e8c6097859c58865082aa8155994a41b50f604247d0a688650429a814b014b4092f58ac8656892a811587480857e061b03d9d2d2c1aff166a079f50da80da7070b81c39bc24e698740085450547040091ccc8734436881b500dc80da702bcba318310a1838183e47ca34fe39471d16215f859a857e266408d7f436021b050cf40cf7067d01a581aec06c5034a035780d323a1a061b015f859a838d10ef90400432822cf84e760c361b5f01379137cb9b40feea1948183e3a094201026b8133c8c7a542d040043282205d135e883e041d0791c0ae28cbe191f057902bf39f28200217310baa89960c51a213c4d7c12410b700c6e02e4a14210b8047ce73648b3e061b0e79d1eb687ce53c9a62540da80e17038739a88e6289cec4f2686d406d38cc8166940d7f436021b050d84b68e1b5f019e819ee0cfa067d85abc1aec0d47034c81aa03cfa9aab096781379137c86d4070b81c3873680490429a219456f0807a147ad21eb10a2a052602a42295c0a600a5f053da32e9197605b80292a2e5d0940438e0800a7480b992793436a0369c1c2e070e1cd4030d80ef8b669428b0f5a827d0b351bc241001123e8461046301258100c049202bf015e465d43948075ba2cf80b420edb4c4a8e63d0a800a8e0801219d866300c360ec3053453c9a1b501c2e070e03900cc8172ca8d7f436021b050cf40cf7067d035d81a8c0d7e034c8e5c5150e1aab1bc201d850ec8851507632485d18ac7b120b9885ce541105cd5cb3217880c1c27f742f0a13702e9e8a9e02f4218a8feec5af02e64173166408d7f436021b050cf40cf7067d035d80d8a0d0606af01ae00d3209be4b5e217310ca08fff02e70183857b00bce05e781124191e857145b72194863d47919c9ac19e50cfc867a067f035fc1af6e20e0a8a1002473321cd10e6a86d1036a036bd770c12190d10868a42bc9c959c970e4c10dc886d10733392b9b34ab8a97074375d1b5e0735080136699c25a19c80a8005450547040090cf00676073321cd10e6a86d1036a036bc0dc8070c07238369c1bae0579722b04a8380b053442e62194171f68c460623819540eea079e03f201ff9191c8d8e433d01a306bdc358107ebac5d071a2057e0d1701e191ece913c027b386282002247d71d48461023102318118e0496075d81da80ee40806020281248538cb5ee18ba076c82e6219410c1010fe1c640e3896bdc2ad4713538dc5af701e510afc3318061b0f169c6aac5d068200fda564101e05393ce22271a089071af70e30d0afccbea719435ee03c0a15f866300c360ef935ee0e4f333f83e50d7b80f98857e198c15f883ca01e053de63e1a7108053456cd0e2d114f4140b46cb21b390cf40cfe034203479888c19417104925b43462347954de067a067f035fc0d9c70ea20a2860d53bb067a067d035d80d82e20e0cf2867c433f2760d0cf40cfa067f035fc0d980d7b659b040142e6a18780a98054d02ec02edc66323eda11ec0a5f142f0a4e290d06cc467d2bda8200a20bd206c847c02160a1799d68601070b0328965ef2d9a2e3f1a780b99065056cd0e1dd0cf4068406bf8c4450c428d1e55378307c8bd41a301b2ce1420920852602a4214c414bc093f44fd011d050741c800e609e520e0c0e3a085ea2e590920865158a9243850ce0601a1b1c86c94365219e819f60cfe033c81a6996b4496d888c15e56cd41a211a2e99bc033d033f80d94064a4cd598c183282c4455ac457de0c680c66577d0401429a217356bdc37cf441701318131e0ebb03c803cdc0f3c041103ca215f8704c8a1f1c1c0289877b414d1120e087f0513814400f40878e43c627b24389c382a453f015046feedf7a4e541aab0939a4a3ce80c14d113de333c077b221fc70163817078b2cb610a688519051781e810f188674344b09da1c0a214583c7449cd3a029c02024826751312204b0117d067a06bfb320853f01504150e04fa04fb03c590f12b7db5bfb0cc8128168d964366250210cf40cfa069781a880cf806a06fd508f66fbb0d7f436021b050cf40cf7067d019e41a7e0d7606a301a642c688400429a21e39338e37dd447b0df79099205200c51a27f909aa969e2d261e32091c9257142f053443d0219d0664086c1467d01b200c92863903c72143158961c02123eb7bd424b01da80ee4077503b6215f86f820eb7443f8b5540ef0976f6f7f05344513014d113decf120802853442e6ad8846f28854c02a681f280fc2081e156a03ed96f5807804513014d113deccf20920887f02b4a4d350e18870d438723879150e09f60368836980da806d60374039981b6c0dbf071d042f51b9c0b96448f212a8a1d4dd31143e0a871bada15f86ec612551bbbada4c3cfa9aab036a0369c1c2e070e0afc210050ca29bd4198f02e5d172c882f42dc01558249a8cba4ba782dfc5634dda00a6889ef6ee30534460f81488f87415e465d4376d597e1c379bb503bed0a2a3bea0a2c0a2f0f6d053444f7b33385cba2e590b704ad20a6885cc4328219d00c10371543ec228b87bfc14d10f9807ea1ba9219d00a780fda428c8ccf43c0c14d113dedd3e145c3e1a66660781428b0f86829a2d96413de36b95b8d210c86e3607cc03f50dc9c0f6084fa1b8a8ccfc0f02ac825b4ca15e06640ad9a06bfa1b050cf40cfa06bb01a6409bc89be5b5f0bf403d3435d90d78867a067d01a201a5e068e65ef372302bc8cc812128dbfe28168d964366219e819f40d2f033e01af0b1a415f93a64dc516e2c87cc574aaffb892a815e58a8cdbdd09f412556e05273b430d014d10cf2867c433f25a890cf40cfa067f014d409dc0d3b0366035ecb61457e06df20c366cbd0d7f4360a19e819f40d76034c963484838d9495a3cbfec0f9807ea199981e054ab833e342bc0cc811afe867a069b835d8186c05cc43d8213806d9206160617817556db6a5724e25a28fc0da82cf21a1a87a68248224fd0dd086e943752375d0da20da6036a036bc0dc80e37037c81c680e6a048e52bd05e70f9fc12413cbc2614437221b440dd006ee049fa14c408a805c068012bd858a70490449fa12800c32ae7a0a68b69a03e601fa81fb486746d610400441b810642b8cda850af01804199f8cba80f02864a5b52a10c8649c84fa568f05cc44df21379179cb37266660781598f83f3d312a279356412e0c82bf369486d3a1b5062a490e14299180d9b492d8998ba4da196d1e32d81eb709da2bf10d7f4360a19e819f4067906bb01a644e7658d20a68b66e433a029b80a720ffa199e8502d1e1e8d9646cba1b310d9aad54433d033dc19f40cfb0697834ec1a7c067c035e034e98724d9a81ff4366919998f0f892ab66693c9a1b501b4ea8fa6cb88c361b2fa241c5aa89fe41b2eaa5f996c0cccc3be4d9693c9c19290af2cbaa08e4b83e0a68853a053b814d1144c0a270288364f82bf0c4984e98d8926c8e0f0f47ed23df90f90857e043f8b12c8114d8a90afc078143e601fa81f0c87ba5990235fd0cf40d961b1b0b208204486d4039a0d8bcf03c1b411b4e86d1036a039780e681b9d43282194518fc0cba430cb3ea9b12a9d300f02ac8256258da7952a81e052e1a2c4b4ea705cc432823118188e065503f203f5d0afc3603429a2287c13de05345a6881ff90ce80c8e46c721b250d94867a067d833f80cf2068c034d0345c65ee0786428b0f8e829a227bc6bac0534567081ff90ce80c8e4513836390d9286ca433d033ec19fc0679034601a681a2e32f717f7878682e6219411ffe3410431103118188e06240312819500caa0eae03ac01dd41ddc079e07d701f900fea07fc05cf81fe5098035d5461b1696829a2d5bd143e053a053b8d6c1086435b21ae0810e80f0c851007c723ded204486d4037501bd00df407066b2905345adf0d6a43c3416a80b6007f043ff232391b1c86c9433d033ec0cf20d6706ad3535829a219e1ad5cd6a16b54053443c3216c0144e1ffa0a688514671d05345ac0828980a6887865ac6ab2090da086d246d3a1b441b4c06d4028801c100df206ea037a03e391ef68c36030b03d9d24c40a5e02a425dac4f3c14d14ab82724457b014401f1c8f7b5a0ba40890c2206d41a3487aa829a240090cf00e66439a21cd50ffc86d1036a036bc0a28051203720369c1bae078647bdacf5994b4100121fc354243390151420048678073321cd10e6a87fe436881b501b5e064a43720369c1bae0d8e4364a19e819f6067906b3835686a90354b1aa801e1923da857a68332c82197b28a9c0af010fc0fe1338d03c32b209707410c8239407865a9a81fc10b548a9e0a68b52e03ff219d00c948d8e4364a19e819f60679034d035682e56d4c20800857a02ad015913b1616420800857a68ff346002d60d34969a234fc03c32b2090da086d246d3a1b550da20da6036a01b580dc80704072f037780df20dff038d01ca80dd406f4037e015e86a2288ee4331049059e8ad41c0a9084a90870a24fd08b204b44e44b44d87c72124114be0530049faa8f1170e88de0320813f043487ab60af43487089e0d2c511dc34db03f82d3910da806ea06ef81c181c7407341981a11641f1cb4e9452f344d8248215212fea093f42e004b486fb81c000e600f8e43208a9190c9aa1a4431a84fc82ad02b391aac8d5a433d033ec0cf20d1616f7848a9a68228b87c7430d81ece8af61a5a01e194ab834c8452f0f8e82482d2e90da806ea06ef81bd00df40e56049fa1150391204b44477023dda354369c0dcc048e4477086544c281fc2690e113c1a550f8e8200212252d580d16467d81a681ab4d1fe14bc3488436a036fc0dd40ddf037a01be80e0c073402a42d2600f5484e1162c83ded0c2c126213cf040142482194530d49a9702940d0d5127e8cdf061b811503d5a045c425a2225808fc20be0e60d1f60800868c4347219e819f40d2f06ab019f03d743308102f346f433d019e40d180d671a3881fc10ab40ace42c8235695bde59d60c8233cf548d0d2f06ab0d07509bcb30831c121950fe104904375024fd68c20a5f047b061a918fc7be20a4c95ca0864043a0b95a1e190cf2867c428c816c04ab8067a067d0cf8d1a7606a206bf81a380d3805781a26030d87b3c12410ca289da02700d0b00f54b43d436a01ba8686a893f4298861a9186e0cdb517b06e6048f2233c1f1c9022152d23ded147e140209208dbf037501c18550a893f422a014c44b881172123e8490429a218440c4285390272213990992044807bda24bd1f1c895b08799022820021a201aac048a4567acc2089ec10010c4291f64927a35fd0aa20ab7220f125568150d7f4360a19e819f4067966590fff19d781d480ee007d0087f34018325219253142463e0af4cf9211ee12d21ccc87354368836bc0e080dd719f6854884ad258ec73341b790dc086d1036b039981c1c32990a910fff051707c58248225ec12ee24fe1976195a09208da74b9fa1b5009305eaa3998b6fa0920890702d8095703a029273481c29c990da804b106d3a7148e28270cc818c14d159048a270f410401442d10ec828c848c99d733b28326a13655fb45db0a05cb208f5b471407ff41379137c9088026b33a0823a82abc2c641001123e8461023102318118e0ee603bb02018080aa17a5c12b3b64382240996414b8250e088706570a8e0e82bd0cbf86748765a65facd1a0af4748a0cf2867e433d033f81b1c0d7b0324a19293142465e0b9885ce055b0b8d4567410010b9884ca04cb1044827d060c03c54495467288eae16bfa15e83a6c293d0d04173166fa8ba603ba83f5d671a05ac0ffd0534433a0893923940d8e4365247b50cf40cfe033c81a301a2e113c0244ab7bc169c1fc20a6885ac19b301f681fb4867405a70cc7c7e7c100509208651436801ba00ddc0e6619b4820bd127e8cba447f10898200a6fd0248417882eac14d16614843404378cd7866ac040059a988178200210280ef0a99c19ac02d3876dc15e865fc964e0fcc867402bd31c3833ca19f10cfc867a067d033f81afe06cc06bdb345829a229e82278952366410af65dbf057a38c90a5e0a1909b70a190a8e08012b83422f415e462a2ccce665214d20a68b329666706de46dfa1b440da806d0071f01c39422415e45b34265e46bfa1b050cf40cfa034601a280d32cbde14f4140b46cb21b310cf40cfa0344034bc0cf8c2760af2997a0af2968237a808a705cbab8a045f4cc4cd0b418142b4410050b9a861e0733a6bdd66a4387d210e2e5e1aec86bc433d033e80d10068e23cf0635141d0af65e450606192f057a3cbf04004273220e827241498275412410ca285a93189045462a72def0913057a392f057a5aff1fe40c950af60ed932f664b9125b0b8fb111889e309d82a28400924e6848e4e000e668248219450dd40e3a082fa16c816cc2e3e0b98865046c72b628364410050b9a856c53b08ad782e6219e50cfc867a067f034bc1afe0d7b0b7389be8b1132d7827d1bd28b0ab2d5868bb09d8a040502c57b041fe085c20be09208b964259174c8563056983282cb1091f417350e4007300f3e29cf00c801648193f05cc4310a30b8b164146589342e59353013ca1aec86bc46bda19e819f40cfe034401a380cfcb80a0800b2a10b990f0f45af8fda82e6a194518ce06322a39070e4ea70651464fa32790c644a060920865145bf817001974893f43191a0a82a502a58152e080702033293865d2ca64412a17860ca28cee033a8cba8517aa60826484e4941505e199452c98524b6868c433d01ab862b007a4427cb279994032868346261810cf461660a68b25f453d0c99c92dc12410dd4b6020a68b261425c83bfd5548a75757fc2728861b0f5e822b0c98064ba913c4346234790cf40cfe06bf81b383c1ab26b57fda72898df87da99300c9752278868c468f219e819fc0d7f03671e0d992fa30d8b4ac11586392325a1dff057e1544a59f829a2c9340fcca728033a0289c64a0324e443f8c7b43ed42cd816be97ce5aa8b5ae0b602ffb03ed2301863cc31ed12ae0c4900ca0b23b030c8c8d10d5c8d5e433d033dc1b2c06c03875065046afa1ac10cf40cf706bf8365d6ad41864123e8490432823ffc640c8b7a02e4a16d00adcabc7056f2307c0f488445032b236591b2e867a067b81a080d740449461b012441ebc8b7e42c68b89c08b888a7022a024fd0dd086e946eba1b441b4c0daf037201c103fa28dc6039a81239352e241a15de8c3602270c7fc15be84451713845c848fa19411ffe0611060f819591b2c8d97433d033dc0d040d6f06838114909220449056f216085b7410c82e0686ac467d01b040c428c1f6375140b46cb2365d0cf40cf706ab01ab81a0e06b00b81a10c8180c255c18ea22de863aa85b4624b0c3f0add04904577a30d8187e044e022922b7d12b60445049fa411822e4c6b80fb4b1bf4a05a36590cf4c6c60a6885140300a5f386032f7698dba307c08740c0608fa9703832825c0d3408355a6362867a06cb224a8328a38e80e685dc61aac0c06021d0565829a22b1c0afc2ce103f3219d00a28318c459b02cf81f6e989518ba04b3c3556272818ca089450cf40d7f0310a1844186c07a447af268d4d5c4194519760c1f065d27ffd16fe0445159e8b9698c0a307c4e500621436021b0519ee0cfa06af01b205e2a192a62de0fb742d40625462e81038436a01bf81c2e070e038901c540e40c5ce4e941006259e1aab061b06e087af489291b2c86ce433d033f80d100692035301ab81a3c31604219030d81ebc9a4337a5091f42452122508f019c40497a251856f416d833141844111e2b7e0da8aed63d0a1e9454c10528127f2a8a21c30400429a217310ce406740537014e414ee053c053d0502d1b2c8d97436621b350cf40cf7067d033ec0d0006880697834ec0d5c06be069f019f00d780d3a17f62c42d0a92054a054b83a5c1dac0f2607cb03ee80fc00fc703f322d7988f45b2d3c4c17251c6e8e3a436881b500dd006e65c1d04c002bf0c4482e1a2ce153a6027d84ea687a4436a0af1d0b6842f6145c1f060800891f4457222bd088c088e2e23040058678c2cd0a8c0a87187e0c3c91d9c30db0c51a1379106c04fa040bac3cc3d7410011cee30db0c51a1379106c04fa040ba3a19084cc1260800891f58722118008c2046204630231c1d76076a077301dd8345e8b5f52670400586d8628d09bc8836040ba109860922f922d5f04005869026f9109e0817420c830d809c009c72d5f04dc17db858ccb57c12410ca285b205b301d441dbc0edf079783eec0fe807f607f72c27416bc0f0644bf814640b928e37471d21b440da806d0071f01c380e60275702bf27448200a124161348827020a0221c0888049e073b81d580eb20eb645af0c26c613a0e7a44bf815f810fe045e4b86843093a9c9cec6118137a145c1d1a60fe8ece03b401e441f2e07d407d781f6516bc057e02600c235145c1f026116b8265faa26fa0e088706436881b500da0070e13a9a10c84eae04de44df2bf5477f41001123eb03b42190c0f860d48460023081188118c08c7075d81da81dcc077604030101409241a2f44bf82d7d4e3410050920a73b1822a25fc16be305c420a8105808c8046503ba03bbc60461de6609c30511826ac12c0802857e18252b36913b404110cf1078e87ff271413c701cc20afc70ca1f9c07a05aa92ad45597057e608d09df483fa26584dfc6f497fec1e000f0a0f0e0787a3bd80eb804c06033303614ce09ced819c1379137c84c01818ac0d50a325d5253382fd50787a28b877dc10050920b021420a8105808c00464023281dd01dde077957ea82d780eb8848c42bf171b980c0a6705faa078003c283c381e1e8ef602bf2ce1848382d7c6024300c42bf021fce1943ff938a08730436a015f810fe40c60800891f5801a118408c408c6046383aec0ed4a4ce2c662ffe47e72ab5010feab2e5ff40f1603daa15f966d415f810fe6f4a0da08da746d721b440da80daf072f01cd00e42bfba10feb5524e782bc83d0b0fda43f403f580ed807da076d01e500fd8074e03e683ed85f6a04de44df258cc0f6084fa17db81e995faa078144bf814657e8410010912848a4214820ec40bc10010b98890702d80bf055f8c081744d7017550998bf16132e07ba42930b20923a44046080085cc52ae0bee00baa89ae040ba3e19132ebdde0998be560b9889962e1d0432139d85c7c0f0294b204bf814645f4889f6027d01e990f608611083fa26582d8689db1375040042e6295705f2284dc041b0205d084c2f9204df81e99203607b057caa1330b5e41ee90a4c2a5a1f0d16bd0b99040042e6226e9109e0876441b810642e1c849042f1018380bd085714314816d0186c10ba43d821b500dd406f4037d038e81cac093f56fa85c98bb4aa5a8200214d10b98af2242190bd9514ee053c0a05a36590cf40d2f06ab0bd9c37e4bb7e0800aa510b9904004248214d10b98af3b176fa13040984098604c3839f80ebc0f1f03c903cb81e6c0f3b04f7810e80ef484c0179ea287c14de0a270288061081e7e878d478ba1e212e52067802d8040890a4c255c036a01ba80e0ca91e0ca0aefe13750400429a217310ca0854a054b0159113de0d56577e06ac8200214d10b9884c204c303cfd314689ef5df1053447ff81dc00f3007de0b95a27bd6cd410010a6885cc578821528152c07c90567a35590cf40d960a05827bd78941941183e0cbe0add06504ebd924f8200217315dec84c204c303c79784c28b83c6c14d15e04853c0a05a36590cf40d2f137705344328227bc13768d2f434ca19e819f40d960360ad5a829a2289cc02414d11ffe2edf03b801f405dd285500567a35590cf40d960a05827bd4974bb940a6889ef16c72da0829a2339819ce053c5d1906e406ebae0e887f2edc82da8316833141001123e85345757a118008c2046204630231c092c0e77075d83b380ed40ede077301dd8100c040502490a65d120e097f175c210c85d7a8672033a029dc0ef085195bd3292e16c702b390b988ab63c2905345714a287c0a320a2f03bc23b190ce828263bf9091f43282ba5137ac2e9a4307015400ac8972b421c810e05b268679451b028e80cf40682069d81ab82d8605765ba905cc4b95a19f919fc0d7b2d7904fa2bf12e2e429a2339819ce0674053b829e85ceeb9fe080085cc4328219595b340d964366219e819f40d56035e02b3d5bd82b3a0b98abd602eaa74f90b988d5b467f034d93bdc1001123e85cc47ff817380c1c0550172102b3d1aac8d5746ad2356d0cf40cf7067d833f80cf2069603588359c1aec06c506cb034181a1e0d5e06b301ae01a2c0d360a05a249848ca04de44df249482c66063c04d7a2658179c2dd442148215808920aee0244816440ae2846c02c0016105b7410010a68a92e4567a29e81aac86ac433d033e80cf206850457a57f8457417311aac8d5a433d033ec1aec06c933f105cc56d02355934f81ab2298a400a16b4a71a0b7262460dbc8dbf436881b500dd006e65aad0e27438a21b441b4c06d0037401b9570042d680b908e37471d238ed0da206d4036b01b400dcc06e02f2310f0123d0b5a5aad123f0dbd06d403732614970287a98248219451476051e0a910def1542a14a1554c12255bf8122a08029efe0921091e4f479efb82002247d08d208d6237105b80319058c849fa14c4e44c1241093005284b91063e05bf8b2e82002247d08f246be0aa205d5455d081782002247d08c2046204630231c080a049216e70eb78328219450c180c1f032b2333c30d4aa78465d214f80b880632199d091f430704101213c84a60893083a0bd12dc603bc216c0531229331658a7624183ea38a0a688674165f0b2d0f1e4a8b86ff412410ca28b6f5779040042e62b6a05b42867a0697830d8185e05d546bba35ed19ee0cfe0697019f82e560acf456722adc102e89af041f09bb96d305cad6d2483a90c1a760e08008acf4ea98ace8e5905cc820021731159e8ace42a8015456c1c760d183e0650433e2872919f40c2e3b2f05cc4567a15912e5685f2439505cc4328235590d58867a067d035d81b2c06c10310a18396b242add6c0c957139242ad882247f5449fc1001123e853447ff8203c08100440022081108110c092e073b01cf81d1e0e9603a801d490ea80eaf04f7ad6092ae26d48c1ca22f908a85cfe16fe0532031f067182eaa30b891d4307c54b6195a5a12843216ac8173139769e1928171d7b0c4305cc42e7017896a9ca97448f414653b8c95712c9414d10b9884c016a022cd85a8a075a433a0289c3ba006214360a33e80d90b50616bc05b003a6a10e839e4768c29a418385a522d320310a1b0119ee069e169985ca05a4490024d17030d83a142658272c14d10ce405390a05ab4891b2c9728433d034ec273447ed213c8550035727ffd0cf40d962817053442e6a40e10da8070e0390017855a2286740a05a1d691b2c867a03570b374213c2cda0e9b06214360233dc1abc109e03a6a5d3d153c2b7e0a68acee450f829dc14de0a27051301d690e78867804bf872ed59e417280307018850d808cf706af0b3d1213c47ee59c2109e0e9b0c1e04cb1840836a0369d6414173159bc940b46cb21b310cf40cfa069781ab80d7804de44df2b380b8742d7966d417310bcab312599cb35e145c1d160b988be63c79274c0b8689d50818c72e80b98ac970c430401439a268b90da8043e021e11df82e62b30c0c4286c04360a33dc19f40d5e034c826f9179e2b7e0b9885e504df234bd392a1a660b98acb80310a47d90d828bcf241905cc42f201794239e2b3e0b9885f205f310c682e621885249e8d7f4360a19e819f40d76034c817550bea137a0c42ac06030803358bb6c247d0b9886505648224b81d5c2c980310ab0180c2075220b988d7f4360a19e819f40d76034c89dec2eac17310ca0ac45162a23118188e062403128195458b22c5c026f226f90994b2020802887758b50400448fa14d10c22062146bfa1b010d82867a067b833e80cf2068c069b8359c1a1e069e034501ab00d6c06c808818205d449c04e00214821580b240ace5527a44f0090c85a0046da2518148c139a0d328cfa2525087b105f0534426481480137ca57b13ff129c42e6235fd57c843ee0b44059e03ec21f39548c86d44f272c4703e4214547bf428b80a301eda0800891f424b01dd4080a049204938b0cd1aec8d774b0a819e819ee0d2f06bf834b809bcac06135f053442e62194120fe05d55603235fd0d8086c14361219e819ee0cfa067d834dc0d480d96034f01b101b3e06990356034980d5004e0026f226f90bea04c905672159551c4865203080291c4e9a852e053da3ffc4acc0a9f056d812e90cc485a20c6105cc4328218850c200be60617152682e6a16880b3c07fe43f82a919576a864110c2a17e00c6a619a123e853442e6219410baa8c2e05f3013791a5e8699433d033e81b2c0d4f032b228d8146e29ee08008d7f4360a19e819f40679034c81379137c89ae2c19069909291103860f02658873c10011aec8d7b433d033f81a5e0d56033f01379159c9eba2cb30c9e55e30c9f864f2af0864fc18442b7417350ca2863e063fa72c82e6a194518ce063202f0a31ec65d417250b800b7f049fa32e92fea063221eb05cd439001cc0193c8c9f463f9055831f018c865d435fd0d82867a067d035d80d329196123e853446bb21af10cf40cfa035301a382278486a0a6886515593a32b8567807cc03f503c9c0ed8074d03ed03f5c13de2b4642bc0ad2056ac273815b7015210e088706436881b500df00dfe139d8a3000ca08d7606cb01959183e06214360a33e80d3204de426a058cc1f0c87b0463f07885143c9866461b85e70aacc247d0a6885cc451f814a0149c07a643dd218440c428d7f4361219e819f6068c069b835d80d50113c0497a29ed0a5804e014e596bc85fd8ad340a908a3f0294029380f4c87ba4308ab3b838321b500e600c9e463f0f868299030d83d844b3c5684054842980f868248214a0149c09560db724d3c45fc15f9599458ad09920d76435e219e819f40d3b034e030d8df0c12412e1a2753436a01c181c6c0e3a085ea2e5909580b7f4b912ad342bc047ec0afc0afb03e601fa81e4e076c03ed03f5c55e68bfb061b030f80f60962b4328219451aec86bc433d033e81b3c06cc032b232ec19748e66436881b780dec0704072703978193c8c9f43148abf00cc485b407c321904f91414d10c3c0a3f0523814880a9087ba5554218d030a414d113de2738139d899790ca0865146bfa1b050cf40cfa06bb036580d320656426f226f919760f864b19832e90f608e66452f01b440e0805484294029380f4c84c90f75057e1f6d2a8a436a0369c1bee0700039001cc0558c840142e6a15300a9a13591f6d040142e6a194538041aab154b232e916ec052a05cba38dd0e388e3b4368836980dac0dda073701b8012b4a1a6045f249c5298805e1442d026d809f806400a1d089713af057e03d32225c54e0275e180c1f6a0ca285b905cba38dd0e3886d106d3039981cdc0cba4295018c8434c42ea0ca292cf0d55832e916ec052a05cba15211c6e9a1c03688381c533c603c328c7008939c32e90c6405b80b130490437501be8127e8531022a09e7872f21cc90da20daf036801ba01b9e7ada5478853130d50df7037f027e8283420bd156e0418102f04f008b9068c5525a19e94e3c19e020048f7e473321cd10e6a86d1036a036bc0dc80da706eb8a97848f413e83d647bbc2484124138967be6185c5b4214bc257f02a42123921e01c1a4f2686d4037301cc13cb41308130c26ea1ffe0565456722a7c2d2417310d1c8cfa035e1c658813854883209e218328a8a9c3cbc2614465d21b990b7077f60dcc070e4f3504904328a1ba81c740734049fa498c2e4c1b910dca86d106d301c440e280581162f06d11cbd053442e6217380bc409ef14fe81de10ce82a08076321d91204486d4030c8a859209c8d7f433d01b1418f48b3b03b6215f93c9c17310ca0aa0e0828818850cac8bc711948d9686bfa1b050cf40cfa0c6081b20647c133053c4062c1470a14050cf40d46434b0365819ee29e520a9064614ed8a4e81d8c84cc1470a19e80d2c0d9614f10415153dc050146a3233dd4f2c17311ffe0bc7062f018850d828cfa147c01ad82d341a603146861a135f05344828a14880d80979d539b06c04fef0662829a214e428168d96433d01a88539aa4ee092088f6023e024fd4ab88a4e053f15f182e62a7104ff414d1183c04ce0290184086bf904e829a227bd4e1c2f38280410050a6885cd54cb03add5338299b42a0019e020049cbb43bc239991cce873442f1014500da20da6036a01c301bfe0da7039001785528e299703b62725c2e9e864942ab018e43c76082f476da1d91090009b6143d29730a691601142f215f80ed8961652ef299314c48a4cce5dc40091ccc8734439aa1b440da80daf03720375c3de61d920bc4a59a0920865147ff818780b9285c005bf824fd1974852a065d818c816dc0cce42b8a1855138c747a0a688eb754b92a5bd14ee9d760a68890e453b0488834421a291a2c867a067d033ec1aec06c106ad2048829a2a5690af0285e45130289c1d6e876443bc215e80ed8a92d4ee3053454998a53850bc8a2602880289c1d6e8ec643b221de15268a4e60a68a947549f81de1144e77760da20dfe143d0534475ba28985282961602bf076c824424424827414d152682927428803b190ec885cd42390781d123c86404397043252630534453ba8b283b22a4b40ed8855023f105cd53aba36b93d0a8daf032016c5945f0a3050bc40582143c014d10b9a86505480a72400c1c062146bfa1b010cf40cf706b383518520c863910e4017851c7ca224036883b6d0dc80b1f448f22dec08e40656484b8ec68200a12413d281e7c4f42a8b883b62a37051ba1e0707632a3850cf40d961471a14d10b9886c04360a33dc19f40d0606a3035780d7006990280a27f9137c8bc702f30316c0a401d17021c811242b8c41440c3241520b9886a206bf857f4280c18e546b4359d0d68867a067b835fc1b2e783651a48c7f076da15682c8417350c3c05e1471f288900da20edb4372038dc1c8e0e5e058fa24790c0c0b7a064fa16202e4c78502e6419e81afe997a4b8c17323d5a04014248278853d6806d40247224790dd47bf2127e847a105f053442e62339819ce0674029c8502d4eba877846cb2365d0d98867a067b833e81a5e06a206ab0361c0d6806bc14448175551280582062f892893c0e863913b91e3982e6210c809bc85f502fa02b380b20076c476da9d5d4ee47a160bc4286e143c027f81d8c84720f03a24790dc88dcf4368836bc0ec88e3e039905481414454ca099004cc04cb03b191d7e8472031a81498123c94b30a1105cc4219026f909900bcf026602658159e0ec6475fa1db108e40635029309d5d24d614220a6885cc53cf813004f2686d406d381b980e1c072003980a11d0ce8140b53aea1de10d988519067d09e590d78043213dc85d5941122a1c50809d8a0b9aa73c14178893c2b6417350bc405e1541481de10a300519076323add0998283103b62a0bd086412050911161609029e0c8200a5d3d4e780556056ba1580417ca095145e0ec6426618a9875ba66a90998643e0b98a7cc03bc29f7c1d6ea811024421a211a2c8d17433d033ec19fc0d76034d01b2823bc17560864161603b629d910b9a865042f1017852e9e8a9e030709f9d0cf4069613fe09fdd0d348cfb0364819254fd0192a09b827eb08ffa1925240426be314684cc04cb03b191d7e9727029309ca80a908c3603b2229783b0c194109b811ff433418c182e6219411b1c06494325219a0179c062a336f053453cd01db14fa08432048f2985008e40edb4e94a3b192e4ea5a6426481480c3ec15e83c7891e60ea891f682e629ec54f12076c53cb210c80af427b902eaa35d91aee867a067b834bc1afe0d2e026f21885183e63160bc410ba4314818d41d8c84cc0280a95ec4df417311d6ea7a2024421a211a2c867a067d835d80d3405d544df2178809981095217504320b0b09d4c3b6417310be005ce026009e213b1c9d5c123c848e446fa58a848f2237ce2f49cf064fc12410ca286ea071d01cd0217a8b9642dc016e53a8c170449fc9d5d3b8c14d10ce8140b53aea1de11b2e8519067b81ad04efa27501db7049053bd065185f304de93b9078850da806ea071d01cd0217a98c2172d06410ec904904b8d85c344ea6891e424721b500dd40e3a085ea2e59095404b2127f05793c790579397705793c8b0abe055f81785155c20be0a688a7a13ac940b88ee0d9686cb24770d17c100510f4087e105f06d4039001cc13a2442f849fc2aec3c6c86393c4f061009cd04014b65810f0087c20be132e04cc040ba26b82eac17354e781e7c464fa2b5d0ad88bf602f705e18b2505cd82002219c10dc205e41d48c1f3b07040046bda59d119fc08670437169782e6a19450c800c7e02f0a18c465d415f8967c18083ff418083f3430187c3412413f369c624b24271242bc043850da80da7037302479091ca716024826ff80a90976130c304904258824fd38001ba24da826bb4e1f177e09210401424829b8c4dde093f437421ba50dd48dd64368836980da806d6036f01b900e080dc6037c8369c0dea091e42472152108e210360417a7c3410b426d5427921385139e1172389686d406ef81bd00df40e564dd1061613cf26d54e4481150096888f60f9104904bbf01241127e86e84374a375d0da20da606d7838dc0e34073512bd030d83dac14d10ce80582135d89b311e3c07cc535e07ce8200217314d8484c2026201e681e740f2743caa2cecc0bc14d14c26a6be04f7a6a283ed22cec7dbc2ced309c100509208651511208a9c3cbc2614437221b990da206d4037401bb80e2c0738071d04385127e88f702e005df00b9284b442dc099e065d412414d26093f437421ba90da206d403720369c123ca6140238840d81f0c8b3b1f0f04014328a256c389686d406ef838181c740734039d043854ae48a3f029f099b144481e5e047b817004c2884b442e4a1b910b7006d1065d21c584ce608a6022c020bd08e299be0b9a86420338a17e42cd417350bc285583963261f13108995130d4852602948333c3faa85b413308997c3dd42cec1eeca65d0e5d06218328235fd0d80867a067b836581b3e0656460fa2e7848fa990516760f4e474f03b6c0c22062146bfa1b010cf40cf70346034dc0d3c092f422401399186c13820800891f42e621db00e9a07a64308818851afe86c0433d033dc0d180d37034f01aa81abc092f422401399139c84e05312a970d0b680571441f02f3c553c29590f748cbb026711f287eba2cec3f841fa916763f7a0dd086ea436881b500dc8091e4239011c4206c1eda209a1006123e85344328297042ede09ef12f989821146c0a3a03e925e79302a1dc83b8e1faa0920865152faa11c8123c86e4437321b440da806e80733024fd4b8685b8065d2333d2e3c971447b81eea080085cc432821528152c07c907df81f690ac88d564356260006ad497410920a5db049fa1ba10dd486d1036a01b90123c8471081b0f7f8e25a95c90da8053e0293061a934fe256511bba23dc4ae63dfe1e8c84560308818850d848cfb069301aa0ce7495d02a44809c2e641738e5dc8df0ee3c273c2a447f55149e7cf20a6885cc432822e98188c0c47075701dd41fae8c8e46c721b250cf40cfb033c81a681ab40a270200214d113de1eba0b9581379102e8856159d041a102f065043252192534848c56063b11ef8f1d9e3d8248215f83cfa92734e80a1b501b4e06e60bc7a6ff80dbc976121c51e3b0c93057e0870a1b501b4e06e6038702479091c84014248211c43896082f449fa217c0dd08569436882c3cd0a4124111ec0a5e23b709fe4bce86988328a14c84ae85dc6092084b20efe9c4b8f4a865186431ef88f96a16e0f9e417350be00c7702f0a323d0aaa0629162f065146638199858b4223d03bc19250c948639063b83dfd37e008f607a321498f7c412410a688650424c01280484a8ce60673819d014ee053c123ca94580ef007d803ff03fe81e7e075a03f3019591b2c86cc433d033e81a5e067c035e094d41fb4a537437321b500e0c057e0fbb87f242a4424790afc700a158e247a528ca8a9c45ee251d02a4291941efc88de048f21b910dca86d106d3037d81bf6172b04df21379099016330282a89a83dac1241095204ac04ab24b6846f816e446b6247a48f4a49e12570936811be091e437221b950dcc8dcf4368836980da80daf036e01be00e220e66038481c501cdc0dbf071d01cc80b0224e34248217350ca285b902c5218c818ce05c94f60232e90bc2853e04ab07f7048fe0cdf11b58c9e828021a891a8c867a067b819e41aec069848cb05cd4328a86140c9a85e1523f8423844161a0a197522a7117b8237c0ca2891e437221b950dcc8dcf4368836980da80daf036801b700e2c0dda0737036fc1c7407320bfa81521497c8b76065d287e511f486c60802865142e4a7b010ce021a610e7878d50e7424790dca86e646d301b501bb40e3a0bfa895a8248219451c7c8e3f511201b441b4c06e40382038dc0e341e99123d077207632679d30824152491a8e3e471fa1c810e4286d106d301b501b5e06e40382038dc0e3406ea06d7024793d42123a3ec086e443732373d3d2886d1036a036bc1ccc0706071d01cc848fe243d0a9104904328a12b00a5412810b931f77421f0fff07f781fe40ea4077003cc01f400fbc0ff64a05a36590d98867a067d034bc0cf806bc121b01ef111be918e0800a44b0b99040042e623ffc123c86e44372a1b991b9c8dcf4368836980da806d606d781b401c7c0e66036c036fc0e0c0e1e0399091140fd299f10b958175509bc89be44d719ef8248219453d28a43d02a4214a812ac23ba197505cd4328a33781974a09502f0a18c90c2c2378149c091e437221b950dcc8dcf4368836980da80daf06fb039981bf6070603990824c2a4412410a68865147ff88d91147e053e0254812b0149c05280295025583fb8091e437221b950dcc8dce46e7a1b441b4c06d4036b036bc0da006dc037c01c440e320e3e073301ce00db00dda038481c500e580dbf0388038e81c3c0732065d2333c475c8ac711f9a27b847ba1ea247e28578117f065147ff88f9847bc87d051f4a17250cdc7a521ffe07d04bfaa3be8328a3ffc0ff297f502e4a16040cdc1e94477b23db42bf1f778e4b9fe287ff83fbc0f3007de03d421ef10a688fff0e4b88ee81fec85120ff128ef90b1a23c005a3a19410c22062146bfa1b010cf40cf706cb0367c3e1c195a0d6a9c950d6d058102c522c590aaa18e2080285cd4f4a231ec0bc28604064fa17b817bc0424056b28990417c8ea52fea061e045fa2b6857f414d11ffe058111c083fbc0ff2075203b801e600fa007de03f721ea10f7887e944f702bd80b9a8fff11c9a2cec471e3fda1ffe238807fb217350b840b1646338178521de0c7b193d0bd6193f053442e6214483b3085ce0ee7a1840d01419453eee85c943370337d1b941dc80ef08534476321448eeec1e541f9e87ce03f803b6cee3c17350b148b16515ea17b8193c9eb442fc0279808028afb022e2156508181156438aa227118808d3546a208df02dc824792e8286e44372a1b441b4c071106ed01c240e28072c02c09c7182bf07e880a90a2793ec104014328a3ffc1fde07f903cc01f400fbc0ff643f722cec0fd288df048f21b910dca86e64368836980da806d00388838f81ccc07140737036fc0e0c058102a4215e44650082f42ab0162916ee823e21ec323e0a688fff118fa13d813dc07b243d42229c112e11720b9a86504328a3ffc412c8530052f032e90f648cbb05bb889640bc285f00e48112887ff81634444822a71170223e811f622f702a421f1545f8846e048f21b951b4c0dda0328a8bc9439e0cde19750651512308a7119748b7645430706512221b5008dc06e6123d22e642990891908dc091e437221b990da206d4036e036fd1564315833148a7108dc091e4372a36981bb48aae0ca2848e437221b950dcc86d106d301b500db80dda038481c500e580e6e06df81c181c740548515e27f25458a22c7065d28a7116ec8afe0ca28cae3ec50651466f032e916ec05c94593a2be8237152191510237ce38c17350ca28fff046f88ac519bc0cba45bb889640bc28c870f8b04015155a14c8448c840c022521ab8328a32e945388b772a430e664f3ca1b4411f406e4091d0b76453d0401447d016590c24237c0afc5d06080286515114012390dc886e54373237390da20da6036a01b580da006d906fb037f81c0e0716038c839181ccc0dda038481c500e580e6e071d01c98105e8cba465d8495444ea0fff03fca27882bf1fc987ff889cd0fa09fc942bf226982e6a895c44d208df05bb889640bc2856105c3059a852f09fa85bb07f250b92a263046f895a8217045c8248212a038e28b26112c871f918dc058c4667215d02acc44340c6c16321ffe0ac702c102d1d0d6a867a06cb05e84328415542f0c17310ca08c4606238c8f832821f241f7e0fc62f430651466f22418200a1c11207c1c1a080286515114012390dc886e6436881b500da0071606df81c180e200e3a0417a15210ce0059a421702afc3f94061e022e222f908982bfa42f41006438621f21102221b871f21c810e4286d1036a036bc0dc806ea06d71eb68200a3ffc440c2181510aa83cd0e4c10050b9a8fff11068883c41f217860c62212d0c9b20e60f5a1f608328a1b993d6886d4066f10d38f83881642a4412410954091e437221b990da206d4073301c180a90a05943c105cd4328a33780ce01eb4464f22fbc2cd411b8123c86e44372a1b991b9e86d106d301b501b5e0e3e073301b601bb40e6e038301cc843bc15220ca28b771975049042e6a194540b20cba50e9017850c6221a6464fa255c17ae520a0ca2a1854663152185bb152182e6a123942b41e1b0dc916e50b992199430b06400ec906d04f8586d29046284310802a19f4206011b8123c86e44372a1b990da20da6036a01b701ccc0dda06df81c180a90a1aa424821945195c05320f602255c08aa11720ca28cba45bb049c44ad418c4211c333a0b9a8640064f217e02874319828441945426a219b46571f6490a4286350ad418c90c0c86540fe088fb1f1d055a02c82359d0d68867a067b8355819ec75f60ca2a17c481b223ec0da80e36071d01cd0ac4442d82e6c20bd0b9290960da10651465d2237c1ccc9dff123d040150bc223e83cbc20be0802a169442d0124142cc091e4255012a008b886de437021b440dac0719071d95118200a20bd23c2241a0ca286e4437321b440da807190733038e8ac4410010b9884cc04cb90448328a12390dc886e646e7a1b440da80daf038c839981c740732065d22dd80b928b87463f818c8326c17350bc2a0da471f238fd0e40872145bb01b441b4c06d406d781b901c6e071a0375036b8123c9f0f091d05cd42eb0847841b4863105bb084b43e3c193641cc108e0667253bc0e6c8e6e4737a1b441b4c06d40374039680dca1ef31074091e824821945195c1f28466f019b80a9087064707a1b501b5e06e6038f02479095417263f4405484fe49f6087ff83fbc0ff2075203b801e600fa007de087f083e80a908704438321b440da806e8037307bcc3e2c237d065438f90e4286d106d781b901b5c83b61cbc87324368836bc0da00dcf0417a123908f81f160ca09d460cf9048e4f5286458200a39790e6486d106d781b401cb40dcf0417a123911f4047c0c8b04014328a32e91ccc8e67439a21b441b4c06d403720396c1b4e10360f10a12393c6a19160b9a865147ff824790dc886e546e72373d0da20da6036b036bc1c7c0e6606ed038780e6420ae42bc02bd80fd29e94466f032e9412a05e145fb02fb856bc194540b20cba47ff8825914bc07b2483e02ddc12b4a0a2104f87e982e6a7a51412a58b61ffe172b044b849c50f5084250308848550aa247da1ffe1f160c620604193f065147ff8823918cc205819750a0e49ec09fa846f824790dc886e5437321b441b4c06d406f3838f81ccc0dda06f7037ec0e280e6e03830152140e8976f079fa014830881885247a139a080085cc5035a1308130c0f1e03cd03ce8302a3cfe1ffe2014502b83fbc0ff207d003ef043f80af20651502c832e919761a0248f302ddc12b48445403f0fff029807c5829a27f250af009ef020021731409c854a054ba0059024a6fa90c1806110ffe07aa9023a0318e4d0621848fa1941146c0a3a03e9080d412b49ec04d3f819290c521ff3066723db90a1084c80274861087a34194516ec0cba42980f7f9016a1dc83b8e1e7d0fd505cc4328a809516ec0cba4667876610b9c7f7e12b49ec04222832ec340491e607ff818380c4286c0467b8725c1abc06b80325215c518ae2dba1ffe077803ec01ff81fec87e60fe4a15e03e5c85344328a13d813dc07b54ff30f5782dc82569088a1fff43088225c3d24188515be91f40d811ffa044b895a82482194516ec0957065d2275d0a64138a0b9885cd4314818b0199c860c02c621885221a0d7f42f0a19e80be043f60a640897291f0c5603161a028325219250c58794e3ca678f619ee367e39701942092084a902940247909c286e443688de78328a38e80e6810be0b9306e4071b83978123c85c942c4064d83030c9e82dc85c98fd48651848f252cc507417350ca29fbe45df832bc38a09c4e4e219f1e8200a12410b9a9fb0424c043852ec286d4029f07e6d0dcc04c602ee07d7c247419453f2a1f9b0fb9a7e880a909f60437221b9920b886d1036a019c01ccc603a092087064707a1b501b5e06e6038f1c388fbb84385389c06d403730717848f41005092085cd4328a1318131e04110fba214f83eee093f4870a71380dd08dd7436a019350da20daf06e381b980e000cc7071b81cd4091c850c065d22e5916fe241a092084a9025617418fb381241127e90e14e2701ba10da8064d436881b981c6e091e42c40b978fb222dd838045d063ec286d402dc9ec083730237c48f412410ca284b0025907d5d198e06660eff064d830f07d210da806e60398024790c9a858802e4a38dd0da206f803948627509e430ea0ca2861e037d039580e68073a0279032e9187419c608028da7037317ca824827ccd0da806e60247212c4096405484bac05c9824821c181c74054844b385c982bf1ec88f95a1b50e25c19450e0c073430c704904f10a7ad00da8091e42551ec08328a32e91ccc9f0b1ccf0490472f21cc10e6486d1036a036bc0da006e8038c838e81b9e091e4247212a83d4a54460c5c67ba0802885e120d06d106d3038dc0e34544608028490438221c190da206d4036801ba00dcc091e4247211c4105e847a046f893f824721b910da20df606ff1213848f27bb4247412393c0016622f0408de127f1eca0921040142e6a19410ca28fff02f8031dc0c7407ee432b223ec1976048e437221b950da20da60368037d81bfc0716071f039981bf6050d450f21785197484fc466d0166908600c6f023914d58f531036852714b78ee38fda847b011f0f514157840bc1488280414350a90850209f906514383038e80e680548486085c98200210e0159e883e137d091e4f52848e82e6a1b911b9e86d106d7838f80e64787a0b9a86d046d721b441b5e0e5e03909e1e847b1e6a8200a124111f479b23cd420be080284904328a7a3c105e847a047d024fd095404a902e4a15210ce02e1e1b9e9e8e46d78301c0e64327a08e2247a0b9a86e446e7a1b441b5e0e3e0399017850c08327a0b9a86d046d721b441b5e0e5e03908592864f415f881c41cc03c428c07193d04014248239990e688735436881b501b5e06e406d38375c123c848e4417a23dc08dc24fe0920865142bf049cd35561d014e01032e911ee0b7f314d0ab7159d049043682369d0da206d4037201ba8123c848e446f823dc49fc17310ca09e4702eaa35d90d78867a067d035fc0d98062143341e1682f885cc828b076482e6279050be21e3c3c811e3f0f0407788efc84788324c725c324c77d4328431dc18ec76623c6c3b6e0afc06d420630abb0b2108fa105f04904328a1ba81bbe0706071d01cd01974853205bf842280a9097f5127f0c77058f21de116f41e21485f8b9682e6a1c800e6005e1464f217a8326c17850da238fa0d988cfa035e16bc891d0650842f882f82eaa35d90d78867a067d035fc0d981d7c0c430a1f028c83add2c2c1222145c1d920c6a04720326a24790e648daf1b9f048e438b21b4437241cc1217e17263bca976f060f9a0283282287c30081df30ecc21948d01417310ca09a024c2c018400cbc064a46c7a33dc0d280d4602800267817cc26ea0b98862146bfa19e81aec05d5429a2289ceecc77643b309c970cd6064982e62173834048c1f02e6218850d828cfa036411b485e39daa82e6218850d828cfa03640192517ce1d22249f0400448fa14d10b989d8e4220822181d4e075a433a076a50b9c1dae0310a1b010d828cf7067d035780d900a270328268090c948cbe0ae106504bb7868090cbc1c970c9505344ed0018850d828cfa03640289c0ca091833b31060e029a217310baa8d76433d0289c30b2680a3a1474520d98195a0c321d9002e62493d159c9d5139ff055a0e7e9d6082e6219410c1075ea109c0837102f0d964366219e819f40d56035e1c9a833ca19f10cf40cfa06bf85be8310c5cac56741941183e5e860b989d3d0ea90759c3ae0140b0310a493d1afe8ab621f705cc46cb21b310cf40cfa06ab01af0159c8ab60bab1d614a05a36590cf40d5602a80acf82a811f68200214d10b9886740310a493d23ec8d7f433d019e41aec0ab602eaa15489ac47510ea6417310c1a05e405e3873b8567c307c0c1c05cc4328217550d788cfa036617a182e621941185c05f20567248f06ab42ad85674173139c8940b46cb21b310cf40cfa06ab01ab80cf806bc0b5e210010c1c055002b2215d808500adf420c88178818a49cd0da808df06d381b983122705e0a6886740e8e24730b95c247d094211260ca09d0a0e8a21948232e5cae123e8fff04a70b6e82e6219410cac9859433d035d8318205d54325243e4828c17311b2c86cc433d033e81afe0d8e035e0450c310c40c521e0123a0baa90fa1aad05cc4328273c80baa8d77435e233dc19f406c60366031e8e72c17310c1a0bc709050c8e8328235591ab4867a067d836580d92065643340c8e889c0c8e8200273350832083706178186439a80621436021b0519ee0cfa06af01ab00ac8857615bf05cc4e68818382eac19410d788cfa0366123a8e6523559392a1ab208009cbc02b2210a0102e8679433e219f90cf40cfa067f035fc0d980d7b38c905500e5b21941183e0c2f030c9c9f82e6218851afe867a06bb16bc8200a1735123c86e44372a1b990da20da6036a01b401c7c06d8038101c18105e85e142a4244142124724032b414d1144c053445138f0f82e622b3d2bf62b3a1b1c86c8433d033e81aec0d9603609c6482e6236590d98867a067d035fc0d7843a2092085cd430f0170412cc186a0270985582e6a19450c4c0c4f162d040142e6a1878105e85e1427e0303838e80a6744db050e826d010c509e22fea080285cd458b216290bdc1c6804ad221180ae415660ca28cc705270638861705d582e6219410c320c2f032b241442eac12413896093f43742375d0da20daf071b81cd4172e8b964e0d8651885ea16e065d41735388a194609208e5e4e2190e28200a369c0dcc048e448f211e882541898189c193609208730439921b501b5e0e3a06e782e590964123a2f32195a0c8a1936207e247a386a17541e1f0a2e028c8efb836a0730824821735177605de07fda1e150cf005b00818a1b501b4e06e60247224792f1e9c02036f21b810da206d60374038ec2ea024fe0b700588065d219b8326c5e3c247412410b9a85d902ee01e811dec867805ad040e124e686d4046f81b98312212a80247222f9096024fe0b5206410b330490425419d6836881b78bc7c124124e6848e425485e3d0ca286e0486921b580ccc43d20da006e8202d054a054b056482e6218443080862145e7043ec6bfc14d10b98865046230311c0ffc8648433a11e28ba9853482002247d139c84e4422084e08c1a815212c168e0e445381b58cf1c355923865cae1c6e90263439040142e6a40e1259e1aab036a0369c0dfc0700070b81c380e240715039001cb80e601b824dd626c28080285cd4328a32e90a640548429404348117c88bf4c1ca229c09d009cf02630263c0bb205dc0d67879482482194537389b9b065d214c80a9092c60527024fd0dd086d1071b82e590cdc06350c9b1b874d8d010050b9a861e02dc018c8172e871c471da68711b4c06d60207017641b6c0e4f073701b800c2a1a0a269d04904328a32e90a641b770a9104904328a6c38366e0cba4667814c80a908a3f0da3a6da436dc871c471da36980dac070203700295912ac22fe09208b9745cb212b00b826bc6092092c60527024fd21a406e8495f822fd0da20581036d038dc172e85b40200a14d10b9a8b6f0226a103808420846058ba18a418de05e14ba783f691fae07cc03f50442c0ce8061124730401424821e240f4c9a1c05cba2e5909580b7f0869022f9117e88a70417a21182ec44d3619761b33346f0bfb02b6110b8200a14d10b9a84c504c781e401e4c0f3703cf01e250f4089ee033a018080af206110d3f818850c948d7f4314819e833d4078c452785068248216e8172e8e37471da1b440dac06e80370022f9117e84542281040142e6a2718360e9af0426282638d62c19451974853202a42149834b087900d75878c8200a17350c3c0540033b040091cce9a2e46d301318131c05dc037c81ca89a94691849fc687030728b97436f24114d07c10050a6885cd4d3b21314098c098e04c783c981e6e079e0208817640bb8079443c4a2d5c207086d403800385c0e5c073004f786b3c0f408674346d1ac535710651433c04b3c35561ac5065d26ae00a641a9e02861aa48248214a40b70183505cba38dd0e3886d106d301ba01bdc093f444b84ea8248219451974853205bf81521172c8528071ba43480da208be437417a7873321cd50da20daf036f038dc1bae40ba158c134d42aa06a500c9a86454328a14c819b6066e04f322e59212c1be20ca28a5e063f18678248218780c640b0e05cba38dd0e388e3b4368836980dac06e806f70393c0dc00614045f222fd13ac845404ab093f82e6236390d90867a067d035d80d820621430716bc8d170400834b08b4e0d1e068ed34861a690d3582d5c0b583f6a0a68867434d10b571faf05344d30236390cf40d760d1e827bcd12c2d5c3c0c1941348486bc467d01b302f428c560301064a824821945207092cf0d1d01b5019748da70299068700a908b9745cb212b00b8210d2049fa60e40dd08a564368870185ab87da82e6268f40c948649431610f88d1885cc85ab87ea85ab8fcf881c21b501b4e1a1c30870602344b07da43d222d5c0b70623617fe05fe0bab19231d6f0e66439a21cd50da206d406d781b781b4e0dd72f311a09462b019290d908cfa03608307cb5dc33e80d1c44f21c6e8e3b436881b580dd006e02f31055405b78575871b8b97848fa14d10a6a0a5b33db04904328a2dd80ccc1835127f052a30d706504d01218b00c948d8e433d03658bd0c17310ca099f7032b236590d98867a067d036380d78176e0c9305cc4328230b80cd005d54ce786498b95813304df4265c40bc16d4331427dc125e84690a01065046bb03658c53c1001123e846104630500837008be824822d6824e69038446f81b500dcc048e447b06751127e9241200504aa0bc208bf846f8624427a022fa1c7c86d11c8f10f61aed091f432823ffc146e0926024a012e8b92c247d0ca0851c13ef091f432823ffc0948092f451b85c95090812ea0b988d17467f017c40d9419260b988650432b236590cf40d7f06c7019290c92990d42fa17f68334065088c306508200217313150994142a481d280ed20f2607df810180ba0199a489e21a3519ee0d2e31bd053443282627d13de194e462b0658032fa9984032b236591b2e86cc433d033dc19f406a2069701a80135e901442349227829a2194114b4066a04d7a192521ec1a5a123e85344328229ed0d4c8d4e46a7a19e819ee0cfa034601a400d2c0d3f06cb035180d3206c804d7a27dc0cac89fe4812a1925090a04690334824bd08a2257e123e85344328214840a4004fe03d22655d32ac614a2ca626fa0864043a03ed22d5c0afc061a07af26264c49c19410c948d8e46c7a19e819ee0696069f836581a8c09af44fb85e24894464600c948d8e46c7a1b290cf40cf7067f01a300d2c0d3f06cb035181a2e1255020021941323e192304fb843f8324884040c6a25e240cac861a02e622f984d7c6374c76c1001123e84610231090f829a214e0323698bd321f09f7089e227fcc6a41001123e90fe0c7ca118408c408c603b90641c1d8c85150ec905cc4366233e80d7805d545e396bb829a2194118ac18b904ff214e0121e8688468ba19e819fc0d7606cb01b28c53c4954080098d20c6a0637431da913c434725c0919f4084f0437149f8200263a1109e04290b0009be82002637d0cf40d2f0812a21b82e5808174b7c89af834b030d84d7c10010b9885f408e6026b80c9288174364a21b890241d150a2a3a1e080085cc462b018b031621025442782f980b9885d546bba33dc1a5c11f2135f0b9645cba1700b52c17310ca08d7606cb187e82002247d08c208c613fd06504351235190cf40cf706bb036581b1e629e0ca08d2f434d219e819f60d7606cb01b24c53c18b0bd044954c0ac61d032b424fd172c90960dd1053444f789ba82e6218a8bb741f050a2a1ee20ca28e66039c18318c1ca1b81312286d602dc90f48b9b21700909440c523a460e60dc090d2436b016e087a440c5172e86d4071da369c0dac06e0307305cc432821a391a3c8cfa067f01af00d9c111b0bab05cc46c72363d0cf40cf706bb035180baa862c13ff05cc4325219250c58063a0bab040042e6226180f34605616ec333a0ca28706039a060602a4437dc0e0004fc0a190cba4533054888710704832821a311a3c867a067f036380d9c4642302819420ca08660065f91e384f3a13c90bf418720cac8d974367233dc19fc11d8068f092f8328a1c111c1e86d106d7839980e3c0cba42dc0b97830898408bc50d968310a48f4272419e819ee06a60352814b853dc1005117c97420453882f8298811500a909756117d067119750534432825ca513748d2f434c219e819ee0d96034f018680cac8a472df70651437221b990da206d40377039980e0c04b442a4217040a5232ea2f248b5a2fe110fe30210d7f06c7018850cbc192a0af260160e681263217b049043682369d0da206d40382042f509581522137486504697a1a650d34867a067d033ec1b2c06c10364818850c94864943341138869789ba8248219450958052a095a05c9824825dbc2f920f174bd205f54091c86e4436881ba00ddc0df606ff03968127e84fc029885f700f2a85c02f57065042c681e350a1a9768431c8333c8d9c1005092097a50bbe824fd0dd086ea436881b500dc80da70825091e8200a12412f7897a50bbe824fd0dd086ea436881b500dc80da7080e091e824821945091c86e4437321b440da806e80377039980e0c093f429881521149e0cba42e08115025a412411b7e06ea26a30454127f05260a91047c0f1b0c560bc4a5e783254186432b419290a028d8f467b8d468200a217810b413d2183e188608028490445f222fd114e045424db0c360f15048e448f21005117c88bf442d01084417c19e8351414d10a240c56029109ff82da066283702492c5cbc1005091c891e423d101c84b3977c847b078d82482194509620a66024721b910dcc86d1036a039981c740cba42dc05c98513853482f885d5832b242642eac1498270c1e990a4c1eea0b9a88f60286a285d17ee19120ad2974f158d04904870a1b500dcc048e4259012c4172c8548438f236bc707c38390dac1b820a2c1f22144e053442880f7e82590b9682e6a15a517de15b2092086d046d3a1b440da806e4071b81ba8123c96b9172f0896117f091e487810bd824821b411b4e86d1036a01b780dd408bf444b893f8248219451b4e9212436a02dfc0dd40734085ea498c49fc4ce42004100108705aea13ec1e2213ec1d0213ec3afe13ec3d1a123e85344328228d80fb0867414f704004433010d840bc585cb15c1b910dcc8dcf436881b501b5e0e3e0733038e80e64593e2bf2205e0b6815c60c22139a17cc17560e18870e470f21b440da806d6071f039981c7407312c9f0c060acb068c4347219e819f40d2f035e058ac4df4184027241b30a05c33d919ee34ba09f21230031a850682e6219e50cf8867e433d033e819fc0d2f06bf81b301af609be4a05817550bca18860cf2867c433f219e819f40cfe06bf81b301af6140b21d1070443832383d0da206d406d7838f81ccc0730038f164f846d848682e621a112bee867a030710fd82e6a36b92d6e8daf03020301c0e42178609dc099609c905cc4328219590c2004e444cb030bc2eac15e4310c10d440bc12a849fc4a145cb41b411b4e9212436881b501cbc0734094290bd827d027d83d0c13e83be419e50cf8867a067d01a200d1c46e6132c41fe127e8b7f24c7067a0d6b05344328219e50cf8867a067d01a980d1c06cc089e0502c9c8419f840bc13e87b3c13e87af427d877bc10050920963c049fa1ba10dd286ea46eba1b441b4c06d406d781b901bf40704071b81c881cbc0dc606f3037fc0e340da7039001cd40a9096450417a591c2ce04e0a274e122a1aec9629433d011a8927419452cb08cae06330199009f416680b280b9682e6a16a4090416610326228790bf026de080285cd4320032580bc284d202842211c5efc215840bc194519748c7e031a816b0326c1229274e1a6a0c8043fe2b2c19360b9a8b5e05cba2e59250a8c07030205e1831a05e182d8011c048f410050b9a8651426281318131e0506428623198a50416b0af8c1b4437641a310d1c867a067d034bc0cf804de42002173109ac108802eaa494840bc19002f0c30782eac173117fc535a123e8d76435e219e819f406880347160482002173110ce086e040ba48550cfc8bfe0300033f81af6175619fc35ee08743ade0ca08d76435e219e819f40d7f036601868247c42760994205e0a908704470721b440dac1271037008bf8497a44f008f01226144c14d20d3493a70913089f2bf90bc70c430446102f05e402f905d5844f092f861b0f5b834221a190cf40cfe06cb03618a69c53810af010fe02e6a55650a9205e0074b01da80f2407ca03f081f900bb00bb70abe81e012b2a07a54ad6015210b7215cb432081f710a688a2602bf03ed90b3c043a0603013e81ebe94080308815682816493e2b880c9e472fa36981bb408b6023a095a8328a18780afc06064723a1c950e4c86d1036a01b581ccc0e3a0398817250c9a8c66065d22dfc0dc406f206ff01208143c84fa136f061e038221c191c1e86d1036a036bc0e320e66039c01c940e60071e0acd817252b2e153e193d065145bb032e918fc556a18fc0641170f06514ac3231f80c8209f602a421c111c1e86d106d781c641ccc071e065d22dd8a88c56112a6a1cc2193c861e04fb015210e0c86d40392953e846f024790dc886e543732373d0da20da6036a036bc1ccc073806ed0393c1cdc070603990152113ec0651430f0558118fc0cba463302dd8199c895a457306158328a193518cc0cba4aad022d84ad417109adc54400b72555a21de327a080285cd4328a54f5098a04c604c781770296e89070a72a1b500e6814e84368837e81c8e0e5e02832319819748c7e064f218780afc181a08029528472f2397d0da20da6036803768a93c1b500e0c09f60a9105cd430f019002a4085e14633038f9193e86d107238606831a95188a91082f826f21959236034be23dc1a3211cc044a12b505cd4328a31f80c800cba42f0a1cd10da81c822174864d436a031f80c820e36071d02e1c2e4c17350bac05d9031a054200c9a8c7e0a6914ff8200a39791cbe86d106d301b401bf6082f447314d48200a17350ca28c9f484702f5c29de082f4473014211bf486fe436881b501ccc0e6f2451065143682369d0da206d4039b01cd0914437f8291286410a190dc703800285d0a18864109050401424821735297684c604c785205296e858d0483948e830005d58417a13482844502c310c17350ca28b76065d239990e6886d1036a037e81cbc072002f0a18d0a4f41b5039a41945217a8b97436a038dd217486d106330399865d4100528e205b90a5810bd877b22378123c9486484306e582d802d783c0c1b501b4e082f44730112812b486ec46ed21b441b4c06dc0374036f80e0a08ba499d8455863f0cba833e08178200a12410b9a865145bb012a80a1084d205eb820bd0c988da7463f01b500e6832ea24c6256a291286d106fd038dc207e521a0dc40dfe02410a178200a1735098a098f0a0b0bd608490401424821735098a04c604c781e590c82050c46ff21c010da206d406fd042f50954141608028490429a217351ffe054902a6015340bc00e9603b501e480f940f9707df21f840fc407e403f282078082405d805db84aac0f009356433c0500509ea09f6027d01e951ebe8a260a1903ed916bc0569438621c350e1c86d106d301b500db806e80733036d81b7e0e3a085ea2e592874849804ab925c824821945127e896602e0822e9197485ba089b04904563810e8180c14080a0585071166c059e095401f710c6a10b44320816e40c9a893f472f223fc0b8006d1038b059a8200212410c6a05ac085a24aa00b72093f44ad82bd80c22124f48fb242502234842a02a88817829a2194119cc42021b2c86cc433d033e81a5e1103426509be89ac83ed921fc13eb029a23018144c4fe6247e32ea0a68865049e62339819ce0a7a032b236590d98867a067d01a200cf8113627c70b3602cf040e10fb886d4031a819040e601936091488cf02d6040e1259e06d4037f01cc027ac853e031a819350a12283a0a908a4e052784348117c93cf255313ab0921045409e3133b823c092f89b604e05275c8a5e09e304d5c931419450c3c06e84374a375d0da20da606d781c101c8e0e5e06e3037fc0e6a05484527832e918fc13af024101435140c06060c9905a9257f049047afa4e98127e86e946d3036e822ac33ec68b4247d0a688650425002938271c08bf444b81e950c220af60310a42441afe86c2489e024bd0cf40cfb0296036580d500a7b452391288328a1b790dc086d1036b039981c1c0e3b02a4214c019748b7602d60b97824821945117c86de437021b440dac06e8038c839981c1c0e3b049fa29380a908530065d22dd8172e85ca42d48b8782482194514be135702a42293c26b408be436f21b440ddc0e66039c049f5197484b2063f01858338c1150954c2d789a6c2adc40bc16b0967c14d11f9c8674028a134a830e09e6849fa115045f4492c3704113445fc40e10ad286d40e1d053444f781808265c0fb6499921b440dd00e66080104cd50da80dbf038304aa509f41262117d086e04338487d2398205e0c3c070e0392932f830f01c301c8e06050ad5049042d1010e8255284fa052f04c61150c1002473321cd50da20daf036f0375c117c88bf422a024fd09500897094d87a5824824b7125ee8454045f21b791b7c86e04368836980dac06ee06f381be01ccc06f106fd838381c76127d42a4223b80964052608e104acd0b9484e104d30233c0b0c04f242850a0f824824b940a909230038221c151c1c86d106d301b580dd006f10370024fd117e84a8044b84a643d2c1241149c0526049fa1ba10da206da036f04a4045fc1241258c12cf02a4229380a4c0a4f049fa43480dd088bf436881b6894841c111c1c8e0f436881b581b5e06e8037001c788174124109300454045f21b8121a486d624ed065143742375d0da20daf0382038dc0e6a054845cb2293c16fe32ea0b9891ed0244219290d109127033d046b087ec4a0109f40c361ebf061e03742375d0da20daf071b8391c1cbc073505cb22e5d0c0c4a160c2218860de00dfa04d3014210c52064a4364233e815ec061103608621856d044d894501521248e8a160633064d8328a293c0a080cba463f064d8328a327d193c8cc603370cba8239127482a42140850bc1945117c84b44370217040dac0cba47070293c2a442d68123c90f020710401424821b400dd0082f4225093f836821b446fd410050da40dfb0417a10880842141616ec32ea09208454052f024fd149c1522097429ee08aa22ea123e8534425c025b8497c1b910da237fa0b9886080ca10b07154f04cd137d0cfa0d3305b9127f10eb0c43068809150b5702ab0569836b0e3b869784de85cb2170049fc12410ca28a5f0298024fd19748dd746d7873583688e66830806568824869e833d03658183e195a0ca0864a46c72363d0cf40cf706cb0367c0cc4195a1bf48dfb4368836980dd00e6603828417c8e84333865d4247d0a688d964367219e819fc06a6068f121a8200217310ca08817430411338497a14b053dc474453dc19411b2c44a208009094102f04fc0a1b06d046d3a1b440da80e37039a1056867d01a644df419410cac8c7a46cba33dc3634345919f6069a137d0d8e433d036588a0c19290bd08d8f467b8d7e87ff81d350afc1d4a15ec060e0567a43a8310c33dc6af411d049fc19410c34107f484c8656833d0d7f86c721b290cf40cfe03460345c2278122a0b9885e602f20192921f218860da48da61b8d0da7105f064a45e709be833d0688849fa152121801ba20d1206c606c78243d0c92847818f506d41b4f09de09bd10020a910d5b467f034d84df419e50cf446da0b988650462301dd40c94913646c7219e833cc17310be2064946c721b290cf40cfe03460345c22781226102e88ef125f05cc46c7017c4324c19250cac8d8e433d0d96840ba11e008d024be080085cc4328218a8178e05e605e7018b0232e113608c7245e0102e842a02b3235591ab4867a067d836580d9246420ca08679433e219e819f40d8e0366019250cd0195a0ca09182433d01a301b2c113c032b212251a2e8cfe0365019a0324c19410d100d8e0244a192522788668068f2195919fc1b3a22bc116b08b9a19e81aac44de123e85344346044f0125e84ae053da44fc6a7c14d10ca0896f0234012290d10868a433d033e81b2c0d4f032b2335c53dc247d0a68853808aa2251c094a048a441fa1a2519ee33fe22a4057a0c43040046bfa1b010d82867a067b833e81a6e069e06a381a2809c00525424521070272c1929178e175622381942089824fe19f406ac226f041e102f091f429a225bc096c24be0cbc195a0af42b3e080084340437881782e6219410cf2867c433f219e819f40cfe06c701b301af6447a0c34195a0b98865043442345d0cf40cfe06bb036580d9405d54325218680c54195a123e85344838824bd12de0489434421a290cf40cfa06bb036580d82422e0b9a8bda22110c0603010fda887b86c182f70cce833d019e440bc134809a2295a0800867c034c8422040bc136450f427bc29a435d82eac1568567417550cf435da21c81b2218ee175619f41a2a0cf4363a184e333a1c762e5e0da806ea127f04b0117506d40dcd05cd45f7017d8338c215c45f42b390d828cfa0d59104e0bab09be4310a1a6519f41b061c6e9045127f04904328a1ba80e0c0e3a039a042f5127e8b9644b3817040a908666197506d4038305488248219450dbc86e0436881b580dd00e66071d824fd197485c1172d0ace426f2356d19fc34da0da836fe0ce032ea0da21c120da838ea0b8232ea1c74073408010b9782e6a1c800e6005e14326a2fb864fc10050b9a8b97471ba1c711c7486d106d301b501c7c071403980327d0c9a8bee02f0a15300a9c1626123e8534453da12b82434154056fc14d10ca0861a08400621835e233e8366414884ff41b4471bc18d4763417310ca0860820f905cc432821820838c17350bd205ec193f061a210b08f7053304b4826a84de86d3071c86d30dfb82e6219410c10107f482886568673865682e6219410c10418e0b988650433ca19f10cfc867a067d033f81afe06cc06bd906682e6219410d18868e468f219e819f40cfe06bf81af00d9c061a032b241440c301756123e8fff03e8092f8248212f0097c24fe0dc886e6436881b501ccc0e3a08010b96863385e1848fa1941092c195a0a688ce7030686218307062182472247911f40471105f0cf70d8108bf449fa1b790da21ba20baa881746bda33f833f418382b7412a85cbc1b440da806d00373020bd11f4123a0e6810022063040146d381b98105e847c091d0dbf0375038e8117e88be424822e59172e896604ab893f852f893f836886d0829a2289c0c0426fa08028da7037301239123c847c0238082f829a213d84efc14d10c200a47139d093f4453082f829a214d813ee27fa0920865143750376c0e0c07340801015210a620532049fa32e9112e08de05bb095a8328a19d819de32ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21765 25860 == neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21765 25860 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 77, 79, 90, 111, 113, 145, 168, 193, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b38 b39 b45 b55 b56 b72 b84 b96 b103 b106

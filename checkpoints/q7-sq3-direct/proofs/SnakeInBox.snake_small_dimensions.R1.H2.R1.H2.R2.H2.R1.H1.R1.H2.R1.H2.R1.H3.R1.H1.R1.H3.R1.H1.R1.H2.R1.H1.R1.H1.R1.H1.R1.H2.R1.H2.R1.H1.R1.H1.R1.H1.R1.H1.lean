import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^562-1)/3)).log2 / 2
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496351235))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 1089541) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 91819355463811)))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981)))))) (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 92918464454791) (leaf 110510650499207))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001391241) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180))) (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 1155085) (leaf 42333143932933))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 119691183188135269071143044) (leaf 43432789794823))) (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)))))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 114910844559501)) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801122309))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 47832447000599) (leaf 30238650327047)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))))) (.fork (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 100615582834823))) (.fork (.fork (leaf 100615985488007) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 86441664369572614550765582) (leaf 105014032031895)))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (leaf 35736342749209))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 99517145063557))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540203047) (.fork (leaf 88859811120685952352403462) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160291368085226799238))) (.fork (.fork (leaf 1384489) (leaf 26940786663461)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088))))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128104447402149) (leaf 128105521160329))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (leaf 59927477723173))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (leaf 130303739076749))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 106114751733905)) (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593222676) (leaf 131779851142528144019587220)))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 135801968418983)) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 35737953443865) (leaf 106115288719541))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (.fork (leaf 67624059232283) (leaf 67623924949019)) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 1548349)) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))) (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (leaf 4362543153))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (leaf 8657575969)))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))))) (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))))) (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 137221566992417901101244610)) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 44535120453641)) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128107668906121) (leaf 137825513366366805143617672)) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 44535388872717))))) (.fork (.fork (.fork (leaf 51132727140365) (leaf 59928551661581)) (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 1695823) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 100949364644899552838074382) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)) (.fork (leaf 123709085573265) (leaf 132505178595473))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)))))) (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 64327672045589)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 52232641470535) (leaf 47834326425623))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (leaf 48933972287513))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026649)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 1794139))) (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 1826911))))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (leaf 140202833862863))) (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961617) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (.fork (leaf 7181475939) (leaf 6913024067)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15772459235) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (.fork (leaf 57731273482311) (leaf 61029808365607)) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526599)) (.fork (leaf 1908841) (.fork (leaf 57731273269289) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 136905372803303)) (.fork (leaf 132506789404873) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136905372803301) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 147497805479605312215908520))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68726792429645) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148706731317236538923385004)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291503)) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (.fork (leaf 132507057856721) (leaf 132506789224625)) (.fork (leaf 149916247450678124873384112) (.fork (leaf 1990771) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 2007157)) (.fork (leaf 68727329300565) (leaf 68727329300533))) (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389300)) (.fork (leaf 112434528969722038816768052) (leaf 139104933028053)))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641074869) (leaf 2023543))) (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))))) (.fork (.fork (.fork (.fork (leaf 136905641238745) (leaf 136905641238713)) (.fork (leaf 136905641107641) (leaf 136904835801273))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8389615723) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8255332443)) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 16846315755)) (.fork (leaf 2072701) (leaf 68727732084829))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (leaf 139105067245757)))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578693311) (leaf 141304224686273)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956250817)) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4243725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (leaf 4292891))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (leaf 4227369))) (.fork (.fork (leaf 4260137) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (leaf 4260143))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (leaf 4292945))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (leaf 4227433))) (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4243837) (leaf 4211071))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4424073)))))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (leaf 4424081))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (leaf 4456857))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4440477) (leaf 4407711))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (.fork (leaf 4473253) (leaf 4456871)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727)))))) (.fork (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4473267) (leaf 4522419))) (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4407755)) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4506063) (leaf 4407763)))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (leaf 4440533))) (.fork (.fork (leaf 4473301) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929)))))) (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4506097) (leaf 4555249)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4473335)) (.fork (leaf 4424185) (leaf 4473337))) (.fork (.fork (leaf 4555257) (leaf 4424189)) (.fork (leaf 4440573) (leaf 9663807499)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 1335307) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12214255627) (leaf 1531915))) (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307))))) (.fork (.fork (.fork (leaf 1794059) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 876555))) (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1990795)) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))))) (.fork (.fork (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 131951059927056) (leaf 9664618512))))) (.fork (.fork (.fork (leaf 16308633616) (leaf 10200743955)) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 1531923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (leaf 1597459))) (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 14227767315) (leaf 1794067))) (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))) (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 113259898847256))) (.fork (.fork (leaf 116558433779736) (leaf 10201292824)) (.fork (leaf 14698086424) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (leaf 10201489432))) (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11544059948) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (leaf 14228414548))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (leaf 1925283))) (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 113260972589096) (leaf 116559507521576)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 113261241024556)) (.fork (leaf 123156845821996) (leaf 15771992108))) (.fork (.fork (leaf 131952938975276) (leaf 16308863020)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 131953073193006)) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (.fork (leaf 12080078900) (leaf 13087703092)) (.fork (leaf 109963242962996) (leaf 113261777895476)))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 131953475846196)) (.fork (leaf 12080537652) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 131953610063926)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 548923)) (.fork (leaf 1597499) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (leaf 876603))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (leaf 1794243))) (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))))) (.fork (.fork (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 116561655005256)) (.fork (leaf 13422518344) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (leaf 16309141582))) (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (leaf 15033172059)) (.fork (leaf 15034179680) (leaf 876635))) (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))))) (.fork (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (leaf 1990875))) (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))))) (.fork (.fork (.fork (leaf 16107044971) (leaf 16108052592)) (.fork (leaf 1990763) (leaf 1925235))) (.fork (.fork (leaf 16107069552) (leaf 16309420144)) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7ff8e5190aa005510860a985d71ba84d4167f09ec50ffc394642a8015442182a6175c6ea135059fc352e3533390819dd2cf0069583922428a82a78153e38dd459f8e4e8722eccaa1ffc390602900e4bc0e32074e077f81ee40f9807e91905076783ff072007254b52e1c56876a87ff8e4180e440725039601cb80e0e320a0e4907fe07ff03ffc72143916039a239b971ea38f642fe8e420637ee3ee7210390a1c878cca971ea352e1c7e38f69c788e4187210390a1c77b90487ff0d4f474f43ff871f41e021ffc386a1fdf31db1c6ea2cfc71fa07fe1c7881fe18be4d4b8b284c1880b54c4aa0ffc0fff03c2ad4b839341949c6ec3ffc71e204b1039b38ef87ff0e2b03e6c1ff81ffe38e45c35012c4095c095f039301cb40e6614f51cdd07fe07ff03ffc0fec8fef03c001ee9677c1ff81ffc38cf03fa81fd91fde0e9e03c001ee80f9a07ea130b8cca90a42d4aa0ffc352c1a9e8e1a8715838a8428a815386774b3c00e400e3056a5c0fdf717b0fff1ab201c913c50c6fe0ffc352e0b0d21ff00e3c075303c201e140f7c0f7e03e801fe0715a076a42900de5c3cac148583141ff81ffe07d15a970e5e83ff03ffc71420726039681ccc0e6ce18e0ffc352e03fe01c780ea6078403c281ef81efc07d007ef03f7c0ff007f91c35ae23c0ed4b17b60c507fe0437021bc2090879543eca1a910d50b7a94517014600d4a06a902a183d7d0f5286ba036a01b601bbc06c01b860de551f9c858702ad0e1c070e28468052f2f62852fada983ff013ec09f2079c5a7787a19c2cb86683ff03ffc0ffab52e0e7107fe07ff8e1886a5439ba0ffc352e03fc01da960c484fd19dd258690b44c5f20ffc08fe1ab22d4b80ff807fd038f01d4c0f08078503df01f400fa20fde03fc0e045092c092f1aac216183918858d02c5058690bdc3833427e8c18d0de686f4435281a9c0d7406d806ef01bb8091cb4222125091e43ff072116f528a2e028c03d7d0f529575452f0dc300d788fce4354815680db20abf02d0015ad682e06814341212550caa0cae02dc01a281a7e0662068f81a605ad807a1427ca57483ff0dfa06740854d0860a13f46f528a2e07afadff0125c8d7e43602de680d4a06a903eca1ae80d50048e5bef048d823d06af9091a857e035d21aed0d7a86be435281a9c0d5606ad035201ab80dbc06f3036a81be00e082adb34a105860e46216340b14161a5bdba1a940d74048e5bed848d8200a1ff809a8df42080287fe02f70df24125c86c0435481aa00dea30630e422de5d145c051807afa1ea508f6046a0827040143ff0128408f404790d5123d7d0b400fce4236011ac0f528413428b01ab16f5206ad18bc079583ff035f80de6092e4250817b860c61aa24e422de5d0a3007a95b86016807e741ff809a8379703ecaba852c34086f02a8815386f34379c435281bcd56dc1ae81bbcd5660d8086a9037aaadb82b3817b9bc941ff8391826ca0fc307fe1b7681ea5147c065203ff0dc301f9c855a1bb2210a808621048435221a990d5086a5035381aa40d7406ce036a01b601bbc06b9036001b300b40376b424b011a014bc048c423f255980aa484fb022909b29002c24b909421f2a42c50114808a036313f5f04004200a1ff86e5427a64246a55d408b8046a046f016803e94092e46bf21b010d4a06a9035881acc0db006a80209a107808f60f5f5b98213ec0a5c33ba42a92114d0b0c1c8c429981108157e11254340a1a090caa0cae032a019f019fe065e0a910102513fe082e450f225f80c5c54820ffc057403ce21128530a370d08a906ba435da1af10d4a06a70354835f80d8405a00fa5024b908d00a5e1b8a8cee93918912554c287ea908921045094107fe027b013ec09f2079c43d0aa6146ad09125391905c64236018a86df41048024721ae90d7686bd435f21a940d4e06ab035681b9c0dd606f8038236f182e321a910d5486a5035581ba81bde070203748ad2d0bd40bff45df12278281819480a4436295b340dae06774858a1b6b211a4091c86ba435da1af10d4a06a7035481b9c0dba06eb035a816402a96d9326d84b6c60246a1ae90d7686bc435281a9c0d5206e7035901bac0d6a06d903780d4e5a3d418d909500479025399d1831b224b91afc8d7f435281a9c1bbc06ee063f02df9a3d41ff809ec054d027d813e40f3887a1425d0a6146d0236a70497235f90d4a06ba0246a2379b50411a40b6c048e5a48817110d768451568f040143ff015d0125c8d7e436021a940d5206b1035981ae80d50048e42358104d0894047b022a23d7d0b0c1c8c4264014d0157e04d64339a19540ca8270a4a910156c2b6c1ff809423672446f011e81ebe84c8029a013590ce68655032a09c292a44060b4e7905c642ba012350d7686a7037d01c180c4e2b6d42ee8c1f8215010d0209086a4435421aa90d4a06a9035581ae80d9c06d8036e01ba81bbc06c0036601ba40b20364c04972d94508a4732a677485860e4621140157ed91a0ae8046902db02cb90b2c86290abd04a11b212129c0950661e080087fe1b1881e71530a356c49e4a7d31377e273c42b6a19cd0a68060b02ae01954231e9c2a0c6c967942a4814e4095209bf02e0a192027741ff81f9c855a1acd0cee90b0c1c8c42c50d7e41ebe85a00892a1a050d0aa985032a819703f548654034a019d82a44191103d0a29bc6c189048435221a94f3ec10053e9435a71b0001235091c847b0209a112008ce092e4a1a8d7e835d21af10d4a06a906bf01b645e9824ba0a1635af0fd52d76108540431082421a910d4c86a8435281a9c0d5206ba036c037780d7206ee036001ff80b401e5c03d0ad77c125c85392cf304960298011f80aa4848c429d01274b03c24790b400abf0fa504495682e0681434121a150caa0cae032e019500d200cfe033b054886b78892f13cb21255097a04631a06a1365135e8541028605048200a24b91afc8d7f435281a9c1ade06ba035c81239091a846e4205047e827c012e86b469522442f819510caa067342b106a45aa5a1a940a607d1e0800a9850fa626efc6ae204c80204a111008c6467e0ffc04f6027d813e40f3887a1425d014a8530a356e02002d5a06afa05a01ab904494414620b810852102508540654432ca12390caa065a022e019f80cfa4b7a080084c8026b219cd0ce886550657019500cbc2d130204a16808a341618391885610adb05861a779c8c8246a12310854045c4f3707fe179801f850b0ed3be0ffc0fff039301cb41cbc0733039b039b90e7006530291352a975185c39aa8a1af10d5206b5037801711127c1152091c90e7424d81bc50d5606b608a90401435221aa10d4a06a9035981ae80d80048e4246a24b9094e0453420d9cfc83ff03ffc0ea8b52e0e47063642ba02dfc0952059002a9259e408a686470225211ac597427f8163cceea4c1c25496775351a42fe8425d0bf806f34352837786a42261766551cca5a560c6fc0c3a0b1e02c48d2a589543ffc696a88fe1a810cee90b0c31b41a56017f40bf8332a4e4222c7839001c8c42c48babd0e440725039601cb81cde07071a55073187ff813d82182a60e130ba27f809f404fc039101c940e58072e039901cd41cde07070398a1ca569b61ca2157e05a012d1844950d0286824342aa6150caa0cae032e014f80a8006540677019e80d280679033b054896e543ffc0bdc061d084ba17f03d3686f3437aa397d16de06a50354815680d740dde0360016804f54a6ca021501cc13fa6858714e0a2afc0a7c0540028c01a050d049eca432a832b80d140d3f03310347c0d30b5b21ffe34b044ff013f863861c92677485fd19952c6fd89543ff84a921c6a0b40d1466940b453431b212a4193c0b7e437721a9c0de8425e68fe85b6023481005213286a5035d01ba8091caf2a484ba10680dec85964355b4548200a17190ae80dde46efa1bc10d4a06a7035481b9c0dba06eb035e016400b2c8b2e4247210688f4cd18c68e434794352837780b6a17060dce059002da8189c330e8b2e435486ec85bf84820080286ba037501231091c84a81795224b9083406c042cb21aa40dd0164208d6345345bf842650d4a06dc03750189c0ae8109745f701bd90abc06ab02caa1ba42c8416d4325e17060b540fff0291017b8212e861c0379a1bd10dea86a5035381aa40d7406d806ef01c080e0a06ee03600d0d5683c092e4fa5210a8686c8518052f872a8298a00587ff815496854092e572ca14e00a72042a0395a1ca5145c79721ffe04960ab9018d16844b40f428c018a0395418d9091c849d086285c187ff82978683485180e550496024e0d03c247419a50cd68655032c01a04195e069612d89f638215017b9a0542afc0b7008ee167d091e47ff87ebd28801f634340a1a090d0a8655065701970197c0669033e033fc0d180690034a034fc0cc40cfe068f81a600cec19110394acf540e5494f40497224bc0a6004954904017151ffe06d802a9229bc0e56ad15568d8105009b289af5795215040998045c0234817350a0c86240e6305030297027fc29ea891e47ff824bc092a8abf02dc0cf243ec21cae0c6aad15429a823b80ab8059d450f22c7d0c5cb4960ffc0ffe07ff81fe50fea8b1e0e6d05c643ff03ff81ffe33a042e90174c0ba8071d03a901fe50b9c07f5439b2194c0962104d437ea1a940d4806f30b1e01e5159fc07694824103f87ff03ffc670cace019c803fbc1d3c078003dd01f340fd407345995257e1095a095e63c507fe07ff812c4095c095f039181c980e5a0e5e0399ace299848cca966183314598f0194c66e0337b43ba81ed0625e1e2e1ffe337619b9a1d1466da397a1ffe073d19b6872698978c4b51cfccdb61dfc07cb189787918200accd511fc335142090207865d2330e42d4821bc66c0b258428ab2ee998ea147420a491e446ef21bc10de286a5035481aac0d7006bc035b022b9093642ba080285c6599c2154c155c0aaf02ac81c500e86077603d901f281f3e07d4020682e780ba0078d57bf81f0d667205aa17bf0429980cc16a9977ccba4242085a9661d332018952b3f80f1a32e91987240911bdc86ad035604895994cc6dd989ccc306628b31e18952194c59fc078d19748416598741db959fc1d66662e1006080288fe1989acc510ca63310420801044625e1c3a0ffccc461ffc078065e7078565e5105242d521c283bc0c4bc3c7417190baa05d6626107fe1983217f43e8c10050ffc0fff197fa10400e10b2f61c7d07fe07ff8400c2ca0b2f902fe8e6e831b231fc65e8c62e0e4210f64de332e965d92e860f2507fe03fe81f4583cc148992c41284092cc55e0bfc074703bc31dd82b38cb8d0e80077412a58c4bc3c54cb790e880eee12a80c4bc3c64cb65115e073b12a80c4bc39f410050b8cb2504259012d812de04b8038601cf40eea077e077f01e080f0e040c05cf8ca05167e329f19588ca7464b03276596021a9594241bb4657805c442db328982ba0377d0d4e06dd02af0cacc0eb2b29e428d304288a88419d944cca7464b032a90497235f90d4a06ce037eabcf8224814c009d886ce46cf21a940d4e06ed06ef845442e1cca7594e4c6d83acc16898aa4c9606530092e5464b28982ba0ca110d4a0d7e037389b291bbe86a7036e81bac0abc05fd03b72b3f865101d660b401dee0b2005a005b70bd2c3bdc1acc1bbc104f0b8905fd03b72b3f80eb2852202d50c96064e605c4593a02db8125ca7241afd275064af0dde46efa1a940d4e0d7e06cf01b540e0c092e593421124b1f43b7909f0325f4b9e87c440a1005ee03b82146112c417b844b08b6e0299014600c9686280ee1049662650b6e0298816d461ce04ed4497241243674c9310e1225501897870d82fe8c4bc0f2c079303b681e400f22078b073f0c8fd167e121002d1312a991e248142090bc526254b1a3428a815100a7c0540028c864bc29e8190003c42c6341e3e85ee084ba1bcd0de886f5435281a9c0d5206c7036a01c140ddc3219481c29b2908540630134c89868125c8a5e13949571878f2c8590854c852115c9f4a54c90400448f215684f748681434121a110caa0cae032d317783ff0c8150ff285fe18de87d883ff03ff863fa31f0474f21d510bfc31d70e8f040143ff03ff81ffe04100208811040e10871a471f2b3804a9210f608ab31ee58eb96508b0ba19480ffc0fff18f401f458f04c78c1ffe05fe03bc0c77472fc17f83e1c24b92a021bd61cdc84b10b0d318b8258858692a841ff81ffc0651032907f683ff03ffc639607fd03aa01e140fa207f807372c189096204fd62fb0fff18db01c8c0e4c072d072f01ccc0e70c7061ffe2cfe0e4f31be42fe8b3f8e4249ea18d841ff81ffc0fff03fca1fd5636c1cda1ffcc6be09620b1e63610ffe07ff81fd1163c1cd62006c6ba59fc1e4a0ffc0ffe07ff8c68c0ffa07d103fc81fd91cdcb062427eb18b87ff03ffc0bfa2cfe03c881e2c1cfc072743ca01e3421820792479701db80b44190013c689cf41e3cb18d078fa15698c641695828c9de13dd41ff81ffe0e3e03aa01e141efc0fdf03fc039b960f2a55403b52c5b1167e052118ae248750d5886ad06f73063832a019a40cdc066d0334072e0092a847102dc0120d5ac894b20ffc315b03eca14840b44315c490ea1a910d5086a50354837780d8005c445b70c4c8497417b8cf0c159c0870103802fd962798a9a1db959fc05220eb328e6189783cb80e1a079603c981cf80f14076d03c601e401e3c921018952a9800800878e42c381478147e078943c422afc0b4404740e10049444208a77812b9815b10ab825bd08130636463fb12987972b3f85e90bc161ffe0727567f30769782875a8200a17191ffe30741841ac39d0aa60aaf02ac02eb80e28074303bb01ec80f940f9f03ea01034173c05d0072f2c405095205fd03c6ab3f80ec2b01b443781f0d60328ddf4378a1bc90d4e06ab035681ac80d6c06db60a905c346ef2377d0de286f2435281a9c0d5606ad037201bec0d6406b606ff01b6c592c30ed02a9215d03ba811560ae81500029c811550c342bcc0895040142e323ffc0ae830b202e1a37791bbe86f14c97a1a940d4e06ab0259012d812dc096f038601cec1ddc078203c3810300ba2072643bda1b0c1b3e06de037081b900d640d9e035b015cc0bfa30be42a48115508948c1e09db076e567f01d656036886f08c7213cc08f40edf43b8a6e1461281dea1ffe04a902de012a061580726610b040142e32c2150964096e04b7812e00e18073b077701e080f0e040c03bda1de93bb286a506cf81b5809e60513076fa1dc50bfa076e567f028b80eb2b01b4437810a80ef0858702ad01680157e056c4f2e29ab8340c64bc2a0ec14a0ffc0fff03c281f441cdcb07542548c1e5608006f360c707fe03caac1885e8cbc160ffcc1b60ffc0fff181e8c1440f0a0e6e58308170d1bbc86f148f101a940d56076a435201ad84a94c18a0bf458e60ffcc14e095205b502e22377d0de286f2435381aac0d5a06b2035b01b6c08ac96794eaf2cfe0f2b301a0b89040142da8189c0b888dde46efa64bd0d4a06a702fe010300dce06dd0375847b0aaec64bd0bfa1dba0d4a06b3146d9dd98200a17190ffc0fff02a982ab8155e055905d701c500e86077603d901f281f3e07d143ea01034173c05d0072f2c0980bfa1e3609a82cfe1782abdfc0f86b01946efa1a9c0dd605b50313859588d110e58908863682e22170d0b620b6f0291017b85f9207c542c38bf985f9484a10254816f4095010e5455f810a80b6a07c753a8015680b4011255002a1a050caa0663034501a404aa20400431b21c002cf28646036ca1b690d5206ab0381837f80c68861e4315831790c200b3e428581605107c11e20c6c8545029f014600f4aafca4254843910c8406480323016d40db286da43e3a1aa40d56055a02d001c0c1bfc1125431a218790d02862b0308019557c24bc5c497410010b8a863642bf0bcc00b7805bb0497241151afc86c1546481aa40d4a06ab03e3a9d400d900703035981b380db006fd0366815680b40061e4321019180c9406100617818d10aa48456422aa9c8d0f3c89bf1312218ac0a66051202150110813de04ed4246212e4098a845c02818be04135c84d94264815145f088655032e81a201a3c069e041701651081286254657a17657ac418d51a7e06a34477067449131179843790ad824b0bdec0a44870a10de07c357aaa14540a300a2e03d2a1ead14bc046817b5817110b86893e17b0842ac22ac377d0de086f2435381aa40d5a06d5035e01b6c5b6212325e60048c48f22377d0de486a7035681b540db6b6c60af886580343857288f22377d0d4e06eb02f70bd2916dc2f4b02d007c7829805528234859694ba89d483cc418d918fe07fe07ff8bd050e10acce1c7d100307ff8bce45e6a87410396a148823dc47fa1ffe074d0399a4788b1041ff81ffe2f1903918bc9473741ae90d7886a50354835f80de09b2a08028d5f035d010e9084812320b540522084ba64bc29e81e9b4379a17110d4a06ba1751a9eb13d5cbc1c5e26bc521afe86a70377115182d52e99882421a910d5086a50354837780d8005aa0291017110b868b6e5d1107fe13bd875483ff03ffc0eb0076a43b303afc0ec2076c03b001dac1d7c073903b401d940e16073a039221c280ca62eaf458f0159c0bdc109a42150bb385da810974379a1bd50d4a06a9035881acc0db006c00497212845dac8515028c028b80eba875e429c015490a5c9d5e5d60a6994ea30b3f084ba1bcd0b4006a514638764824b0bb105d648b3f02d001d910b6c109742e224620379c14540a30075d484ba640029e80a5e0379a1bd50d4a06a9036381b500e0a104503140192d4b069ca65d608449252d27520eb707fe07ff8ba9c0ed4876c03b121c910b18a9820ffc0fff17508ad687374439c238012360ffc161a174a01ff40fb2886f02d48400c0a4411e20820847bd242817120ca605aa0291047880b88ae8a0872a410423441214125d086f03ed92108497212a4f4b41ff81ffc0fff03fa01fd91fdc0fef038c81c680e9c0e9e077f81ee40f7407cc03e681fa40fd4073443b3a12c00ca20ffe1687216180b1c058b07d723ef95b4405ee172981488284a040142ba042650d4a06b1035981ae808a6848e420d853b8225448200d7406d80246a1549094e53d60800840147ff02cfc20a005220a892169c157e0681434121a150fca86550657019700ab406540334819f019fe068a034a034fc0cbc066203368347c0d3006760a91054950a062dd004ff864443f5e87a042970b7b820902de8422e011a80826841e0204ab7f50d4a0d7e036181bb4125c8ffe0a892169c0d0286824342a16f80fca8abf032a832b80cb8055a032a019a40d140694069f819880cda0d1f034c019d82a44152542818b7403f5e991103d0214e45bd08488095505c547ff01acc0db0045342a9211080a660a6f041723d7912fc05cd4266018b828741a910d5086a5035481b600d80528a5b762ddc02a9214e4125c8d7e436021a940d5206d4036901408ab2c1b610db286da435281aa40d5606a406bf01af00d6c092e4a78848a87ff015100a800a2e07af2297d6e447b290b70b58a08008401448f2b6a420902db0024aab6ed08b8046a12c0a104d08869cfe5b6a86a506bf024b90a70047a288b06ba036a01b60091495660aa50ffe0250816e0125cad6c06bf2ada83d041a910d5086a5035481b600d8025820aa5040047ff024bc5aae851502a1815100a7c0540028c028b80f508f5e452f0b565167e05a7168f01f95157e151242ad01a050d048685432a832b80cb806540334819b819dc067a034501a501a7e0662033c8347c0d3006760a910401d0b702d640204ab5980f34ad6c03d0229bc0aa486d848f32d21831aa11342c1605814a902184d691cb58809bc95da08960476094d040042268582c32461520538c810250c16044409d31425090495758a128b459167e2d1e16a6854882a1e8503051f029796a5419510caa06812a25063547ff08015286628ca055f8a7050d02868242d381954195c07e54334819f019fe0690034a034fc0cc40d1f034c01568200e89ff0c88816e00f40ad2102a9214cc14de0f5e447701435167caa370316854810c7c85b22a6506da435581ad8aab43ff817be0bde2a530400425e8a054081285612a0905225a2504004a83040982221149884ca1a940d6606ba2ac905ee1685210a8285850465a068b3f0a92a28f8285812050a7a2cff968001488240c484a092c486a209047be0ffc0ffe07ff823f80a342cdc56700b3b40fea07f647f783a780f0007ba03e681fa84e5a1cd20ffc0fff0258812b812be0723039301cb41cbc0733039b039b90e7053d61ffc0fff0384212c438d410050ffc0ffe07ff8b33508200411038421c690e3a0e3e4390895244c1c19004de30400448f21ff81ffc0fff1641a1010080a0406021f021f8088004930383a1c240e180713038a01c600e32871b038e01c791c7e072004ff0194c163c05ee1656210a8086010590e2b2c93459f8b29c592a27b60e2b05a802d281c55325e0e2f534c815680e2ca9c142c381a050d048655065701a280d1227b94f7705bc0b07102442b8103882fe0425d0e2a86f3437aa16880d4a06a906ef01b000b86a6ca05b781c594f769043538307fe07ff03ffc585c07f403fa81fd91fdc0fef03a703a781dfe078003dc81ee80f9807cd03f481fa80e68a6171633a16180b1c058b07d723ef90860ad221ffc2c3007ff0b0bd0bdc05a207ff015d02a4a8651051f8640029e81507084ba1bcd0de886f5437b21a940d4e06a9035581b500dca06e30369815cc4ef029c107df2b1140fca862a587b0ffe13e58156857f8056e43d022af8185e1612586407a044f786cbc54d60f5e539101e690a5c2583429c055295ba0a36d534c10c00bf83eba0ffc0fff161123bf80f9607ee07efa1fcc0e668653058f064bcb10410050b8c87fe07ff8afb50aa60aae0557815600e86074503bb01ec80f6807ca07cf81f450fa8040d040f839790ca60b1e04ff0afc458068b3f02d4016940f86ac010f8f05fc15fb07c395e809f2c0f8aabf903cf2adb84c0e294332230c2f0af8a9b783724168856dc277814e08ae983e2c10a8086007c342d410ac831b21900080287fe07ff8ae710964073b039e81dd01ddc077e03c101e0c0f0a87870206020780e4ca612032982c7857aa843057932bcb459f89de04dfc05a5578f058756932bcc430d814c4276c307830f4af210b4405fc0ef127785757077b53e58a50c080085ee02fe064440ef08edf42ad0a704517e914602b721de908128abe06178118012fc127d426caa0f80884054612b0820b937da121a0bdc05fc03bc2a7040ef4a6dd4352835f84d9486f04378a1aa40d5606b0035b26db83ff03ffc570a88af039e01d000e88074c03a881d480ea88eae075781c8d0ca60b1e04ff017f00e8e843002d109e304dde1d260ffc0fff15ac81c880e4a072c039701cc80e6a07360737239bc0e70065315baa10c15ad417b95b6415240a720a6f04972140808da14260b449caa0b6a192e56be05fc56d30a6f35430fff072fa1688526284f6027d013f00e5287285535a72287ff816180b181c8c55a40e5f82fe0e5f83ff0ad190b0c161a4e4007231163c043003fe01d4c0f0807be03e801fe15a4428fc0c5418d20b469e2a0b449dfe0d4e57d20ca407fe15158aca456468b3f158f01ff8567607d943ec291983ff0ace10bf81fe6565e89fe03ff016841f9caadb4379a1a941bbc9c0656549225435621ab41bdcab6e2070ab6e0ffc078103c221e181dde89fe54c107fe1566a10a808562b1d552d87fd83ff0ac610e8c87501567075383ff0ab5c56022ad503ff0ac3555b6903844ff01f401fbcac2e0fac07c21395a19510cac8caf432a832b80cb0066c066f019ad57fc1ff80f78ab4e0ffc2552157d01f650fb06aba123c87fe156c01fe455b686f3437aa40e10d4a06a9027d813e41bbc06c003ce21e850b8685c4536509c0416de05b103f0a3f3955bc049552bd022f93d2c14d808e2044d094d05c642fa017e45d7c27f953141ff855a287f944ff271583df2ab383dac1ff80b501aae0fb309fe20b305ee152b227f8558c874643a801d595304ab091f3c07d3153007c2955f230f80ff62a600fb504004200aa9840bf807b503eb03ebc0fb607d81532a1028552c0409432a232bd0caa0658084ba19940cd606f3437b24bb84aa41027435281aac52860487436e01ba80dd207d5422e0117823d8059002d282cbd0c541e9a0802a73d084ba1bcd0de886f5435281a9c0d5206b3036c037780e0a06ee03600a9ac1e7c8456422aa109408842a64424b014e44e46934a4b3ca186c0a980a3f0318814780c9687a643d6216d4117e047403eaa12150aba066648cd278e8f9c87d052e9c1b600aa4852e052f272394be04018497224f92a749c5482cc107952d440911bdc86ad03560489481c417f03edc10050bf807db03ec297c83ff01ff00ffa075303df01f401fbc07f803fc81f650b8c87fe02fa017e4175e86f346f721a940d5a0dde035609c04244a0fce481c29f2c09ec04f9151a2136109921e860b8a85e602f38b3e83ff013d809f604f9026ca13610f3887a14265271983ff0159c08602a16427d813e413fc07fc03a981e100f7c07d007ef01fe00f3887a142d109ca83e721bbf0f9fa7718200217150ffc2a054259812d00f02078443c3017b8135e8676432e01a140b4429c1139e877982002171551a8a9e542aa015540aac074203d881f201f3c07d302f7016880adc8681434121a110caa0cae032d019a40d140689033409548090ea9e8139e87c4848f2161c46ac9efa0c6aa9dc461f018e40c74075503fd817b80b449ed20c6aa9d04300018ec0c780e9f03fd017b80b44277814e089cf47dfc1001123ca9c0422c011640ea0075602f701688090a8668432d01a104e7a074842c3a2cb82f7024790c6aa96f4292014940f7807c006378168852fc298242ae0425d4e7a06f3437aa37b90f6c86a5035481ab40b0e0abf0892aa3280d6606d806ef01b000d5815630340a1a090d088685432a832b80cb4065c0338833f80d380668033b0a6100f488a3f081c21155530a0f2f53b8214b8089205b102a9224b90952170a09f083c6117e04bd0a0904004204aa3284e7a1eda0802841e084ba1bcd1bdc86a5035681acc0d587ec21bbc86f1435281aac1afc06b64b07091e431aaa5890b5a05ae05af01fb00fe20492031c016884eca273d0fbb0636549322cfc5282864102002981c4ef005a503f4215684f961146145fa15b9224a0abe03f1aa50c081299110230025f80f46a83e026ca30bc0a8c127d539f21108df7419514c409d3e0b8c8636530d0a4c50c0a06080826a1bf50dfc86a50353835f81b3c092e5305214c0aa941001123c85c5546c29a190804055c02c38703115be94404b4328fd420a015705230291e0f9789ec140129d5251cc291a43f1a16893dac986951ba9d52080285c6431b218180c0e104d437ea37f91bfe86a5035581ab40d480d7e037201bc41adc041342e2240fd084c045542c2024f80fc0892e4250a71c82e3218d90b4428e742e9018140c10104d530d01bf50dfc8dfe435281a9c0d560d7e06cf01bc4125c85c4449f8554930547cbd46c416f00b868dde4378a415d0d4a06ab0eb3a1ad946d4425d51901bce4c7a10060802922f20af268642002161c4b14540a0ffc07fc03fe81d4c0f7c07d007ef01fe00ff228c6511f058728810d7e435283778e6542cfc4e542651144eaa2e90ab8097e02e2a981c4ef005cd42b1056e944ea1570507c07fe13bc044942330856e42d2815881f9ca7cb0230013650a8c09ef0243a95840cca866652e3295c40caa0cae1423a19780b34082e42bc0593820021ff8081286544657a19540cb00665033589548090c84875388816947e74a04d0b44272a02002986850c084d513f9219540cca0cdf034081a2050d2209942c38a1f10844260921c30400448f2171508128caf432da19600cb8066b0343834b84aa4057202432121d08e2270e107089fdc808c10010b8a855c020b025f80adc848742f389c152a9410010b8a87fe141ea10080ab827780892815b90fc285e7141f0a1404b8c25d24804a5d3823a013204fa48b6f1423a19540cca067312fd8486848f23ffc0cc006690337022784aa40495429a84a68221a53882002a0dd0840042212b4095cd2fb410010b8a87fe0204a19510cac8caf432ca1954195c0658032d019940ce606720348819ac0d1c04d952a9027bc090c84874977011d04e22271c04cf22c7c0fc285e602f38167116de9f4a097a04be235b27c942d109fc90caa0665066f819cc0d10272a0200224790b8a84d8427c01518090e8416087081025195e8658033581a1c25dc271c024aa9c380ae40499024c013050ab605da0af90654033481a300d20069412a9096c44c3427dd058f817150ffc277808ca01f854fa48b6f10f2887b13726897e4479040042e2a15684f3a8668432d01a100adc856302b1063dc204c10050b868dde482ba7e310d4a040a3acf067352a9a7a482d109bf84b6209af4339a19d50caa065a032a019a40cd097fa092a8498024c857a82c3904082c3a54582bd22dbc0b62170a4c30387a4ef044964e7a07e242c3a77a82d50724930389de04b6211254d0d049620511eac125d1f4a0873892e82570257ca7ac28f8247414b024d419cd0cea8655032d019500cd206680243a22f93a344f250974052a0339a4b8833a41001123c8654065f019a4081284954225917b825e882e8215045682180161d3bfc15684f068bde05ef896c52a4085614b5d14400cb122b7d2a949d224dfc2778055f896c456f47d4839d42afc15bc86814342219540cb406540334819a04aa49d02080285c543ff01108105e10b24209a1835083c05c702ed25fa82c3871394b628694434aa34b90caa0cae032e01a040d22065b0200287952a6c10050ae804963cff05a202d087d5827c22588f3c1e9193818636848f21951195e8655032c019940cd664f6080084ab4e850400448f29548092a8487490fa52c93800400820f040992b0848682bf26ef848f212e80a5413c948ed219cd0ce89bbf0f9f81954195c04954677019e4088a54f6095a095e29eb2556080126fe4b6304015392a10640830142a4d5a7cc60d4a05744db504004ddf894ac4a40040952a910e082d10981c4b627032080085c5425e012ec82b43ff80fea904d4258903f847f81200117c95860800891e422f022fc805c171519fe069402e6a18b9381419ad21be17360c901712099c287e0b48732a090ca5d332170400434a21a591a5ca568432a819600cb804730332819ac0cb625d308130401422084558200a3ffc325e14f4137421104252c1c2208028fff136c2102c081c072342fe017f4212e86f343528357c0d66043b08ad06b10359942787ff89b1c0e440725039601cb80e640735073783ffc4d960e5f42f7268682d40170d0b8885bc205126c542fe26999355824b908028574084ba98780de686f4437aa40e14c8086a5035381aa4084c07050f9721b940dc6104502a4815cc4c4c171222a896c60b8c85e0098905bc1354216a02e1c1005092c05bc1351a75c084d415d04d3a86a5036f01b840dc8761e080286b10359898f5081c10050ae814f4084ba1bcd0de886f5481c21a940d4e06a90359836f80dca06e30fa3015cc125c85bc3ab1261a132703ffc325e26554dbaa425d0de686f5435281aa40db007050360024b9125e053007ff82db8183c05c442e12192d0b4a0b6f0319018a00e628552439527d140a6604610394a94d414de072b423a095cc090aa64a0332a19540cc006690337022784aa404a620790fff0394217f44a6c1c9e08e6256812b9a64a92a8099081e3ca649400b05634bed10974379a1bd50d4a06a9035981b012c1c64bc4c780401490286400fd8448bc22b410050ae819000a7a0115908aa892e421301278127c05c4484ca1a940e0a1097437a21bd50d4e06a9037281b8c0ae60584430d9f32829e231791b5e86a90e030655033292ee884ba18cc0dea91e80b8904a1024b2104827c22fe83ff03ff81ffe07f644ff073483ff03ffc0f0a89fe0e4d07fe07ff81c2113fc38fa4a6c1e6e4aa491c14bbd0694434b234b90caa0658032e019940cd6065b12a9010014ba672920a8c1366322209af426ca97504cf424790b8a8fff12c50977821c28665433427ce40caa065a065f019800d20068402b72156c0ab405cd458f8133443ca84234252889f82e2a15184aa48669432a819cc0d0204d842b7213348e5c11d0c7cc96f848f424794b8c1f480977012550cd2866a4f9f81954195c0673033925bf8332a19a13e720655032d019c40cea099e135f1f4841cb055b02ad054e94b008b1f032a895ad0cca06914870a32b80cd4954a0b8a8bde05ef85cd820021a510d2c8d2e432a819600cb8066503358196c4aa494b617bc0bdf2a4115630340a1a110d0a891f0255819540cb4065c12a2019a40ce2068a0334019d8135e951f024326444133c84a4025101580fea4161c288005870c7aa70310d089546243f1f46125d0538125d05b3093505c5434601a400d2805cd458fa56b82002247908880445201704bb022204e485378552834629598346c34791a3e86550657019a40ccc958a0b8a85e302f2059e834a21a590caa06580332819ac4aa4121a0800891e4239811c4092a86694335a19540cb006650657a52d8217010ac204c21b88b8c453841c6247a0d4a7766240a121d21ef11510b85040942ae25458ea890f7890e845683ff03ffc0e108b1e1c7d0abf0ad90400448f21a050d088655032d019500cd206680204a1255082c491208ba1bee3e9104f84a2d0694434b219540cb0066503358121d095640f2090e84600813040042e2a19a50cd68655032c019cc195e0696026c254d128bc10010b8a86654334219540cb40654034a019d4fb4441382e6c159c4a1a250743a581df41ede07c903f681fc912c4148c1cfe077303d981ef40f8289620800891e42e2a8ee50afc24ea420381020115e0458022c83a7c0ea007550242a19950cd08655032d01a500cea0684026c254d00b9a85e702b72156845361d2a0800891e42e2a924d0aa8055502ab017300e8807b103e401f381f3c07d20201817240adc8681434121a0d0d088685432a832b80cb0065a032e019a40ce2067a034e834fc0cf206890340019a00cec04d8426ca92f109c004e102be24bb8092a84ac46af091e43ff092b849328445027101255095624a3024321850094404700251a49a848f218d50c1804e3031f2928c092a84ac0243a22f845361f1a123c86354255829b8090c85484238012880c9a04f1133d091e4273a15080a580486423884958200224790b8aa3f9123ea12cc096a077203be013650ce68674433aa1954195c065a0334819e40cd020e54222814b0272424790b8a8635520a091b448d48444025d813650ce88cae033c8139909c8860102922258831aa18f40fd689620800891e431aa911d0a4807bb02480124441e220995228815b90ab6055a057702bbc483aa268032a813610ca80669034a01025099a40c6489c04d84a9a240f8339a19d10caa0cae0dd6219e40c164112080085c5431aa89610c00060103a881720486ea40f026c219cd0caa0654033488f14204c1001483a8655032a019a40812a42a4334219680d08056e42ad08a6c3f341001123c921f024aa11140a5804ac0273a12190cf284200657019d026c419840cca0678034082b790adc8aef02ad08df4273c24790b8a863542930181112c41001123c85c5431aa179c084420a30204a1735205606544657a18040c080655032c019940cf0066b097701255088a82e60800891e42e2a18d50b960c3f0310018e40c740eae03fd88ef047c28655033281a041a3c229b07e7a15680b2485b308a304bb8805c10010ca806690204a8f14479404d849e485038098e04cb03d521e890f60851b0617829bc09ea8d9f435281b600dfa1b720aa50676432e01a140adc855a47750400448f21084084404d8433aa19680cd0121f4739055c0dce88a6c7e7c17150c6aa39a42e50172c0c72063a03aa81f890b0e23ab48cc263b123521a060800891e455f82b790d0286844342a19540cb4065c032a019a40cd0067610738409824aa12b0243410010b8aa31411b888de50ce68674433aa19d90caa0cae032d019700ca80662033c819a00d0a237a42c387d8d15be91980259812d40ab4237d0272a15e4272415080a54052c44bd0779464d040042e2a136109b293c90a9a012d009768d460800891e42e2a15500aaa055603d881f200f88856e42c381a050d048684432a832b80cb40669034501a240cd02356024aa11140958057a424c8487848f212ac090c84a202520afe8200217150c6aa32642c387dcd31c8060103010180c0c08063b063708cb908440409432a232bd0caa06580330819940cf006810349019ac15be855a11992111441c440d61ffc23234273a14b02da4100115bc8681432a819500d140409441f8aff83db03efc0fba7f4e080085c5431aa179c084404095051819510b9a865503008180c1f7e868802c3857b8200224790b8a840702040116008b20e9f03a4212150b0e06654334219540cb40694033a81a1009b09534056f2179c2e6c1001123c85c543ff03ffc44b0843e043f021fc088004940383a1c240e180713038a01c600e38071e512ca10c044ba229a02e6a1a510d2a86550657019940ce60678034081a201a3c069e033d81365279204b90388a28fc29e815070c9788b290ab40e2f42d288a6c44d40716455f8ade82ba015b9224a0abe038b28a6c1c5ea29e515a017090b62057c4304818300c4a059242cd8121914fe22a2030f244f037ec16f0125c8a5e02a9214cc453e22a2030f21824212e86300273a1bcd0a8406a50243a1b5008b8142a0c200c2f02788710890406fd82e1a17110b787dda0b4a87ba0b8a8562113e015b90d028685432a819700d140676026c24f24254204cc02f281c450e208712451f829bc29e8150702a922978125c909a4e8aa2dbc0b7805820e2d05c542ad038bd0b4a226a056f21a050d0a8655032e01a300d200676058f813610bcc059c45b79b5082c3887b838b419d10cea8cae032d019880cf206680273a15080a540466090f060b025e054d12294139a3ea41c2a411620f11116888050ab8085f0222012ec0adc84d94339a19d10caa0cae0343019780d120693034c020b9123c85c5431aa88e90b580b5e02be2182c0ac417360c9c18fa0ae4091e42e2a18d51ffc0562105c017350c1605dc42be212640c8616d20800891e431aa1a510d2a86965051a1954195c06580216819940ce60678066f019ac19de06a1026c2503808440420041f813780adc8ade42ad02bb815de04e742a1014f40a58052d024308418440a0495431f216e425341ff81ffe077e03e5204083ff03ffc43c685ab03a601df80f7007ca03f603f790e6487dd4fa901d95086021eb1085215680fc8a00942de1b5090f4040082d281f910ab4842a0ca806900204a11cc0ac6167608028fff10dc082644382842a10aaa87510e7a0775077f010300e4c852202d521c890e8a1f2c0b54840a08028fff02d5083f042d287450206839790a4420514872a1a9423440d7e049722db90294171515be8ade42ad81735375885e7032a819cc26c41ff842a2842a0218054890ad40569032a21959195e86550657019601a5e069103508856441f8219d03b301d640ec2076903b521ce83e94192f3eef040142e2a18d51ffe218a10b4a1d140f96040d072f2148840a290e543528237823440d7e0497285e4852410050b8a863547ff81cf41dfc040c03932148840a290e543528237823440d7e0497283d516de0b3e43158190816dc063e42e2218b00de085cd43548182c0978070302ee2188431a41ff81ffe20fe108107d2842b80736073721488325e14f402e2280b449744788208210280b8905aa42ab11bb426b218908d6c3ffc0eb20761104687248200224790b8aa0e110852156c0ab40576057702bbc0ad005cd508ea19cd0ce88655065701950197c0669067701a300d200699069f819880cda0679069f01a8808128b1f0266884ac092a84760211a12942cec18d50a5804e94273a12e809bc84650313012690a8e0644031f218b00c2217a20800891e42e2a13612a1a04cd02f301025326a8656432ca32b80cb40664034881a3808f08b1f0252059c82e2a15b922f20562376f05aa02d287648f2c9ca382ba142783ff03ffc1fbe92100e670fff100b072383ff03ffc0eea07b407bf21cb524203afe1ffe072643aca1488852410010b8a86814342a19540cb80654034a019d82a447da209b0842041c912ee092b04864255a0d48233124482002247941a68673433aa19540cb406540334819a0081292ee0870a12b024ac1001123c85c54a9a013610b9a84cd02b1017982542040942b721951195e855a057702bbc0caa06580c9aa19e00cd60cef023881378092a852c09cf05c5442f811100976056e426ca15880ce6867442e6a1954195c060b0343019780d12069802ee215c8105c85910af90400434a234b90caa065c03398196c2a440409425d84d982002171508600adf456f2156c375886550339813610bce0422305d07fe03b49c1183ff03ffc3ee6842a0218054890ca88656432ca1954195c065a034081a440d1c207542d501da40ed4872443ac81d8484d410051ffe205c101ea1cf40eea077e077f010300e4c875942910439540a288de08d101a941afc0abf0892a24b90ab410a4458f82dbc2cec10050b8c8fff055701d140f6807ca03e58397940941d86214617120ae806b1035981ae81bbc08ae4873844a855f844950ab40522058f8439511bc11a202cea2dbc847c3f790e6492100ecb07fe07ff880ac0e46072d039981cd81cdc912542ad064bc0e6285c45004a16d80942726e208a909521cf07fe100b080991fbe92100ecd07fe100d03df80ed487fe0892a15680a440fce489c0410423c4801e24200ebf03b48804d008c1ff80ea892100e7504a1024b1c9b9006a16a80b4a11260ec912100892a15680ec8992f0a7a017110b6c24ba0800891e42e2a1ff81ffc0fff0fd787f4c0f300ede070f81e690e50879c43ce81e65096209fe03298161c28801f634340a1a110d0a8655032d019700cd20671034501a500cd006760c8887d4d2a3e1c0c425581219090e88df0252012880812841604d7a26790bce05e50b0307fe07ff03ffc09f01f73071701d240ef407c503f181f781edc0fbe43f001cc10fc284b104ff0194c3f48854c0fc787dd1325e14f40497224fc14bc05c443d3a1694279287dc42ad06e748bcc741c22b43ff83f5484f80fb9872307df41ff81ffc0fff03cd21ca1163c1e723f440e1f3ec107fe07ff03ffc09f01f73071701d240ef407c503f181f781edc0fbe43f001cc10fc29f744fba87e043d6c1284092c1f2b36ab040146ef21bc50d4a06ab0352035f80d6c041344972111c22ac1478325e150702a9229bc0a700f3f4fbba1694373e1f720b8894f3208b1ade2a1b1f520ec7040042e2a161c28801f634340a1a150caa065c034a019d82a6804d8426ca17350976413a0800925623330a6f2a1107fe07ff03ffc0f300ede03cd21ca10f38879d03cca161c28801f5103ada16a89084703131ea8684432d019a0977447690c16537209420496394704ac21c506d80aa5044908ab091e4f9c84bb8092a866b4a7b019a50cd68655032c019cc0d2c64460cca8668432a819680ca80694033a99118318064b822aa126c285431fc31b41acc0db012220aa51e593d5b07fe07ff87ab109ec054b0860a7bb83e2007360737213e809f80729439426efc3d3685bc03982161c232898e74342a12ec0cb8067609b306450c6d07fe04ff0412109f604f903d0a1e710d4886a64ddf81a940d4e06ba06ef01b103dfc05c3424484aa83ff016f0095007e142c384651353618e74341212310ab804bb0222032b808b8065e105d07fe029f01500145c1ede44ff013ec09f207a147afa1e710b54047a08c7216f03d941f86080287fe07ff81cd81cdc872b427d013f00b54047a0394a1ca13d94073042de0170d3d5e8dde420c01a94eb3c1001123c85870a2002afc23288681434121a150caa0cae032e019a419dc067a034a019e40cec04954c91811140812855c0c94012ec2a40860b2a7b05c34871848c8f48a7a8109521ea4482421a910d4a0dde02d505c383ff03ffc0e6c1e9b1cdd07fe07ff87a580e6c1e9a1cdd05aa369f05aa0c9781711241076920ae81048421a01a910d4a7762080287fe07ff815d00ed2076a439221d8d0b0e1205090e81d693cf81099435281ac40d661e7d022aa20bc22541b60b3cc14e40a70075c4f2e075e87ff81538382085870a20014880ed2072443ff07235382c8400448f21488147e075d48ca21a050d0486550657019a40cbc04954f25a107808128462299709ef0264063c4c7a41ff81ffe08fe0e7c0400c3c28851502a7015283c6a07e0039821f853c9412083c75041e021903c793c8a8442252d1e43028f07ad8200211d0147e07a74e1001025117e14cd4df684858200a357c0d66045544179e2483ff016f03c629d810ff304014f0f8789d105e1e2306af81acc08aa043c426a1bf08eb3a1a941abe04db087706a5035c01b0c3a86768a08028574021201098095486c4436321a9c0d5606e20373113987ff815d03a9e9dd342de012a40fc0073044ff078090864121d421a8777c0d4886a5035881acceeac10051e3c851a0eee0777c0aa49df743528357c0d66122f08770401431b21a900dce10e40209a59e40b200647032501e9d082804180417810680f32845549e4a1ad122f286a702ad01bac0b301f72080286d84e8586da8200a102824100574035881acc0db01cf908ab05310895040147ff877110a9610c144ff013e809fc051a039b01cc10e529b2f0395a76e0ea1c76843b020fff0edf87454398410051ffe05fd0ed781c9d0a341db443528357c0878840a087b0fff0ea186fd80e569adf0e5304014ed3817091bbc86f1435281aac3a0a759e08029d040ea4818d90db043fe08fa12aa1ffe0539029c076043b0407304395a1ca5145e1b2f0393a43d10d4a040142ba0357c3b0c840a084ea1bd10dea86a70354836f80dca06e302b99bb08200a10e5084c1d6e213b1d7b3b011d600fc11d7703d6a3cfd365e1d511e3d0a2f028d01e25240a487608029d620eb3a1a941abe1d51021da1098212e8574037a21bd50d4e06a9037281b8c89cc10050ae806a4037081b90eaa41005105e4a5a0b8c863643030181c209a8585437ea1a94372416150b068616021305668209a15cc084c160e243a901a213b07fe07ff81fe41cdc87e142de1d3c835281ae00d861d1042552102823ec17190ae806c3036f01b840dc81ad73585040143ff074a509ec054b0860a13ec09f2051a03ce21e85373e0fce42d28170d231c8dde421201a94d6b417190ffc05740e8303d7d145e1d15429c814ec0f429b2f03caa48750d4c86a8435381aa40dca06fc03719b398200a6d0c08aa882f0e7f810050d4806c30209a109025541a940d5606a4035b048bc209c14e0e8241ad8917c1005368604554417873f90d4a73f20d4806c336b10574035881b602cf2112a123c87fe07ff8161c28801c0c0860858dd0d028682434221954195c065a033481a300d20066d033401255325c04ac0e53a14540a8005190329073601cdc879543d4a73587afc7325397073420a700432090ea10d40d489b4b25291205090e81e501e3e992f02d2816d42e2410011ffe07360c9782afc39628b6f0e5c02c7c0e62859d42d28120408e605c44204a16c4c9d410010b6608be0241a126908e604430813040047ff8170d0b849b500c96816c40e6284094230193a82002121d08ba10e1081307fe07ff8726d0ff28736432982c7813fc43f637d8851502a702a7c0a941c7c4e400723139209c0c02909c8483ff06fd5163c05220ed507fe07ff8721c1cdc85890e6107fe058f016283f0c1ff81ffe0727458f079583ff03ffc1fbc8b1e0e651c6945b7816f038ea1c4f03ff07048e05c71ac38169c0f022b21acd0d4a06f3029081ff8212e1e56123c9c640c6b091e431aa7014386e85ad02d702d780c7007dd42c3871450a40051c03b2a1eb9157e047402cea1a410d228655065701a040cac58de0f209c4e0291076583ff03ffc086014400c7aa1a050d088685432a819680cb80660034501a500d3a0668033b0644431fe044e057f216010ac01856123c9c0b4e0a070590a3c0521051f81e251e3c8788423a0161c157e1c20092882b790d028684432a819680cd206680c970495848f21951195e8655032c019940cd60495425601178242414840a441d6a0ffc1c0f0291042683b5414883b1c1ff83818109a0fc3058732c50fff03982161c0a4207274cb11bf583ff03ffc366a0732073726fc137ea851e0395a6cbc0e529bf64352837780c66170e0ae86fce1ffe05220e4906e10372015ccdab43ffc0a421c9e105c919a0ccd07fe07ff86aa836aa0732073721cc10ca605bc02c486f4137ac10c10393a6f7037041c921ffe0a2f028c81cad0e54853836e90fff028d028b80e48872b429c1acd87ff815d0373284f602a58430509f404fc0394a1ca1375c86a5036181b780dc206e402b99bb682e2a19510cb68655032e019cc1a5c12a10a9a05cd87ff86e1c0e489b2f0395a6b5c0b0691230b0b0dde0dd385c28200217150ca8069408d7040987ff816d40e629ba242181ba087ff86e7c359a1c920ab41b9a4230011100976461e22306d4e1ffe1b7c039226e3d094e1b7f213304004a91010250ab815ba0ae8117e435281b0c0dbc06e10372015cc0b0a861602552160d08f2159a36dc84a7087a21a940d7405aa091b0fff0db8a14e40a7007294395a6cbc0bfa1c9e14be117f0aa5173d0c3d0fff0db681c9d21ea45fa0c6c84300db3a1a940db00dde2201040142e323ffc0ae806a4036181b780dc206e402b986d580e529adf0395a6b8808029ad708270c2f0b0b1abe0d579b3e82002171522f26d3a0b4a192f0b8711460950854d082b410050ae80413435221a940d6206d80c7b044a831b21ad90d5606da0378910083ff03f780fc2858a02de1b2e82b9816150b0685ed0c3305c642ba01159230886b348a09ac682181adf82e3218d90ae806520d8f011590d6686b6435281aac0dc206e4037d81b680de20573219d05c643ff015d00a96054d0860a13ec09f2079c43d0a6b340ed484300d6f83d7d35ea04aa423e06b180802863643ff015d00d6206b3036a0377808a885c342e1211290b4a0414020e0106c1f9c864602ad0142822f213c90f53040142e3215d00d8686c44362a1b190d4a06a7035481aac0d6206b30371036fc0dcc045442b9811290b0a858342051abf8a6f219cd0cea8655032d019500cd206682a3f047c095505c642ba01b780dc206e402b9816150b0685e90acd05c642ba016a80b86918e46ef211e40d4a06de037081b900ae6058342c2a17b42b341ff8355e07e142c5016f00ca41aad42a5843050a340a2e03b523d7d0b54047a231d0b1e04ff109a83ff01f850b14437a0ffc0fff02bf0161c330c0fde073721948353e6a620aa486a50db107fe0d4d8430433c21e560ffc196202d5076a8200a17190ffc05740d06216f4095004a90d1fa13d80a9a10c1427d813f409f2196203d0a1da9091a86ba435da1af10d7a86be435281a9c0d5206ab035681a900d5c06d6036f01bcc0d6406d5037d01c180d6a06f803820694034b21a5c05ffa307c0bc405ea02f6017ac0c9685140214818a01ebe841343d4a1320082811ca31cf05c642ef01774325c1ff80ae80b7f02da811511f9c844a42ad01050cbec10050b8c87fe0ce0814601ebe87a94314018d10bd40bff42b282efc0a10850a4288811a8ac141ff833b2840142e3218d90ffc196203b5244e1091a8b7f035d21aed0d7886be435281a9c0d5206ad036881b580e0006b2037581ad40db207040229a154921c8167902210191c0f52850103ce254f90a3004f8025d0106c083a059907e7218d10ab4116302f50135918bc84c70a27063643ff066ec33ba8549029c8129c0a7007a147afa67840f2a99620517027bc0990076a4c788123531e886ba435da1af12a4486a5035381aa40ca886d1036a81bc00caa050202e0a19cc0b6a0646026b23f390972055a0284045c03d4c17e82c2617f3430498d983ff067500ed4996203caa17e82c2605fa0c5697f3831b266bd08f219cf435299bd8200a18d90d4804134ce18123908360453435b21aac0db406f1326f06bc4354998783ff028b80f2a85fa2c7906d806ef193783ff013d80a9610c1427c865880f42876a4cd6228b81ebe847a0246a12a923001aea0b8a87fe0ccfa1a940d74048d446f011e81ebe8abf0264063c4331e4652080285c543ff01a900d860abf02552237808f4047907afa104d099004140c788639d224a865b42ad815680cb819354697018b82e6c64e431b43ffc0ca619744860a27f80e64194e0cb1065f039244460892c1874212e86f3435281ae81bbc048d425405c3831b23ffc3206190102fe81c9d329c196203922425d0de686a5035d01b601bbc048d42540129cc9bc1001123c8430028d0510031ea8681434121a110d0a86550657019680cb80669033801a240cd006760c8d0495848f23ffc0b4a05aa0398a1c91157e055a0218014680ad686814342219540cb40669033401255095808be090f0443093506d90378015490c9417060cac86594657019680d22068e2a2912081bbd0a2f2a350fff02d281cc508e608be090706120265013c1135c84bb09bb05c5426481130135c89df4279213750c2404bc0b9b04ac02432121d08ba045e024c81260081284203215040042e2a5038254209ef0c7c04098239840982e2a1361135e84f80260a156c0bb415f61ffe0732458f109a890406b382002158415fc883f041f013610a8c121a09b2897e0b9b052e0aa511962aab1440056fa1570c73c1a152230865c042f819d826c41001080404bb0aaaa453426cc10012230119608130400434a234b90caa065c03408196c0812919602b0858c43ad41ff81ffc07fc038f01d4c0f0807be07bf01f401fbc0fdf03fc81fd9305a07e14c1921258305e840142c38400c315a8549029c814e00bea163c4379a1bd10dea86a5035381aa40d6206b3036501b380d9206cc026e2134d137e040a0276953e8200a17150ffc05f50b1e21bcd0de886f5437b237b90d4a06a7035481aac0d5a06b1035981ae80d9406d8037501b100d9206d0037e01b300dd206ac026e215492cb404c703d0a114d30a218700c418104d3102844802b0049483ce4100508145b4a08008401431b21ff808268414020d810740812865443250191c0caa173c034083f390ab415ae080285c5431b21ff8083c044c02b08104d09a68448020d810740f38860b03250191c0b9a973c07e7215680ad6960b4340a2dbc0caa04aa465f0237808f404234216076a8200a18d90ffc06944697219540cb80681032d860f1083c05610209a15ad0836041d02ad03f390c94064702d285998200210050ffc15630204a1da9082805aa0209a109c246c400c2f4485493059161a2c5115630b9b058a2c6107fe05ff058f10fb286f3437a21bd51bdc86a5035381aa40d5a06b3036501b381b5c06c0036601ab009b8892e426385a580f4289bf0aa901e710c18060b0c0601f850b1440e2080285c5431aa1ff80b0e045342238104d2040041e0213814f11ebe9551032601da90c7c9563035021735195c0abf0309018b80d3417a20800840142e2a18d90ffc0ffe0b9b212cc0bfa07fc038f01d4c0f7c0f7e03e803f781fbe07f803fc81fd92c60858602c5058690fc29798080185e890a92163c4379a1bd10dea86f646f721a940d4e06a9035581ab40d6606ca036a037781b5c06c0036981ab009b8892e4b4b024bc0f42845342238126c127c04490209a40800f38841e0213814080a7895510283832780ed487a942e0a558c0980097f02d28173520228fce4226816e00ab4582e2c7886f3437aa1a940d5206b3036c01b000aa49545125d04a1024b058f10802891e42e3218d90ffc06f3437a21bd50dec8dee435281a9c0d5206ab035681ac40d6606ca036701b600dd40dde036481b400df806cc037481ab009b8900302f605968137e0453422105d890a9204a9029c0134d0814153e4276a19200b8285a507e722afc0ab4056b4ba710b282a9259e40802891e431b21ff82a7c879c420a0107408360647032505d352e78056007e7215682e76856b42d99150848f217150c6c87fe03238192814be173c03d4a3f390980055a02e6a5ced0d2c85b322a706490c6d05900b3104004859215f50ac214c90d1107fe07ff05cb90e32871c038f24275163c40e20b8c87fe07ff058ad2c7a85860b1e21bcd0de886f5437b237b90d4a06a7035481aac0d5a06b1035981ae80d9406ce036a01b601bbc06c4036481b400df806c0036601b4c0d5804dc48018131c0bd811fe0b82a1fa9163c3f7e080285c5431b21ff82ca0858a058f01ff00ea6078403e801fe00ff207e14b5705b35092c165a04df81e852dae85490254814e00a0404d3420f010282a7c84ed4322819200a1005c143d4a16a80b4a076a47e72558c157e055a02e6a15ad0c4816080d05055242948114d088416d10b3c953e83ff010500890164d2c97092e4b4b010050b8a87fe03d0a114d08840447024d81124093c0413481001e71083c04270281027b80914050703b521ea52ac6052a02e6a13a5157e055b033ca42bc2b5c15802d26092e4aab01ff80f3895450b4b01e850c2409ee0229a1ff808840447024d840800a040f5f428381ea50a5404e9431716228200a267c2a96104e0ffc04960b2d026fc0f4286120229a18d90ffc04420b3c2112020400f5f4b3ca1524095204ed4324017050b4a0fce4317015680bd09548224b05310aa504004200a1ff80ae8044a43ce21028082809ee0269a14e00aa485290274a19e10cf286550657019500d1406820204a15ad15bc844c0819a494416de076a423d04aa8200a18d9133e05390229a104d089009be027a231f830c41ff81ffc05fd0fed04004b2485c583ce227b8274c19e10cf286550657019500d2806820204a17350ac2055b0ad7053009d916352c7107fe0b1ca17f43fcc555c2e3440e0afc44944232a55560ffc163043fca194c87ec494456f4171920700baf42f60405426e4585d2c34161d081c017190ffc0baf484e817d83ecc19e12a8e17a20c6c8b5f02d805c283ff01fe50bfc1f620ffc0b1e02c687d983ff03ff80fec85fe1f5d05c6431b212e409b415fd4302858190c3843de0ac0061208d0056b894305dc85bf05c182e3258090d4a06f32aaf0574035981be408a684eb183f15e9435281bcc200615f303ff03ff80fea109d0fed06c2094105c64af8155782c5058482e3218d90ffc060603fca2c78207e187a0ffc0ffe035881acc0d7406c7036c037780dfa07020382857650ff287f5432982c78826c10050ffc0ffe0abe212582b7a15bb03fb217cc0bfc109d437a237b90d4e06ad06af036f80d5810030adf2129c08ac845342c58107008268565085315810aa504c20261953e8adaa56040ca40630022b21700325c1001080285c643ff0560408a68442020e019480aa484a702548123408ac85c142c302c780b1a071e03a981e100fa007a943b521f650bea0baf437a237b90d4e06ad06af01ab0082685b5020f010a51f9c8abe02d18156808c2056b4340a1a090caa0cae032a0197824a2082e08130429082704534200a15d0083804ea089507fe07ff017f41efc0fdf03fb255d0aae411a0247419482ae0114e18be10450c970401420e012780892093e02632192d0c600c5f031406348288018a0284c553024741a511a5c8655032e01a040cb655560b2016560b8c892e436021aa40dea05f5175f044908a704004204a4944a1341124277455110d4a06b3035d012290936114e088e114e0cd0865a0d090681432a8699832d0668824f04538200a17190d4806f30209a13485d7c15d0a89c13a509d089ee09bd05c543ff017350be08694432a869b827c012f026cc1001123c860a0311042c90bb88594420a812602324169c0fca855a055f952087ff01ea10a30543e0800885f20b111570b8b091e421805468092a8470243d0400425601219090e8472022e8409858f859e8225045387ff0169c223444961ffc14bf0f5104f8026ca1361097804bb235b05524a2114f28225811d4a7dc112c08ea108e288010260d521b020c6c853b064f024b923b6170e08008654065f010250ac2425a0cb032be125c86c0435481bd484bc100508f2101208a70531084ba1bcd0dea8dee435281aa40d5a06ba036c01b000d580552449724120094e123613de04c809b105c54295013e0097413c948ed246a10cec844402bc819702990068502e6a1580810c12f40ab820ba097a055c234311a908130400434a234b90caa065c03408196c2042856108130ffe0a0681d9d0960142d42c30162c0b1c0fbe47d7250cc2792079a4a2004f810d028682432a832b80cd2067c034a0197819fc14540a4821108089014a1212f10c7125d04004200a1bd51bdc86a9035681b000d58092e4209a1284083c10074204a12f40ab80462105d0c1e0801814c428da148846cf21a9c0d68114e080085c547ff02779097204d944d7a27bc0a8204c703d0250d10d4a0d7e06cf81bcc125c84a1029c8401d09ea92c5093601735081284cc023112de82e2a3ff820908434035221aa10d4a06a9036381b380db006c003660277909dc892e425c81315137e89af42ec014e40b9a85524266144182e3211240a6014474824210d00d4886a5036381b38183c09de45df84c5884ba50d4379c12290aa486bc435486d9828e8f5e82e2a19510cb68655032e01a041a5c0adf456f2156c0ac017360d4a06b308a70673433b219540cb80654034293e08a0da425d0de694244352810c481b4112822ac157056fc485c824410050de68dee435281ab40d6606ac0209a412084c4425d0dea8dee435481ab40d8006ac0497241200a4444e2206e0d7e029111ef84f7910f8200217151ffc12f509e3a14ac08bc04ac0243a19950ccc8668432a832b80cb40654033e01a500cbc0cfe033a81a102792079a49f004f6527ce0409420f04f28258a05cd495081e81185e102407df249587d741715097a12ec0221814190b9a85db105d040047ff016180b16058e07df2473c7d7410010b8a93d309a90102525d817360b8a841e09e504de40b9a84be04d7a141109961402276e100609f004ba09b304004200a17151ffc1260094f84b740f34932509a104da5083c040209d50173526f286f3437aa37b90d4a06a9035681acc0d8006ac04972104d095a044808ab040042e2a18d50ffc0ffe07ff812f809b289af42a3029f80a8204cb041f81080084404864332a19990cce8668432a832b80cb0065a0334819b80cf80d3f065f833f80d120693034581a10200e84a64280011180a0a862402ec8176c0c46056e031f216d00b7405880afb040142e321788175e860e09b5a1a940d480d7e0209a24b9200604480256928a837e8400c30f410010b8a85c649a9017350bc412ec0204a32bd0cb0066b0803a1284125c8d7e436021a940d5206fd037a82ebd2006060e0c3d0ffe025f01365135e89ef026381e81212e86f4437aa1a9c0d5206d00360024b90a7213d6080285c547ff04c54264405cd425f04b1509b286f3437aa27bc0d4a06a903d021acc0d800c2f049723ef9095a0456422aa489408900fae4209a161c083c49da123c8696496492d7848f217150d5086ac435481ab40d800dee049724b14094205cd48e0849587ff04a8425d807a0461783ef925fe930c09630fae881221bcd0dea8dee435281aa40d5a06b3036001ab0125c922502568456820023ff8257a040947d7232bd0cb0066b0803a12848dfc3ff8125e095e093001e690892129f252d04ab02388486825e822fc09b289af42a301504099804874332a19990caa0cae033e033f80a0014120ce686754930a19540cb408bf248f0400434a21a591a5c8655032c019700cca066b032d8401d081284ab045f84878942a19600956454a0b0e4a360b8c8ffe02ec012f8175e84d94617027bc3d0410011ffc12aa432a819500cd204094803a22fc249c84ab02c38121d1f7c86684617819680f40867525430ffe033981a04254207a0461783ef90b0e056015bd09ef026504d8820023ff80b0c058b02c703ef91f5c928d09271292884ba1bcd0d4a06b308ab12764204a15800ca8904215bd11964340a4968342418791bfe86ad06b7045586570698834a21a590caa06580332819ac090c88df200f0574022aa1acd0d4a06e10372015cc2c2410010b8a924e0204a19510cb68655032e01a041a5c47320b8a8ffe0266813240b9a87a0434a230bc0caa0fbe4340925689170400827c012e824aa84d94339a19d50caa065a0334819a09104161c8cb414a809f004ba2487060b0b9b0400421602178204c22fc0ab80adf4340a1a110caa065a0334819a0200e84ab090f0400426ca19cd0ce88675432a832b80cb406540334819f019fc06680204a401d117e04ab02822120908e01402105e11560ce68675432a819680ca806690334122182c80b2f88cd082e8200a10cc086c104e093c115608129007446f812ac243410050864043508270522090b841208a141ab10d5a0dee212f093e086210e7882091ef825490ff8200a481d08b4045b03a901488091886ba4352909988fda41210d4886ac435281ab40dfa0dee08269097831b2149c0a50154a0c6c91f54293814a00a4410180aa511e7031b21488208211ef45af91e3889c092e836c2478036d417190ae80bbe0abd05e10abd06a9208b11e223c906a50352104885b705c4882b85c486ef21bc50d4a06ab035201ad82090115a2092377a0a5404f8025d013650ce68674432a832b819dc0679026f04e5856fa46580ab8102615be855b0b9b05c5432a2196d0caa065c0339834b809ac84be0b9b10080d2d04a8125d092e436021aa40dea4092080084f8025d0135909b284cb042f81025235a86544305817710caa34be0ac81736080085c542658133082b4195432a419cd0ce886550657033b80cf2414609504242088620ba20861606097a055c042f826bd230a20ba195c197a0812855c042f8adf82168158456f410010b0e0abf0892a452c56f423bc204c170d1bbc86a506bf01b0c095424ba0d4a377a105c84d948a1865e82de01159095486b3435286c3887a86d8836c037782244154a099608ef084704004339a19d90caa065c032a01a14228c10260a40443a080085c5426c21359085a085f025f010252230065b42b5a19700ac0446608008673433a219d90caa0cae032e019500cbc068508a48416056fc42e50b9a8681432a8694832c019ac24ac429c31b412550d0286550cd30676432e068582ae105888a20674842f812f408c620ba085a05630add0cae0cf30cae0ce91071212f040142ba010a008ac86b3435281b840dc805730b0707fe07ff04485094e04a8022b21acd0d6c86a5035581bcc0db406f1080181549224407f5084b87f682ad0161c157e15ae0c2c159a21e418da0ffc0ffe088e843f83fb443f81ffc07f52135055a0fcb0d2e0b9b04004340a1a150caa065c032a019d80812842d026484d883ff03ff821f890f9431b243f9094e04a8022b21ad90d5606da03788400c0b84864a0aa505aa21cb103f209b07fe07ff043cc0fea07f6422b21acd0d4a06f3213b104121e3064a0b85092e4801811590d6a86b6435481aac0d7806f102d501239093a1712218c123614be154a212a1bc208ba121e08580473090d06580d2d05c6431b215d00b7804564359a1ad90d4a06ab037081b900df606da0378815cc2006058342c2a17090bda0c7e0325018650a72154a20281af2193c2dfa115c86bc435486b583ff042f509fa09fe0f2b07fe07ff839b909fc1c9e080085c542b5a15b117be085f0216905682bea15ad0d128cae0d05047e091705a908488571831b21acd0d4a06ed063f0b7e86ef241244974170d0de086f1435481aac0d7806b620e705c642f9817e05d7c40dc0de6425e088e22ba2128171a0996108e0d521af217dc05f1175f049c0aa510140dc110570b87040142e323ff8155e055903e6a41dc0f86855a03e3a16980b868dde46efa1bc50d4a06a70355835f80dd606b60497222b90936416e0b52057142e1a416837041239093622ba0de686f5435281aa40d6606ba0360022b9091c849b125d05a602e1a37791bbe86a50353835f80dce06eb04972164008d205b60b2d06a90de110382049042d081310170de3040942e6a196d0cb834ba208224ba09bc139218fc18da127c1156099a10260b8c863643028181830f41a946bf4100508620434082706c0205104bc09cb068a432a8681881b8d7e855f8afe86ffa1ab41adc115a123c8fff039601cc824ac1bcd0d4a06b308ad055b02b0103182c0a15d42c1424790b8a902b024aa1fac0fe017360b8a87bb07bf85cd85b7092e848f21f580f6a12560b8c8bef02f90baf82c3856d8200a171909a004d10209a2ebd0d5886ad1bdd06da435581ad822b41b2d0d5206b508ad044808270400448f21ff80f7c07d007ef01025092a8caf432c066b848f23ff80f7207e9092b07fe07ff01940193e1fda

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 10587 14682 == neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 10587 14682 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.sepC 1 (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), (m.upC 2 1 [3, 0, 18] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [5, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [5, 23, 39] (by decide))⟩, ⟨(m.upC 7 1 [3, 23, 39] (by decide)), (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), ⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)), (m.upC 10 0 [14, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [4, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩, ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 26, 2] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 26, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.upC 18 0 [22, 26, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [18, 17, 23] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.upC 27 1 [31, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 14] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩, ⟨(m.upC 31 0 [30, 27] (by decide)), ⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩, ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [27, 63] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩, ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 1 [43, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 45] (by decide)), ⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 34] (by decide)), (m.upC 42 0 [40, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.sepC 44 (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [42, 38, 14] (by decide)), (m.upC 46 0 [42, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩, ⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 52] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩, ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), (m.upC 48 1 [56, 32] (by decide))⟩, ⟨(m.upC 48 1 [56, 16] (by decide)), ⟨(m.upC 48 1 [32, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩, ⟨(m.sepC 51 (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 35, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [49, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), (m.sepC 53 (by decide))⟩, ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 22] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), ⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.upC 59 1 [58, 57, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [57, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [57, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [56, 52] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩, ⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 54] (by decide))⟩, ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩, ⟨⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 5 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩, ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), (m.bitC 19 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 31 0 2 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩, ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 50 0 1 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩, ⟨(m.bitC 57 0 0 (by decide)), ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 2 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 3 1 2 (by decide)), (m.bitC 5 1 0 (by decide))⟩, ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩, ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 17 1 2 (by decide)), (m.bitC 18 1 1 (by decide))⟩, ⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), (m.bitC 24 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩, ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩, ⟨(m.bitC 38 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 41 1 2 (by decide)), (m.bitC 46 1 0 (by decide))⟩, ⟨(m.bitC 46 1 1 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 1 3 (by decide)), (m.bitC 53 1 0 (by decide))⟩, ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 2 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 59 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩, ⟨(m.bitC 61 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩, ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩, ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩, ⟨(m.pairC 8 0 47 0 (by decide)), ⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩, ⟨(m.pairC 11 0 26 0 (by decide)), ⟨(m.pairC 11 0 28 0 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩, ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩, ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 25 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩, ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), (m.pairC 19 0 32 1 (by decide))⟩, ⟨(m.pairC 19 0 35 0 (by decide)), ⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), ⟨(m.pairC 19 0 56 1 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 32 1 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 47 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩, ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 25 0 28 0 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 35 0 (by decide)), (m.pairC 25 0 38 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 56 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩, ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩, ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩, ⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 44 0 47 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 52 0 (by decide)), (m.pairC 47 0 52 1 (by decide))⟩, ⟨(m.pairC 47 0 55 0 (by decide)), ⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 52 0 55 0 (by decide)), (m.pairC 52 1 55 0 (by decide))⟩, ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126)) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = false) (b116 : f 116 = true) (b124 : f 124 = true) (b126 : f 126 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 87, 120, 142, 155, 193, 214, 233, 249, 253] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| neg 43 ||| pos 60 ||| pos 71 ||| neg 77 ||| neg 96 ||| pos 107 ||| neg 116 ||| neg 124 ||| neg 126).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 233/2=116 by decide, show 233%2=1 by decide] at ek; simp [b116] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek
  · rw [show 253/2=126 by decide, show 253%2=1 by decide] at ek; simp [b126] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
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
  have extraU0 : Valid (assign p) (neg 56) := by
    apply CertH5.negOk
    rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (assign p) (neg 48) := by
    apply CertH5.negOk
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (assign p) (pos 38) := by
    apply CertH5.posOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3)
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b116 : assign p 116 = true := by
    rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b126 : assign p 126 = true := by
    rw [show (126 : Nat) = CertH5.slot 61 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b32 b38 b43 b60 b71 b77 b96 b107 b116 b124 b126

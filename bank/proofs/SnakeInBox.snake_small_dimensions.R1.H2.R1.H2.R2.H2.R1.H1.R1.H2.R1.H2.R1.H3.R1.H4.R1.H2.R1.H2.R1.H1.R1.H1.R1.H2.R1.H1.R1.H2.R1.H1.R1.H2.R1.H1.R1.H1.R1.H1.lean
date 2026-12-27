import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 91818415939715)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791))) (.fork (leaf 110510650499207) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701)))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))) (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417976457)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817673) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 118209782145159)))))) (.fork (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644171)))) (.fork (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 121506572230805)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 122606352326811) (leaf 87421577519247)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811120685952352403462))) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 57727112241189) (leaf 89462576903014139050622984)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 59927477723149))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)))))) (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131403384938639)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751783057)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460787) (.fork (leaf 134702859460773) (leaf 134702322458773))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 34638307680279)))) (.fork (.fork (leaf 30239992635415) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719513) (leaf 136902151184567)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))) (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 97926681079912863791333380))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768226848834) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))) (.fork (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 128107132035209)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403999518663131274) (leaf 1679437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625469003) (leaf 59929625468997)) (.fork (leaf 51132458639373) (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121510062301381) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1712209)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 114912724066449) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 64327672078421)) (.fork (leaf 51133264076821) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 134704470319301))))) (.fork (.fork (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 103972048106303450790821912))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136903762043081) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301))))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 143871470702081848601313436) (.fork (leaf 1826911) (leaf 69825498701855))) (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579551) (leaf 144476007398866557538517150))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690018385) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))))) (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147)))))) (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031205))) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 130307497681061) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528306044981) (leaf 68727329300565)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 69827109511223) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))))) (.fork (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 136905775456441) (leaf 141303956283625))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443)))) (.fork (.fork (leaf 8255332411) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4260103)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489)))) (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))))) (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4210991))))) (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 4227389)) (.fork (leaf 4243773) (.fork (leaf 4292925) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4325721) (leaf 4227421)))) (.fork (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725))) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729)))) (.fork (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4309359))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4276601)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4505989) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105))) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))) (.fork (leaf 4440509) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4424145) (.fork (leaf 4456913) (leaf 4489681)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522453))) (.fork (leaf 4538837) (.fork (leaf 4407767) (leaf 4456919)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 1925131)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))) (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 1925139) (.fork (leaf 1925267) (leaf 1990675))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))) (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 1925155)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 112161460944936) (.fork (leaf 113260972589096) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 109962840309806) (leaf 113261375242286)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 112162400469046) (.fork (leaf 113261912113206) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825065019) (leaf 13825957966))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 1925179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 13825065027) (leaf 13826023502))))) (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 113263120072776)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 113263388508236) (.fork (leaf 14698512460) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5b19d4c77cc3d7523a98bae874f27b5309c9041a87fa4103215289cd4c252c3a960b4b0b79877cc3fe6083b05ad856ec55530b3d0ae985d8c16c60d230b91892a63b7a38a985d1854ca51530ce905ee4c2a6100235290b7982bcc62520981069185584665317630b3c828ec5a531df306154d4a6100237c9059e4e4a62de61fcb0b3c4c4a610020b3d05798556c13021dbd0ab0824e4151a0a790415830ac2c5609f30ef987fcc19d60a3b0ff58e604614137c98fe5820ec2cf208790bb182d8c2ac2168306918fc224b930aa11f404e726106a159505cc822d42ad60b6b0b79877cc2ab60c2b1fa4821e245931d531e64cb92414752cc98b79855aa699331510ab5493262de609f30f1582cac41930cf905fc4fd26167a1d4311844dd263ef20b790462876e2569309f30f0d4cd2618b60a5b0b79827cc10361e1b05e6874b2529315290be882602429327f10aad4f9261a1a1dcc9724c77cc19753649854985b4a4c9315ed0f764e9262c760bf30f2d4c926197622498ef98596a789308790690859e2689309550682491263d8a1f789c24c5bcc3e560b849824c3004180e0a070483829ec3cf61f7b063d82b1c3fce1641056985fc42f6a1f249cc4c8ac448812989860088c042b9121898579826027d131dd319b88274c3da60b131544c5e4c2d65328986038241c14f61f7b040b87f9c4de13889840082cf43c7216391f84c76f4130237098fad89c263fe617f29d84c55ec142e33709984cfa44135123098fa1876f27a131ec91684c7fc42c8135098ae485b243d9216890af8826a24213393104154f8263d1209a89704c5bcc1075360985d68574417613a098400820d4183208b50ab582dac2de61df30579830ac14f220098f3087d8413012ff18f91894c4730127f18b798316a77e309f304554afc63ef6177a99f8c23643eb23df18bbe8b7c6157216409af8c5dac2ec60bf30b1d4a7c618f6097b053d855ec2bce0a171378ccdc43da53af190c885b2255e3337104e94cbc615a216049178c556c3ab62cf18b79827cc18b6179b1478c2f742a7930f184b08238413013f7199b8825d25ee3163b1bb8c22d44ee30bf30bb54edc61352153111c84cdc63ba60cf3047985aca5ae31e5904124d5c62b92173d0531820f43d620bb10a9887e1473620a7b068382c9c12ce09a90be685df412aa16050f238251c2a8e1e7b0abd87dec170e16a7057d8329c3ef217ad0ffe8300c14421e6905564e6c62b92173d0ec38591c3ef209050b0287ff412aa177d04d488ac672021d669e58ca4c42f352cb18b9e85df475a228b09c58c29ec13f528b18ae485cf42efa2c310ab38759c12621e7b0abd87ac4168e17070f68828146b2125319e2882012726309f305954a4c613e61d5a9898ce9442c8121318abd8759a7c6315c904fd857ec14f61e7b06838791c135209550b024b0c61802173d05ac85d642c8230318bbe880c62ef61f7b0bb34bf4618020a63041e825e43b0e0b870bc3829ec3cf6157b063d8341c19f60c870efd87a9c59a2164104988cb4275a309fb1568c29ec12cd32d18f58876c42ba217ac9668c30042b920a63041e82b444fc21eb105d8820842a6217ad04d485cb412aa096891a8c57243d621e450f688954617aa09a89ca8c28043ea129518ede8c5462de6155a90a8c27cc2b553e5185fc85fe43e461f509328c761c2ef13a51863d8a94614f61d869928c5fe42ec63c5185958b14613e60c3a9a28c7bf43aa5245186008572412ce1d670bb3829ec2af61f7b04fd8301c2e0e177b16f048e462b920d070ea38d64613520bd505224e6462b1216c894c8c7b246323096710c8c29ec180d3e91853d8341a5d231f790bbc85d6475231f390bbe4aa46151209a89948c228c12c52291855c85df27923173d0be18570c2ef92491840082cf4129a1e4d1a8882a0c13020bf50ede49c46106a0b3d0ede8320c2aa616530f728344a6a230b3d057985fcc2de61ff30af5820ec3eb61e4d05b185d8c150609fd0ede4884658220b629e08c20ec16c52c11859e825343c9a1df50541876f2602317390bbc4804614f60c7a9ff0c2cf412860b430ede49f862b920ad1051087ac42be2153104d44b7862d921ec90b20857c415a209a90f7487ac27dc309c90ae987e7410ba093c9d70c5b243d921e8905f8826a279c30801041a82cf416221711170082d146a4237a104c082bcc3de615f30bf985bcc13e61df30ff987b2c3f9615eb041d87bac3a961f5b15908bc842b5a0ac305b185d8c48c21f3d04fe87a347d012461841a82cf43b7a1683063c829e415ca15589bd0c2004167a0b110b888b8046a4209810579857cc2fe616f30ef987fcc11d615eb041d8752c3eb62b210ad682b0c16c617631cc08348c5e421dbd05418c2867d021e4d0b0e830325e4309c90ae9878cc126615289590c272410fe0adf0a944f4862e7a0a0305ec4d48610020b3d0eba82dd42ebe093f1a008fa046c4316f30af549886180230210f648581c3c0e157b05bd877ec2a4e0bb10be08773260430c010ee0820845f830bb11620877324f830c010ae485cf4107a16c906038581c3c0e0907053d855ec16f61f7b063d85e9c2cce09670efd87e1c3fce16410fbc85de417820cd90f5885df418860a43060e87b4c3bd208f30fee4ed062b920bb10ed8827447a831e3104d44b50618023a410b648581c3c0e157b05bd877ec2a4e1db10ed08573274830c0104d085e843b6215cd1620c77ec2af609269220c5cf43b861ec30bbe4c10618f6097b053d855ec13f60c070b8385b243d9215c905d8876c42cd21ee904d44e606135a1f230bb14c606175a160d0ee64fa062b5a0ac30b264da06178609c30bbe4ea0618020c070ec385b243ef2097904e182e84610216409440c2dec3f0d30818b9e831ec2ef60a7b0fbd8761c2ece1f7905e185df2460316d104e88b4062c82350184d4825ec7203157b0b834a406180215c90ac8876443d612e018400827242d5e09af0fd7826042a5215f31600c77cc3a95340184008272415e6094b04c0822fc2a51) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db30451485567e9237091b6c4b9566bca1d869b2ac774c12ce1d67053d855ec2bce0a171bca4b15618021ed314f885f9c16f61f870fbc85de416b22df09bcaccdc42d660b930f694ae563bf637151412855ec15723e989acac5cf41a0e17071672829ec2af61d870eb387de42ef2175911484aa562e2616b2994ac574465f1229586838b394592b0a7b0b9c89942492b09d31c4ac224c2ef928958fc987b4a612b0a7b0abd827ec2e0e26e49b8ac5cf413f61dfb053d855ec12ce1787168aca8542ef93515853d82dec102e17e713784c45614f6157b0683877ec4dc93615856e831ca4c2b32490a9e4e85615420c78950ac5d643ef132158f4d8316c60293c15861d858ec13e60bf304cd8796c602b0cdd049e480562b261e529ff2c271c5fcb15c7053d879ec2f8e0c171fb84cf9668a208a291f2c20ec64ca2de58b798fee26bcb0a7b04e349796106a1fa3056a8761263cb15c90ae887b442afe09df04d449b9611fe1ddf04bf87efc45cb31691b044f396175a0bb09672c30041a0e1707053d855ec3b0e097b10fc4fd96167a1e2316e285d8a4ecb15d3041d8c9942de6175d055d854ca5acb3da90a9e4d59612462f2492b2c20d42ba615450f9a854f47ccb15730431854cc17b609f30b5d4a9962b8a08249932c20ec2c7616f305f98252c3cb63da90e9e4a1966f4a153d0e9e87d742eba35a49bd2c2cf418b61e5b0b7982fcc2ab6163b1952876f26b4b09c9059e8574c53b216f3041d8ca943b7a0b5b0ef98752c3d762ed89952c5d0c124609629e52c7d7453b12ca58bae82c8c3a7a3a4904b14a2963cea316906698fc9675f20d069792c5d0c2ec537259692832746ff13b25841a87cd47b52392505b14f4962f1209649692c23fc193a35c49292c5bcc1895392597048252a524b27f10a9e4c4963da209a89092c2004167a083b051d85bcc3be60af30aad82fac13021dbd04b08550c151a1e4c9412c300413f61dfb053d855ec18f6178710fc4ef162e7a2c310bbe87de454a2096696e2c33f43f6535c58600857242e7a1dd313c28590418f6167b053d879ec13f61d870b1382a9c2bce1fa70f3387de42ef22c3106218290c53e21ed30b6982ca411661e750f58876c42ba2384496a2c23e4130935458ae9878ac3e560abb047c854cc3f4609849722c574c179a082d040d8286c2de60bf3041d826ec688b1d630fd1854ca708b0a63041e85eb4107a09cd0fee87db417d927858ae48774c15a20b590fbc82e1c5d0a1e7b064a87a543c8e160498c2c7de42ef21f3916184ba1618021d870bc3829ec2af60c7b0683877ec40092c858f3a87b4a690b097b0bbd855ec3ef621049842c7c442a7d20858600877843e220a110b6f831fc3cfe16d70b208f41618f6097b0bbd829ec2af61f7b0af388416142e176715024b8167fc2171d1302c556c4fe21d3c9502c5cf43ba629f119b887e4c172609d31c02c5df4500b0b130b594c01616f617e69002c590462d20ad10f584dfe61802173d0ee985b8c3dc615ef0b698579c2fce0a7b05bd831ec3f0e21f99934859027df31641066c85df26df31f110fbb49be612ce177c9d7cc29ec2bcd2af98f3d8779a65f331690f5848be63e220b110b474b3e6139215d30bae87d745fb128f98b9c8590261f31e7b0f23483e6106a0935061a821926ef31d3d0ed9854ca76f31f030bb94ade6167209d50bbc8e1e42c892d79840082cf42a8617430ede8556c3eb616f30ff98322c2fe617310f988250444f3166104c04f1e616461532963cc7e542ff1347985f187c7248f308dd049e4e1e654a21d46943cc27243a7a17a90fa44fee6139215d304a582aec52d2152895dccf8242d9133b985068773247730af30af985fcc2de61df30ff9820ec3d761f5b15544fae62a4e0b7b0f034dae6675215f2935cc247468321d3d0eae88ae653b2153c9e5cc20d4167a15d304f28c7a42de61fcb0ab5820ec2cf20a790bb182d8c2bfa16830b91857e43b7a08b505ad875cc44b129398b13880442c812139848e8a3627c73158d0b204b8e618b61e5b0b7982fcc2ab60abb0b1d8c96278730c010b138249c14f6157b063d8341c3bf63b410b204bf662a52153305a587fcc2b752bd990048200267b3152911eccb00416b53dd98bd187e8c3b7a1e230a994e7662d4a15c494ecc27242ba6094b055d8bb66503215289b6cc200414c20b6104c04ab66114e32d98f3d8789a45b32a910b204f36614f61f26966ccfa4462d134d984008758418c20980946cc27242ba60af30af985bcc3be60c5b0ea587aec68321d3d0a9e8b566703215289aacc5bcc44d125598ae4856742d9a2e5910acc28643c3209a8972cc30042d921ec90bd08b42254b31d73045a4c9667fc22aa8912cc77cc3d761532962cc757468b315730a99491662d8a1ec50f778eda418dd20598a9485dc43e912f998f3d8281a6f330801048e87d242e9208f10684826027b331e470f3d82e1a6b331fad0ab64966618b616f30aad8fd24663121998ef98592a7d3317870bbc4ba6618b61e5b0b7982fcc2ab60abb0b1d8aaa2793317490bb4854f269331fc3124cc2834133a1dcc944cc30043ef217790fac822e42c8137198600824443fc21640958cc202419913319859e8596c3cb61df305f9830ac2c763a18948cc2cf42d16098b0ef987fcc18561e3b1d0cc29e42cf2176305b185a0c583315fd0ede4d066123a0b5d0e9e4e0663aba28198eee854ca6033098b1af448066100209c90aad82d6c3eb616f30ef987fcc19161d4b0bf98d7a63e6208b1062885944529131e9840082cf415e6155b055d8aaa414761df30615859e414f217990fcc8260471d309390ede4a3a618b61e5b0b7982fcc2ab60abb0b1d8eda67e922aa895b4c24743a7933698ae885b14120a0d05052a85f624ad315290eb887d2252d308dd0a994c5a62b921619048c826a25cd30c010ee087f0474d30b050eda8241264d30b590fbc489a610763c698bb182d8c1a46172310344e1a62de6155b055d8aaa240d30b3d0ae985e8c3f4627a98ede8eea62a66) (ReplayFast.packedGroup 6 0x1d6b0bb58f7f613e60bf30f6d858ec1146176294fec31a4116931fd8b8e8985412a53efd8af58316c189a26fd8616874f275fb08a104c04abf619121548997ec2b1c5f320cc89e7ecf12410012cfd8b798252a69fb15f504c0493f6615a24409c7ec7b242d9217f1107ec56242c813f7d92aa82cf25efb0c110af0859024efb0b491dbec74f456fb22490b254cdf63a921f490472832225afb0c0112d68f41472fb0a110ef08590262fb0b65050a8553c16e208249b3ec20343c59267d9c3e8300274fb1dd3063d825ec14f6157b0af38285c74ea08d29c3ec584417c21640983ec341c47ea0a7b04868589c134e0c670af38e3d2677b083504728b6f27b7b175105964b6f6100209c9041a82cf411320a990fa7820bc2a521f55058487692757b364d1fa48d7c2657b0801041a87d743b2a0b710512826ac3b5616f30ef982bcc175608cb15ae829a42aa20980999ec314c2baa17890eb24b4f61802173d046287de42ef21f390b9c8fbe27c7b09671b2a829ec19e625749d1ecdf542c4d2a3d8ae48341c130e09c70bd3826a42f121d65060e826342b1a15b89feec5724136a1dd50aea88ed413512bdd8600857242e7a1dd31eae8579c3bce0a7b0f3d8341c2e8e09c704b38205c1a2e0ac704d48cdc43ee617890b598759412ca17130f5c85ae43b8a177d0b208795413b2160906524ad762c7217090fd248d762aba2b689eaec5cf42da61ed30b898224c66e23655060b85df43cf6098d0f5c8239c2c852a5d84f78c67414f616470b738579c4f3a24410ab382d9c40bb1e7b05bd8571c118e3e9c93cec300414c63d050b6987b4c2c821713044985ed415a209a30b824c6762e8e09c71f4ec77143cc92e9d860083444102216409d4ec85642b912a9d9b8c85dec6a3a249c9e4ec774c3fce16171a6a49276513a173c9c4ec29441161289d863d85dec531a29f1053d87dec11e61d930af385d9c4929231d9b8c85dec7a0a351d8fbd85d9c4881391d8b9e8e07414321e8916d685b241126171306038241c6caa0a7b0fbd85df4102e1fe71d1a4e0762b92173d16f68224c2e2623f51b2a826a42efa1e1905f887e4c65121ec896f6c57245b5a1e750f0c8e73253db1799042c8315243db17651f76c565411692eed8ec48314c13aa0b390eb28271c2b8e0a7b0f3d8761c2ace28ad11464a3b63b0e1f871ffa829ec16f60893040b85f9c55e12b6d8b9e831ec12f6177b053d855ec3ef615e7050b85d9c66e228ad0f698a63413a61d931c4a4a9b6791a177b1e8287dec2ece28ac9a36ca2341991246d9af28579a70db0c55045a4a1b62af6306d8b83826a240db173d0ee98298c13ce0817068b85acc17261f730ec18318a5b5b31cd1cc88ef324b5b173d0ee98c2b4515a22ad053d8205c66e216b305c9886d458aa2d149156c5cf43b0e15e70fbc85b4c2eb229d49456cda042e7930ad8ee98259c3ace0a7b0abd8579c142e337113e685aca465b173d06038c73414f60bc304e189be2525b0c7b0b204c4b62c720c390f6a4f8b618021dd305318578418220b110b20831ec12f63d05053d855ec19ce15e7050b8208c66e216b3044989f3617260ad29de6c30047a0a31cd1e8448f364e9a1d2c9ee6cc04463092dcd963c820d26b9b08970b0a8565a739b09d31f92826a2639b0c070483829ec3ef608170ff38abc2759b36d90f984ab363d9232cd97cc82b1a459b16270af38585c139a33710ef687b4a519b157b0efd4c33616721d5917e84fd363a4e1f7b04234dd363f5a176c93a6cad2418753b4d8ae9820ec187616f304f982aec17761fb30a994e53618ca0be494a6c304c3b79314d840082cf43aea17750f164d936139208350ae982c542e2a08b49126c20043c5a08c10e964d136102e16b29226c20d414260b9505124c136100209c90548826443a59378d8f1c828e43da93b8d854982b4a571b083505ca82092471b16551ec6c2f143e492d8d8fc4830726b1b16ed04e98abe42b4d298d8ee9831ec12f60a7b0abd8579c142e16b319b88b9d2651b0c5310da48a36118a200c9e46c30043c2217e10b20492363bce1e7b05634a236180e0907053d87dec102e1fe71386ccdc415a53b0d84e482d443b522d709186c20042cf2087906908943619c209809c86caf642cf23cb9062c831527c1b2bd90b3c4b836180215c90538859c415920b369906c5cf4180e1e07053d82dec12ce1f870bbe8c0363e7217789006c2ce42ef13ff58b9e8761c436a0a7b0fc989be257eb0c430bbe4cfd63aa21ff891fac5cf41a0e17070f83829ec2af61f7b0af38759c2c2e2634977ac2cf43b7a16c30aad85bcc19b532f584c687e4c159a081d0fb68234a49eb1e151a424e3d6139a083d04498274c2da60cf30af68277466e93b758fb985aca56eb1f110ae74cdd611260cec91bac30045862297518408a8d24aeb17130af38274a52eb1f791ecc8581242eb21b5150a8bad25ceb171304e94d9d63d4e157b0bc34e9d6172616b2953ac24c42c81327584b38d95414f60cf30af387b4a48eb15c90ee988ed413522e3504fd877ec14f6157b040b82f9c636933b58b898234a476b1dd3068387c1c14f61f7b0af38585c636b2a950469486d63b0e35150fc34bad6180215c905c8828dc2a6e08570f0a8c2d4520234b58efd8dc542af61f391f4c4c2d62e7a1e750f5a87b4c2bce0a7b0ea38259c75220a44919ac26242d913d358b9e8774c2dc637f90f0f85b4c2e7217e7144085de25c6b31690f6887ac24c6b177d1d1accdc451292a35856885902646b0c5b11ea874f2786b2139161acaf644b313435860085cf463021dcd0ae685df43c1a1d8d0b204df5614f617a693eac5a8c2eb21f791ecc8781247ab0b3d0ae985b6c10761d63047e8c55253ab1f930bbe4c756131a177c90eacc0142a4d3ed58b9e8774c2c4e1527053d82dec12ce08170bf385df469ab16b319b88764c3da528d58b9e85df4778a2c9504b34bd5614f608169baac57243ba60a950f4a87abc6e4a17390bbc8e1e4148925558ba18550c3b7929558f3d8229a62ab))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1c9d4dc200413920b3d06248dc6c3b7a1d3905fe877f41a020b0105508fa043ca63e6a9b8dc2cf43e7a1583049c8575c6a35231b8b648d424131216409a8dc33e452360af7120d4a46e100209c90b0e834742c9a16130b6082604181a1fb10638828b45fe20a250aac4906e100209c904c0854a410b20b5d06898f3ca6fd7080104e4820d4167a15d3135585c54186a3fab1135820ec1476163b1ec585bcc3be60bf3065e82bcc12961e6b059d830ac17d60a9b065d8796c2cf20a791f70857f414b20bfd0efe826041872163905508fa046cd6097305b985b543ca6093d0a9e8f9ae2a520b5d0f8e4d9ae78a63b4d0f6a875747ea62b629135c27242ba6176305b1875cc668620c31f718fb8463553fab840082724167a15d30eba82dd4117e28b30bb182d8c3ae6334310618fb8c635709f30b5d854cc3b6636ab9454824f24d570801041a82cf42ba621330519858cc17a6250b17158e6043e46083b061d828ec2c7616f304f9877cc17e61e1b061585dac2cf208b50f8c827e463d21d750bba854b25c570801059e8d72c2aea1d7505ba8235c11be0cbf0bb78a2cc2ba60b630ab98a4cc139208350ea582dac2cb608b5049e8265412ba1f5d11a54d72e13920835059e8574c6d163d8b05b1855cc6a9616790fe5830ac2de61df304a58556c16d6165b0ede822d4127a1e97046785b3c185e0a4f04ca831a412ba234b8a94855a41a323b829aa5c200413920835059e87c644b321dbd049e8556c3ab60b5b0fad87d742de609f30ef987fcc3f960c6b0ab582b2c3a9617f3053c822d42a5229ed04c087c8411420ae89ec5c2004167a083b051d85bcc3be6155b0615876f43e3216789b45c2724106a0b3d049185d8c10760c3b051d858ec2de609f30ef982fcc10360a6b0f0d830ac2ed60bcd0b3c822d417fa0c590a9687ea418a9250b840082724106a0b3d0ae988acc42e60cbd12cc8b3cc10760c3b051d858ec2de609f30ef982fcc15e60d1b18f4829ac3e360c2b05f582a6c1976176b0b3c829e4116a0a5905fe831643bfa0981062a82a8418d20ba91f40874f4127a374d0f398f3ce3ca61f1c9679c2724106a0b3d0ae985d8c16c615fd0ab9859e4127a082b0615827cc3be6099b05b5822d418d2086d066e4e5ce2d0e16470bec85c1242e7080104e4820d4167a15d313c98a58c3e320899054c85c042de616790b8585e2c12960ccb05d5820ac185609f30ef987b6c2d160b6b051d822d42ec60b630451859cc2ae61fa30efc85e54174a08b10a94828c465670889057448ace10020b3d0eba82dd4117a30b31459ca4cc147530b38bb18eccc2cf2162b0ff987fac49253b33841a8e4cc116a15f9045187b6c13e61deb12494e4ce16d629338ef982fac49252133840082cf42ba6299311a987f4c10662f530ef9857cc17160c2b05f582c6c11360a9b05ad87cec19761679053c85c647ba61d7505ba8924a7ba70801041a82cf42ba61dbd0f118296417fa0c590efe85d8c1302163b0b1c82a8417e63e810bb5822d42f660855193285bc46e9a3f53900a87c725ea708350ae982dac147608b505d985d8a46a70b3d0ae98ae4c62a61f4f0417832f46b253153859e896647dc227931e2985bcc3f96083b0b3c857f42ec53c53859e8574c2ab60abb0a998d934757a0b6b0afe8be4e3be637938615859e24f270b3d14a88a58a57270b3d0ae985d7c117e08bd1ac9c54cc52c639938b7982aea53270801059e8574c5e2631130eba82dd42ebe08bf1449854cc157616f30af58924e7d021711049f4a24e1646175d0bb189d3462992f13840082cf42ba61f190fa7820bc2cf21fcb061585bcc3be60abb051d8878a62270b3d0ae9896647dc233e30ede8248c2ec63abd041d830ec147616f304f9877cc10360abb0f0d830ac179a15330b3c85d7417fa1e2c99f1c574c2ab60b5b0b79877cc2ad6083b0f5d8d93443c73c790bb14fb8e17b6082b061d8850a4dc708010ec5856ac6c8532e3841a82e6479c7159506124b38e3cea1eb51d4e8341c160e1707053d879ec2af615e70ae387d1c46c52b6384e48cd0c72c5236386298259415a60a930ee24958e3f06177c9cb1c33a42a792963841a87f2c2ad616db041d859e4116a17630afc8228a64c70c010ae487b242d921ff105f887a242b122d009831c30042b9209670eb385d9c14f6157b0fbd8301c2e0e177b0f6485b243d12158914d1cb48c135131a38600857242e7a249d136187b242d921ff105f88590415122bc29651c5cf4180e0907053d87dec12ce08170ff38cdc43da63e89042985df256471ec90b648562442462d238af8859026a47094b16788552a72470c930bbe4a48e12ea15550b594848e180215c90f4485624135230230b204a88e3b120c53180185b24180e0a7b0ba38271c3b8a09649811c341c3e0e23f5053d87dec161a22cc9de1c555440d92bc384d48341c2e0e1f07053d855ec3ef615e70eb38585c4387337104e98224c2e2638c29361c5cf4180e090718e6829ec3ef608930b898259c71873c9d0bbe4a30e187209809861c7c84130120c385cd8216c2de60bf30fe5820ec3fb6214299a1c316c2cb61e5b0b79877cc17e61ddb0615858ec42870a7905b185a1410c5364386128289419821ef09521c5bcc15e532438b9e82fc43d920c07048388cb414f61f7b044985c4c12ce177d14568f2724f0708e9049e4ee0e2bc20c010ae4830442c820c7b04bd829ec2af608870b83826a417e22b029741c7a342c99368384bd859024d071795045a4ea0e2ac2250c9541c9bf412993283840085b042ab13c8384f987bca590716f31a41c2e6c17b9248384f985e6c17b928838b83855ec12f61d671e468dc0e515a35949381c20043a821e589581c7b4412d1330398c88910246071d991e81c202415260ca5066382b1c14f61e7b063d8281c6e321ec89b01c20d410560c2b04f9877cc14d60b6b1c364b00e3aca2fe518ce4900e10020a790ea0821e260070809054989ff27ffb0ba50bd2858e43e1127fd8ec48314c68d92bfd999e826a267fb) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21cf852d8f7f43cb52ecf84f987b6c114526cf848a8eb3e553a391d1967c91043ace30630abd85c1c753924cf8ae98c43c17a608331f878dd3c629e1fbe9ba7c2724106a15d30ed985ecc2ec6163b11f282fcc2ed61e5b1cb1822d2629f0801041a82cf42ba61d3d19328316c2cb6095b12cc85d8c16c616f30ef987fcc10c20bb30f118768c15e6155b061587dac116a1dbd05aa85a0c2f46240304c085884122a0c010ae485cf42d8a0d190ae882eb46c1238db04fd829c414f624e70ea387a641332164504a74823e515209c89f87c20d42ba61fe91387cf6a447ca094b0aa585d8c2de609f30ed98316c2f360bdd0b1e4c43e106a15d3189b8803c10323b251ed48252c169616f30ff987a6c18b615bb066e854cc601f15730b1e4803e13920835059e8574c76ee16f30fe5855ac3d360c5b0b6d820ec3a7a153d0bb182d8c19ba08a30ab9831a43e7a15fd0a99822d410f216bb0b42827cc17b608629c7bc5b141a3215d105d68d8242d5a29550afd49dde14f609a69dbbc2724106a15d30b8585e2c12960ccb0ee582aac1756155b055d854cc7f6e34570a9e8296c3cb6095b04f982fcc3fe6099b0b1d87dac19ba0b6306348a9627f6f080104e4820d4167a15d30e9e8c99414b6165b04ad896645ece176305b1827cc3be61ff30ab9859cc3ae61fa305d1856ac14d61e0b061587dac3b7a08b50afe87bf479fa08790f70828c43a721541169b877243b2a09c51ffe4b4de13921529062a82ba4134a1624989bc2724106a15d3058a85c542cee0ccf0fe482b7c141a2fd7045a875ac3ed609f30ff98266c12b60cdd0e9e4bf5e2fd216c50b888ef5e175a24bb1b044cf5e532e37171bab8577c5a2d35d784a687934154229d78b608260263af3a8304004875e167a0c2b057582fac782e230c9d6bc2cf43d36099b0ecd85bcc13e60bf30579820ac187615db118685d8c2bfa08a29babc27242ba61d3d0a9e8a55c3f9208331b26833743ad6395784f98266a52af09c9041a8574c4f2e16f3055d8d15c17a61db30bd98fee42ec60ce917b84d15e139208350ae9854cc53b2157305b9831a45ee20b6293cbc2cf4402e15d295cbc2aec139215d30e9e854f463ce15331af38fee2532f0801059e8574c3aea0b750baf822f4189a15eb0ef582fac2de609f30ef98252c3db6165b051d8f6a42ec631550e9e4dc5e4b320ce113734ec5e167a16db041d822ec67ca1762968bc2cf47b523b2504a58752c2de61df30fe5823ac2bd6083b0af982d6c461a17631e0bc57f43b7a168305418900c181a0c4c980bc5b04129920178fe585b6c1076176305b1876cc114615730afe854cc6d72230c9af3c33a42b662f5317248754a63cf15d30ab9879cc16c63cc90aa949b9e10020c5b12cc85bcc7ecd22e78b9e8774c2dc609e30f764939e180215d10b888e36c60822d089fb3c558443112f67862d8ee9c4b31276792208573276cf17ef0fa2823ba66cf09c9041a8574c47aa086305e9875cc53fa0cdc98b3c55cc10c52167866e85bcc3d352e6786458c544523126678b6d8228a74cf213112204a99e2ece2bf10b204899e18222cd09e33c20d415ca1f65048f4919e2de61fcb053c4a19e2e7a1dd3053185b8c3dc61fbd13d3c208c2da53ba78b7982bcc6db133a7860085b2413820cc896d3c7a24199135a786008aa746346244104b385d9c14f61f7b060385dec7a113aa7859e857f43c4616791e298b29e2de61fca9a53c200413920b3d0f8c859e43f960c2b0b79877cc1736165b1b554ac9e10020b3d0ae9876cc424e1f190a97859e42a6639930fe54849e2ba63227053c87f2c2de60abb057f854ca644f0b3d0b4185a14704e16791b6387f2a704f0b3d0afe82bfc538d202784008252c2a961d4b0b79827cc3be60c4b0fc5825ac2be6312d04c0833045eb529c7859e89ea42ba521c78ef982d6a7d8f174915be854f26d8f16f30eed8218a758f080104e4820d4167a15d3041d830ec1476163b0b79827cc3be60bf3057985e2c12961dcb0f1582aac3cd6155b059d82aec3b161f4b04e5856ac19d6099b0a9d8592c18560beb054d832ec3cb61679053c8fb843e321d990fec89d6c76762807122d8c9ec720e1f63049b8203c165e163f0edf82ffc3ffe0abd0be985e3c7a0e1dc9066a87d5419d20b691bcc833742c3e1d390eaf854f42a921fcd06628588414021fe5050e82c7413e2167f0be282e6418a62a5c9e83c27242a52312d0bd48bd6a720f080104e482cf42ba615331fdc823743aba0ce905b4854f449f6154906608d01e13e20981062c8e3a2500f09c9062489eec15fe34fb053b827dc17ee1ff706148de347b161f99062c87adc176e0c15052a820241a3216c5054983294198e0ac7053d879ec102e1fc71fb84d3ee64f624fb8400820d4167a15d30a998c7a47f7208dd0ad9875743b660cd50faa857144dc63e7b0f9e82ff43a720aa10b268d9aa7cf70b3d0ede8ca0c2b0609830b268f3ca64f7080104e4824f419d2152918968260419821f410534481ee100208b10f9887d04618527bb84e4854f43a7a0ce91bc682bfc167a3fb90bd887c5c3e6e15771ec587e6417fa0c590f5b82534176e1777052a830542b3a0d191e81492ee13f61dfb053d855ec18f60d070b038249c122a25589d9dc200413920b3d0ae982204192217170b4b8555c3eae17d7061b858dc3c6e1601068085f24145215331bc687acc3b7a1f7d0fcc857f417fa0c590efe82e5c769a0c570eae8295413e22f5b044b8346410120c1510ed8253415ae0b9d1e814876e2e7a0a1d054983294615a0cc7056385df414f61e7b0fc98205c3bce270c9c6dc2eb42e221ec905d88a3342c0d2f5b8aa4856941911275b841a8574c18660bd304b982dcc2daa0ad5046a824f42a7a3a9b122d8575c74b52e5b8ed885734731231689d2dc2cf419f23b9b0ede8560c1272291b1fcd4916e100209c90fd8821c42a921d369fcdc27242a52241b0bd48abf27737080104e482cf43e7a0bfd0efe874e43ca60b010550822842a523e8105ae85ea42a92) (ReplayFast.packedGroup 6 0x2a9ca170c760c3f061e44ae70c210c2ef96ce184aa82fc4b1c174e18ae9854cc11460abb0b7985b6ab1c316dd04b45a3861802173d26b085fa47b52094b0b7987f2c18b6083b0bb18588ca0c2086129b09d2842d3209990b6296182a6c30c010ae4829c4122a16c50ae88e36a9ac30c010ae49998410820a710b3885fdc2e227160a4b0c91044d857161848a82b24180e1e07053d82dec12ce152705d6891043b996661b7d085bcc3f960c5b041d85d8c2c465061043093184e9417c618ee98205c1a2e3b74a630c30042e7a169904cc85b141a3258618ae89a1866c120905187c857eaa0c30b3d125f859e4567e15fd1d575be861802173d04a582aece94216990f4c82664125e09c90ae4820d42ba616c5068c857442e2236093c50827ec2bf61dfb1f18829cc14f61e7b0abd855a43faa15330ea38791c2c0e1529042a824142c0a16230ada85d8c2d92163b0b4487ba417e6174f052285dac129e1755045a5d2862e2264a0aa50cbd4cce4164a18b628346477ad78a18ee985b146c12632104fd87a8cea4160a184e4820d42c763c1505f985dac3cb652c1045a59c861392083505b58566c2cb608b5049e831a419b963218ee985b146c1238f704fd82b74ea430a7b1a265548613920b3d0ae982c543e2a1677066785d7c3f92083317eb8d9342ad61d6b19fe85bcc13e6155b1d5e87bf42d8a0d190ae889b8c1a3e0809060a8e36af84309c9059e85cf42ba63bff202085cfcc582176305b187efc19c226e718eb82bcc3de615f30b79827cc3be6158b04d5855ac2db6179b0ea587aecbd820b150f8a859dc199e1fdf0fe4820cc6c9a1ef1045185fa4122a30630fbe87bf464c6177d051287e4c1a3e0a93144657b062ba63da922c09db062ba615333360c2724106a15d30eb9855cc116a32152960c31a4127962c184008300410760c3b051d85bcc13e61df3057982aac2ab60abb0ad58236c18560a9b065d8c75c15be15cf0fbb85b141a3215d12420965043b321d4104c0858848a8216410ff885c34144208fb067d829ec3cf60d070afd89b928a830c7b184a825eab2830801059e821e479fa09810aa082d04d48250410ede878e42b8a0c5f15c685f94f483089f040487b22d4830b3d0ae9854ccd88244410ede8c98c3c726440b620c7c743ca632630b49991062fca0c5ea220c7c7410263263060a8227a90830c07188a8581aa0831e231a3c85ff280830801059e8574cd3021d7505ba85d7c117a093f1f40857ac3bd60beb0b79827cc3be6094b05cd87b6c2cb60a3b1ed485d8c1146458185e9876cc4b3e2f52b4c0c2cf42ba62599268085d8c16c662810f9e892fc2d0616f3053c8252c1736082b04f987b6c114608331ed48c3fac50309c9041a82cf42ba62b3f1d57857f43dfa16790fe5820ac2de609f30bc58252c17560b3b0ad58266c54fe17e90ff4820643c6a1d351ed48ac843e2a1fdf0b1983474184a1e93068f8fff4122a300305cf53406106a083b051d858ec2de61df305f982bcc12960c2b05f585dac2cf20a79230087fa410322b211fb78c5fc7b1546019b269a8044efe1fbeb500c2004167a0b030ac1824e43c720a3904c0821642d823e811db38573c18be089f068c857442fca08090f648301c140e0a7b0f3d8259c3c8e399e9dffc2004167a08611cff8aefc199e1ecf177f8573a73ff0801059e859dc3aee1f77177fc96644efe1f3d1f9f892fc2de60af305cd8c3fc14761df3061582fac4add30ff859e8574c2ec60b63135f8d7ba4eff0b3d159f8eabc75ae317f0bb18a9fc2bfa3da90b3c8a5fe594e094a98bfc20ec147616f30ef982bcc18560beb14374a9fe13920835059e8574c2ec60b630afe8ea9c2cf215730eb9830ac127a1df3066e82dac53f92bbf840082cf46d7e1d7505ba85d7c2d7a093f1f40857ac2de6094b1ed48dfaa6d7f2599169f49afe3b660ba30b41824f414f20c2b0ef98823c5ea524bf859e87f2c107630bf853c85a0c16c53f3f859e8f6a4764a094b0b418919a567f08350ae982f4c10663fde969fc3004106a15d30b62857442bc20c110b20831ec12f6177b053d855ec3ef616870b238331c148e17671d8f82f4c1066225f1fefcc37c2ec6083b061d828ec2de609f30ef982bcc12961dcb0555879ac1a36155b059d82aec3b161f4b04e587c6c18560beb054d832ec7b521679053c8f74c186a34fa986fc20d4167a15d30f1182ecc3b661dbd0aad8756c16b61f5b0b79827cc3be61ff30ba587f2c2ad6096b0ea585fcc2cf20a791ed48c97e64f608b4912fc20d4167a15d305818e67c2ec60b6305d9876cc2d060a790fe5830ac2de61df304a582e6c16d63da9045a8967e411e093c9ccfc2004167a173d041d828ec2de61df30579830ac17d61679053c876642b06093904c0821642d823e81044f829fc14aa177d0b5185c12763f0801059e8dbbc5fde083b051d85bcc3be60af3061582fac2cf20a790ecc8807c755e1583049c8260410b216c11f408227c10120a55060a82a4c1949201f859e87cf46fd52fef859e8574c2ec60b631af787cf4754e16330eb98942a6bdf15d319fe8eabc1146364d05d185b6c5ddf39930a994dbbe106a0b3d0ff4820647cde3aaf1fb785d8c16c608a30b4187b6c14f220ef84f9820aa7edf0801059e820ec147616f30ef982bcc12960c2b05f58ac844adf230d053c8560c127229d71f404f9be167a1f3d0fbe881bc10760a3b0b79877cc15e6094b061582fac5642286f91868fcbc14f1206f84e482cf42e7a15d30ee985d8c16c616230afe8cda42cf20a230b7c87f2c3e0a16f304a58776c2a521633043149abe12aa09a89d57c2cf43b7a3d8b0aad85d8c2de626669a57c5cf42efa3e2d0b518200c2aaa36149f97c2004167a0a5905fe8972413012b2f8ae4854c42faa09a904aa825d26a5f09c90b9e8574c5b9e1f9d042e828bc117e1eff0fe9858f44b32371710e78218410fe1f7d0b6283464175a36090506827ec3bf60a7b0abd8259c124e177d0ee685e0c2d992dcf99eb8933c3aee1ecf0f5f89b3c127d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61c98ae9859cc14620ba519595bb26180215c90b9e87dd411ea0cd705bb854fc167e15af04e687b14175a2fc10b138274466116cc98aad82d6c2de61df3062d8752c5ac978c98bfb85edc5c1a0c070483829ec3ef6096727d85fd26167a17031dbc5bd2617ca08b4a7a4c2cf411fa16fd0bfc59d2610020b3d0f8c832643c023e50a5a4c5c8c3f657349840082724167a16810f4087ec410e21dbd05a4894942ab56549853d82dec18f61f87144c5a5262e462dcca4a4c2e743c1d714985ce874daa29309fb0efd829ec2af60c7b04b385e1c5a7976498f5d93d42ac931e23060987eca8c93300d146a5e9263ba61d870bc3829ec2af6081704138cdc452457c49859e8574c2ec60b630ed98788c13661d3d0ede8596c19061df33b845c126db127789041d858ec64ca16f305f987d74a6a177898ae985d8c16c609232fc882e8c2a660abb0f5d85bcc3be6093b045d82d6c4e216d898ae982f4c164627650bb15962613920b3d0ae9828ec2c76326511f2877cc17e615b3065d8796c2ca6153d0ac9823a42f46098305c25ea26139215d30f4d8316c10761d3d0a9e85d8c16c61db30ab9833742a661dc9124185aea89130a9d064b5e226167a15d30aad82aec9ea22aa90a998596c439e16730ef987bf4ee130cbb0b2955c261076163b0b7982fcc3cb626b8b584c2cf42ba658d10a9e974244d7143098ece826742d1d5d098b79857ac1076094d0f2682d8c3bea0a830ab98a71ad2131e9d0b4e85a3ae2131d3d19328316c14b6165b0bb182d8c2de609f30ef98346c2ab60abb067587c6c17d61fad040082cf42ba62c1139f8876f4174615330591826cc12da1d6d056087fd2d013080104e4821443b5209810b9087522ffe309c90ae9855cc11d20bdcbbf8c5bcc2bd6083b0f268253416c60a830efa97e42e7e30b3d04fe87bf412d943f184008752415d209f10500828c2ebe3080104e48574cf5e20bd30ed9823742ec60c3b051d88f9413e61df30bb48762c2c960beb0ea482534158209f0bd78c2004139278f1041d828ec2de61df30bc58a7642c960beb0ee485ea43c9a1d49065083222f1e309c90ae982d8cc8a215730a9982aec2d7616f304f987a6c2f360cdd0ee482f72cee31dd304e38205c55120964b5b8c30042b9208410620829c42ce21e7104b887ca411520ca90bfb8303c3b026ab10e9e82574193a6170b8b8c253413fa1762b0b8c20d4d8e216e504f285edc2d6e6a7114568259c14f609a7054985bb2d4e37c710549971c43e4a337117aa8331af8e317b52e38c2a4c6b196c71859b98ec41a320cc906038281c120e0a7b0f3d87dec12ce1e87056391ec4f5624fb10bdb5bec6c6a21f78a7d8c5cf4639a57b18f898324c718547b1841a8a2b42d6e3d21057285edc152608a4b1d8c346419920c0705038241c14f61e7b0fbd8259c158e41b1041a8a2b42d6e0ae50bdb82954bb2141b18b9e9eac42f6e0a550f9282c942db2177d0f898f272f56308350bb297742d5630b3d062d8596c3cb62e990b79877cc17e609b70aad82aec17d6163b0bb182d8c9e620b230f11833dc3b7a17a32328876dc3eee1f453e9853cc6167a15d30a9987e8c17461db72fc887d14124609fd067b825343eee7d31864e954c4166e4d318ae88346471b55531841a85b9413ca17b70b5b829543f864230b898c2aec68ad5131859e8ae5c2de6083b045d85d8c16c61d530aa987bf419065f90bd18c2a0c3c995a31841a8574c15763545056a854cac4631d590592508c6106a173d047285b9413ca08770bdb85adc3ab20b25066382b1c2d8e0a7b0f3d855ec188e0967040b82e1c3f8e1de704a38cdc448921579065c82ce42efa16f906498581419a60cb136e85774659460876b6e8c299412e94dd185768283419ed55d184d38569c14f61e7b040b8779c93a333710f698274c11266c50a0e8c780cd8a17ed184e48574c10d2162d3a285db462ba60bd31ba759b462e820980a368c27246f322058ad68c27242ba61d3d0a9e8757416ba29d90b798322c10761f31326882d8aa9a31f131b2a5934611d215731a91854a2b1a30c5b0b2d8796c2de61df305f98556c17d6163b11085bd463c062bf4a7a8c574c3a7a2c590a9e59d461076163b193285bcc17e61d5d05ae94d463cb622b8b1a8c23641972177cbea8c20041392201930a88aaa415761ebb0add85bcc3be61ff30645857cc169635e8b0a8c20041392083b0f1d85bcc3fe60af304a58c062cca336210f2651946167a15d30bb182d8c17460a830a99879343b660beb1124874f2d8a3173d1f1e8a752e8a31db3066e551462ec22278b228c2cf42ba6176305b18d59416465f9105d182a0c2a6639931f7e57e46167a15d30ede8a71c2ab61573149251e462e7a0b870ef3855e413a61ed306218e252c7230bb92a4850e462f6e0a930f765764615261f24b6c8c3004122a249d17be9db82cb2309230591892a2f3230801059e820ec147616f30ef982bcc2ab60c2b05f58c75c14f2317f0ede824e42b0609810afa8fa02d5233cfd04c052a46479a1762b948c5d8c4e9a152cb148c2004139221551d66822c4713a1e5114a4552463f9a0a9d2b708790c15860cc30fa18750c19fe0d19398850246b62209c8bf88c341c2e0e1f07053d855ec3ef615e70eb38585cfdc15b11847487f4466ce093cb988dd444180215c90420829c42ce20915136183322ea230835059e8574cfbc2641124f082b7c127e087f0ede82454723a155b0ead82d6c10c216f304f9877cc4b32156b064d87a6c2f361ebb0f8e874f42a7a32353770833742ae6208f0bd9822d2c82309c9041a82cf42ba60ccf0f67828bc3b7a155b05ad85bcc3be6156b064d87a6c18b61d4b0f5d87c743a7a153d377083374a7c315290bd9833a411697de1841a82cf43fd2081938f092784199e1ecf0517876f447b23da8a4f0d8b84edc171e1859e824fc564223d90ede5fb862e7a091510e15bb8647aa08dd3b605db86122a31a2ab70cd4bc3efe7c21050695484d1c21d770f679d282a5c308611bf558b86122a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93b0af985aac116a2bd90ae29dae4144a0c590b0959be62a921ea5045a5ebe618fe1fc304375abe6eef20ca4a57cc5b4c2bce0a7b06838271c135215d51e925b3e6180215c90b9e823d415ea0cd705bb87c7c10be0a93062985b4c2bce0a7b068385e9c13521789040e5dde62c121640abbcc328c6c296779860085cf42d321e990ba78ca3416f1737985f582532a6f315c9068382a1c17d209a8aebcc795418e56d798ae48341c138e09a90aea875928af31d870fc3829ec16f608170bf38cdc419a561798b92892342da57e799e6c831eabcf30b3d0eb185c0c2ec576799641820eaacf316f90f02599e6100209810aac822843f716a798400828043d820c890bdc82e9284f30bcd04965f1e6106a15d30a998584c11aa15c50512591e62ec60b632f609dee43eba093ca43cc574c3a7a153d046e8d16280f3171d1ff09f124a2616fb986348a9647f7177b98ae9855cc17b967b9addc820d28f730ab71e828ba72b77308e50b728247a977322f90f075cee62c4e1527053d82dec102e17e724e85b6e67a0a267ca6dcc2004139208350ae9830d42f661533066e87774b1721d692d5c8552283736b693d9c82b0c3f7d6eb98551831ca9d731dad0f985dae63f7239d9041259ae65eb60981042c87ee2b57352b90fe287dc461861fb8a95cc200413e20c550500833043e4633f5051882a143ac564b98b69830746faa15e6ac5cc2004106a15d3045a82ba42f660d090584854cc1302099314f685dcc3f7220690e9c5ece6b3325be8ad9cc76cc53b16b3984e487cc41162680904348edf286731d690be899b443a916d3984e38571cea730a7b0f3d8579c182e26f0bc9cd5d64b3b26039062d8296c2cb61e5b0b79827cc3be60bf3057985bac2ab61d8b0b2582fac3d161f310458960e484721f4f1fbe508e6100209c9041a854a4d0321d691f63875242dca174104f8560e6100209c90fe49eb642e026808b01cc20041392153d0e9e99f643f927ad90b809a7a2cfb309c90ae998f643e9e16290b198fdf449061d5ab1ecc27242a5208e90f988322c1516168b0b79827cc3be6178b226c567661296154b0b79827cc19161e9b062d820ec2f361f310458854f43a7a7ed13ff88758af5b309c90ee49e3642a7a1d3d0434822c419160a8b0b4585bcc13e61df30bc58252c89b316eb2acc5e36613920835062d8596c3cb616f30ef982fcc2f16164b0f45822c43b52337cabacc200413920835059e90e643e320899064c87d3c3c021701282c8316c14b6165b0f2d85bcc13e61df305f985e2c12960bab0b7582cec157617bb068582cac2c960beb0f4587cc411626a590ee485dc466f96a5984e4820d42ba6152919de823a43ed21d6904c98fb1c3d1a0935052687bd419a269490bfc854cc2cc61772a82cc27242ba6153d1a0c89ae42de60c8b0f98823a42a52154b1a91827cc2ae60b730f85822ac130a1630a1ccc27242ba669e90b14858cc45e23f7caaccc762c19d6164b05f59c862b33361990597858fc3ffe75e90537586669d3216970aab830dcebd21596a74cdea64163208cf0f179d7a4109d7a99be4c829fc2b9e16df3a8c876baa5331e3d045a85ecc19b97c99841a856b42e861543058e997a4fe321f37053b82fdc156e734905b285b9488d24f2905db5fc66106a45193e8c83454199e175f0fef8fdf488d21e150aad93ca42de60d1f0ab585b946c997d19b28c87b3c11be1ebf3a8cd11a4aa331e1515b659466d2323f7ca28cc5abc135e6269348cc556c3ab60b5b366485bcc13e61df30ac58312c11d615eb062d87e2c3dd61d4b0f5d874f4cfd27219840082724106a68190ee487d742f5228790ea48239419120a0106508303414996819840082724106a15290bb485d243a9216e504f88280415821e8d052659fa6139215d31a0c8b562b7d37de90f57831bc3c1e0c4f048a8f414f7517de985888583c171e088f3af4d11a43c2a3d04b2f4c22fc10fe3ee110a48fdf2d3d3080104e48574c5af23f7d0aad8756c16b61f5b100c85bcc13e61df30ff98322c3d360c5b0b6d820ec2f360bdb0ea585fcc11627f690ee4823a42fa21fd10a9e824f41302161d3f688e27419ba1d6305e98218afed309c90ae9854a410d21e51049e9ffc417ba1d6305e98228ad6d308350ff48206418327c692b34935a42f1e0b110537535a6139269690b5787ebc2b2e0ab719ec989a2d2d3516930b482c443a6d516985888225ac2d3466905ad877cc3a960b110f878563c7b515669842782c44141d46698400989a445f23f7d048087c0479c20c8eb134c76bc135e3f7cbe34c7d0c3a860ac30b3f82b5c139e177738f0511a672fa0c00bc34c5b4c2bce0a7b063d899f2e0d31d5d3584541a62b92083d3bd4501a614aa1d590b9257ea62e9228790bb4854a2ef53088d067687bb43cd209dcbdd4cbdf418015ba99d4e948a2d7537aa90b9e52ea61802173d2ad49eca466e20cf3040b8d95414f61d8734e4556a61802173d0af39df242fcd59a98b9e879d414ea3a9d068385c1c14f6157b0ec38579c3ace1f790bbc87b4cdea209d2bd54d32a43cea3a9d068385c1c3e0e0a7b0abd87dec2bce1d673414532a6fc5233712614968a42e7a0c070af3948a413a617070f838324c3e26157b0fbd8759c71854f2984bd8ec249851572999b89cca2ce5309d31f928ea72f65309d32a6892ca2d653177b0b2052ca69052173cb994c774c3da609d305c987c4c2d655d2998318f41482520c0704838c73414f61f7b040b87f9c66e21ed305c987e4c70094129959183002fc530817050b8585c14f6157b0fbd8301c12f61f072914568a614f60d0704b39c724a4530c010ae485b243d9217f10ef888b629853173d063d85dec14f61f7b0af385d9cd05357b104e9520a63da609d30fc98e48ac0530c010b9e96f24f7920c070f039df2614f60b7b04b387e1cd3917bc99c7e83002b793173d063d85dec14f61f7b06038761c2bce17670f6487de411b21d250bbe87e4c2da579c9917c85c443b5d69c98fbc8cfc42ef171c9848387dec9f61) (ReplayFast.packedGroup 6 0xa7f0f3f88214493a28ed1f1e95d92966b4aa5067f934d43e2243358627856bc2d6e1d9736dc534d6f26a753585d78313c2b5e73b926ca5e4d6531a3e3d204a99de451da73b92ae89a0543bae576526ca8297a9c6b09c9041a9ba1457b242d5049e825742f520c690fae997542de609ab0ab5820ec127666c1045a82d8c3ac63f490fa18588c16b6175b0ef982fcc3d761eab3e3c92a9419fe7bd4a7eac775cdb7177d586008572414e2097126e85ef563ba6165f054f8314c152616d30af38779c14f61e7b040b8245c2d6633712ebc597563b96155b1fa48f2e4a3aa49d5b05082d54eda951d58ae982d8cadaa1fa30eb982e8c3a723a08bb6aceb1cc14156d5859e8574c16c617630eb98d7bcce4215fd0ef9830ac79f942d5840082724106a15d305b9855ccb6aa16f3062587b2c3f96156b041d822d416c60ba90eca85e547e921f430aa48756cccf209f3050087e2c19115b55840082724106a178b0aad8fd2416c60a3b0b1d877cc17e6164b061585dac14f208b505d48552411420c88b8aac2004106a0b3d0b8e8779490aa0b190f8c822643d2e08b70b67878bc3a5e1e010b8082d3c139e74550661821e463ce0c2b1124854f2e8ab084f38ca87c443a7a75950fae936543b9d485584e4820d42ba667950a9e874f4a2620b7306348ff84699208b4b3cac574c18b6165b0f2d85bcc3be60bf30aad832ec2c763fe10aa9859cc16c54d9585d68cee2eb2b16270e93829ec3ef60c7b04b38211cbe29499584f08a1e2e32b0c5b0b2d85bcc3be6178b0f058592c191209e10ba455a56198608790fe5830ac2de61df30b2d8ae5ae52b7c490a9954a56173677b8b14ac2eb4141a15d10ee68bf04992b2cd90b135d256106a15d30b8e8779447ca1d3d203c8237477517095852992a9415fe7b14a04ac3004f42a173caf8ac30042e7a1ec5122495c562ef20cb9045c8fbe2f62b0cff268a56c56152616d3258ac579cca9217e6a98ac57242ef21d87053d974561a0e09c715fe53456180208350b9e8f8f4ec2a0b190f4c85664132e0cb70ba78314cb98a1d4f0b729d2949c2b2b7533bc5d8561802173d3d3297054f42b1f75047a854fc10be308504e68314c2c4e35150a93570567a0a28ed39dc957443bae681510429ef94aeca0b4eb40ac30042b92173d0538825c43eee08771b7c87b142ef20cb90bbe8224c121a1eecbdf2c3004106a15d3104295d9418be1ec5122485de497521d9933dc8247c16e21d953c72854cc3d667ee53b729b144121a0cd9329282732fdcb1de330728789442a20a5abb72c57243ba616d314528b5f42bce1de705f3829ec3cf6157b06838205c178e082704d48cdc42d661d550fea825d2f1cb0abb0f5d85bcc3be609ab0b558a992c1cb1de30b89990143c4a15dd04d58b794127957658b9e8314c7fba43650b6987b4c112616750bbe832e42ef143658600857242e7a15e70ef3829ec3cf60d070ba38271c158e09a90bc48ccf412ca08b9065c877142c82177d0549956a42c1209d90eda83292f4cb08352932971943d2e7c650ecb54996106a16cf0ad79f19613ca74a4ae32c20d47a0a73b922329d29413ca17aea232c2004139215c9041a82cf42ba61dd30f8c83264116e0b4f04e78314c4cfa53851fee8579c17ce0a7b0abd8341c2e8e09c7040b8209c1352316919b885e24667a09650ee29ea942bba17dd0b5987acc3caa153304ba82aec2d8a16f30527874ac18b6179505fc821a412797aa5bffc8a8f4188a5378a552c57242e7a1dd30b7187b8c2bc61537060792be416bd74a5860085724107a54c53362821b4d9f25d250538825c42fee16b70fbb85edc10ee55d1374282a4c18a62bd90f7685bb42da6612505068779c3d661e7b053382772ba4b17af37428af644b320cff2292594963f421640a292cf4147c7a73b92ae89f0142cbe1dd73512584962ba61533055d87aec2de61df3041d82d6c7e9224bf0bb18ea9c538d6a258ae48ff74844a089f133e95e12844b0c010ae485cf43ba60a930b698579c3bce0a7b0f3d8341c150e098704e38205c158e1f67048b826a466e21789199e99714c9721fa10521859042efa15b90f868582413b209ed06818329410e60bb52e028311417d165c58ee9857742fba093d0b598257411ba3fb90f2a831cc2de61623041d979e42ec61f4314e359b161802173d0f4c85664132e0cb704978753c2e9e0c532e625f316786a3418ae62cff7415261e65123685b4aa98b0c01041a85cf42f8a0b710eca9c914ce8a1e990acc8265c196e092f0ba78314c7fba6d390f3259d162b924445062f876bc2a7e16d70fbb829fc18a64df937428f8f47fba08dd15ec89664127a15dd33c2857242e7a16d30f698224c2f6a16750f3a8cdc42efa23f51ff28305c13521e7b0bc48ccf43f4e0a43060e5c9162ba63419062d8296c2de609f3055582aec2b5615c51226854ca888b15c9043694614155e0c6f0b5b8765c2b5e0c5325828f8f4e772267d1fee95e16a70a67858af3829ec1a0e174704e3826a43b8a3d24a9c2c57242e7a16d30f698224c66e2177d11fa8305c131a09a90f3d827342f121fa70fb682072a30b4df90f5982374d90a2bd93742c2bcc3de615f30bf985bcc13e61df30ff9855ac18b6083b0bcd8752c3d761f5b1fa4991e2d90b0c010ae489664127a15dd204296c142ce209710bfb821dc18a647050ff6502161802173d047a82bd4137e085f062982fb48e0b17a73a9c87e9ab60b1dd7067f9c412960b15c9063d859ec12f61d7b053d879ec2af60b7b0af38571c2e0e08c70f69826a43b8a09b51e925c4167c7a73b91e829f014ac0a0a7b0af385b4c4cfa6404ab02c57243ba60d070ba38271c102e09a90ee285acc3faa3d250b2f5f01618a6165eae02c5b4c2bce0a7b040b8cdc4f8c164058b9e8224cd8a2177d04c68f274139a1f7b0fb68219c17d97ff98ae485cf418a62bdd151e829ec2bce16d30f698224c66e223f50bbe8305c1352098d0f3d85e243f4e0c1ca6fcc20d42ba61533055d87aec2de61df30fe5826ac2ad6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177d0b628574412ce0a7b0b23858141a0a1d990b118cca2c73b7d9d0f9f9bc72fb3b0be10b0887d343e7e1fcf38ce55676106a16051d3482654196a1623287a85d8ae33b0c010ae485cf43ba616410b3d825ec2ef61e7b0abd87dec3f4e17070bb3826a4f93a1ee304f182fb413d2081cbe4ec5cf419fe177cb64ec5cf4167e177f0ebf82f3cde3a177d1018899f2d13b0bad0b668589c124e0a7b0abd8341c3bf622e4b78ec7f3ce43a0bad238e85b1415dd471d8b7f830042b92173d067f85df412ce1d670bb39c47414f6157b0fbd875343c1a09fb0b1385c1c2ef62e5b1ea085902e23b0c0104b38759c2ece0a7b0abd87dec13f616270b8385dec2d9a31690ac682ec4943b16d10b205c876b83a097ea90ec57542f122362a10ed74542b917c1d850685dfab83b1f5d32a6824f485aa0bdd18899d5341735781db29682d943f6a0875063a856d4fcda0861052987854142a1fe5064e9cfb42f5d67ed8b9e82634169a177d044992fb64c9208d2b9f6c2004106a0b3d0ae999bb4137a08e3067182b8c2b3e1d5f05b887654144a09ab0ad585bcc13e60af30bc582eac1496082b0eb58ad74cd7208b4b376c20d4167a5bad12cc9f314dd0a5f6d0a9f831fc2dae1f770f3f906e418be3cb932a6927d416c6176331a6824f411ba61251af7823542bfa2f93339057db617c21611047f8777c1802173d0f9f85bdc3bae16ff0fe7833fc2cbe16412c56831ec2ef60bad0506829ec3ef616270f0b85d9c159a098d0bbe8224caef23a7cb0b6c57442d460cacbf36c7efc113a0801059e93eb42e3a4a6d0f8c822642a5e56952e36529b6167a15d321668238c19c60c333316571b610020835059e87c6415321e010b808213c102a154f05b887654104a15ab04f98582c14960a5b24ca53eb6a15a7bad23d655eb63c2a084eb3d6c785410dd47ad8f0a85ebaf75b66ad2dd6c2004106a0b3d0f8c8226415321ebd050a87f942a9e0b4f0eca8c5f4135615ab0b79827cc17560b3b0415875ac14b61fb9045a823547f721e930e9e879243f4966adbe629ba1457b225990f9f94ab4e55b1fe50b2f54ab62dee1ddf0fe7823fc142a74ad26ca962b2e95b09270abd877ec52026d2d2c56c20d4153e097f0eca95bd2a15b0b3d0ae9826f411c60ce30571824dc101e0b2f0b1f876fc17fe1e15050a87f9414de159f0eaf8caf416fe4d953696c2834175a3c390b688bf02ca5b0835387a82a9411ca0aff3516524b61712158d325c82734121a6c50bf16c30042e7a24490bbc9d8b62eb20b591ef8598b62e3a095318fe8b20c11756a2d864e9ed342f9e0cff060085cf4d05a1f75047a8337c2a7e16bf05df856bce29a308504e65a0b6df9a402d3816c573c18fe16df3566500b63e22086f0f579e9d2df9b1ddf047f87f3c2dfe16f7041a87efc3bae17af1e829cee47c7a28ed0f629e9345a7a177925d487d743fde1fd9054f85d5416e21d95045a855ac3ad61f6b0b79827cc3fe61e2b0f9582e6c3e96095b05349cb3416a22d44b566db2d4f4ea1daeb966c7e8cef723fb9049e50b362ba6171d34668316ccf2a16f31fdc88f942ab60abb17029ca52d19b15d30b8e965d4e92950cda6ca82eb42c4e0927053d855ec1a0e1dfb18b482ec42da23c38bda6c5f3cf98a6e8515ec89664aa9a1fbeb1a6c574cef72157305cd9849461be754d8b79892faaa9b1ddf3ca6595363eba520d049e5e536d31a08ff067f87f3ca299714db0068774aa29b5a4d3d268549c16f617e73b2687cfce771764d8b9e8774c2dc61ee30b695e9369b2a097ead26c3004139208350b9e87d74127a15dd29068fd243e86155b0ead82d6c2de609f30ef98312c3d961fcb0b0d953d42f360c1b0fd482ea43b2a179505ee82f342a920a73049682424ccf216f50f2085bfc9b1a08f5057a85fb4747a09cca6c6c3004531a55d139dc96834139a1dd71f1c5a6362b92173d0ee982f84b11a0c5d052e85974106e1df70b1785afc13fe17ff0b94899f418f6167b0bbd829ec3cf61f7b04d38201c3f4e1767042485fb4131a0b4d19ba85df2b11b09c9041a8574c981a1f5d049e948347e921f430aad8756c2eb616f304f982fcc10160c4b0f6587f2ca9ea1f8b0bd587aac186a1fa905d4876542f2a08550aa482714c24a66790f399a9e42dea0cff0fe787cfc2e7a1dd3230685b8c3dc6153706079e1a28c1b55d127ea96836180215c90538825c48721520d8ae9927d42ec60b630591855ccc2494c0d867f830042e7a1dd33dfa87dd411ea0bbf059f82eb4159a600d8b138549c14f60b7b040b85f9c66e21ed304e982e4c55297bf58600857242e7a1dd70b7f967d47c7a08410538825c419ee55d139dc82eb4141a45f58566903d43dd959f58b7f87f3cdb7149f58400828ec3be60c2b053c8f8343c7216391ec582964130156f5841a82cf42ba61f5d049e953d42de6155b1a418fd2417a608d51e5c8e8246d161e390ede553d6106a15d30ab5822d416e6612505919fdd2e1eb0c9d22ba543d62c763ac71bb8503d6112631d4bfbac20ec2ec61d631fa49ddd6796277b8abbac298c2afe0bad26ca828342c4e1e27053d879ec1a0e08a70ad387b9c115a1f2d19ba8c7942b4565758b6f9a6d28aeb1ddf047f9a5d2b2eb0bd3242a5a5d6106a15d3384a830cc14e60bd338aa85f3cc8ea09e50b729a6d4d4ea1f113d3ac59bc18de4334b53adc9d4cb694a758bdd9fd22e4eb173d04be855f4146e17f70aaf831bc133e0c530f6296c52c8eb4eb5062d8796c12b616f305f987fcc15e6155b055d858ec3ed62c35041a85cf43ba669b532da8308c14460a370bfb8557c18de24590f888ade4a62a0a1f0fec82b544d065a30b2dad2a94b36a15af295a566d6812a52b4b4dac317c3b5e15cf0a9f85b5c3eee0a7f0f3f88214d1694eb59a0c938d4c16a1f5d049e85774816a0cff255290214a56b298d1f1e932d4866a2b75365acdbe441094cb58bd799de451da55d10eeb9a054aeca165eb45ac314c7a0a327510da97c52c16b4b35205ac317c3b5e15cf0a9f85b5c3eee) (ReplayFast.packedGroup 6 0xa3b0b1d8c9943be60bf304ae82fac3cb6153d0aee95a8c129a1e4d0b7a83234ef460a3736d18267aef474dfd36d18f19c18a61d89068c830742f4e1fa7053d879ec180e167b3dd485b22db470a930404827b4134e15a7053d879ec18f60d0705038ea74a3477ba90f645868e10020b3d124882a0c15421dbd05fe831e2ad470a7f3efe59a8e2ba60b630bb19b28c2ab60b5b366485bcc3be61573062d87aec6ef16ca384369528c14fe68a2aa51de28cc9471d3d2c11854f2f1470c5b1cc99108ad14716d73c815228e3aae1fdf22915428ef646371935d48910412ce1d67053d855ec180e17071d4e98ef2f647177b1a8e93ca2d6470b3d1b26855ac16d6176b0b79877cc17e6155b1e29830ac2c7630bf0ede5148e759e0adf3f118d9342ad60b6b0b79877cc15e6797cbf11c20d415ca1f65068f9840c173d5623bbba8b042cc47083521e19708c3e1e09e51b26855ac16d616f30ef982bcca2f95c23841a9d08c13ca098eba11c96643a7a70230a9e5108e167a76fd34c15608e2ba617630ed99e3c2e04715d33b6898494aefa29d8bfe1def0c13da0a090b04826a4843a16410f50924b2f7870c010b9e824341a1a177d0b2082e345b1943c3841a8563c7dc209e512cc5370e139208350ee487f24105215a9307e82d9413ca0ae50fb29adc4193a570329a18263add870967040b8910455e156c38ae48331c2bce0ad30b69826d42f6a1675271e8ff94194a09a90ecc8ccf43fb20c78ba61c30042b921e7505da82b4c2bce1de7053d879ec18f60d070bd390874158e09a90fec85e242dd20c79060e876643f426af8b5a1c2b4c2da60cf3127e54d0e2b921dd338a18317414ba165d04af87a7c18a61d890ff682a4c101217a713bb85bb2e287173d0ee99c10c3afa0b7d0b7187b8c13c615e30559854dc3b3e0b5f2a219210cf0861d890f3f9890e10120cc906038c12414f6158d0bd382072a8871e751d4e8fc9415a57843aec182cf2b087231d19679aea290870b5d38845c10e2b921dd304369b80cc7060c95054a85a542f3e5783858f82a4c10121f250663829ec138e738386298762412c96383859e93a0cfc065d83a4c18316c3cb676fd0b7982fcc2ab60abb0b1d9a60e8ca21dbca4c1c2cf43a7a153d046e9e3c447ca74030f9e9fbf29d07173d04be828dc2f7a0a7d0aaf96a0e133e0a9304049ca0e2b920a6306298762459c60cc906038781c120e0a7b05bd87dec1a0e174704e39b5e415ce1fe704d487f642da6503d063c8208c2f6a2302ab81c7f2c185616f30ef982aec2cb60a3b243c82d8aa6072a9d04049aea4488209670eb3829ec2af60c070b838ea743d9179039d678227cc2060c5ea481c335c10be1f1f3081c762459c63002bf01d37f4c7fa55fcb701c30042b92173d0b4c85664132e0acf0ba78753c1526080904528331c158e7c03853d879ec1a0e0a072abe5d00eb1fa0ba305b1830ec1476326504f9877cc3eba0b5d0675830ac17d659fd2dfe82b3c2c5e092f0b9785d3cf3fa1d4eadfec5bfc19fe7dfd066f85afcc7fb085f3cfe87c7afbfb08ff0eef957f49bfb1e573cfe8295aabfb3acf044f8317cf3fb0d191801567f610020b3d04a687934181a15830b60831e2fdfb76fd0e9e854f416ba4afcbb7ec2cf42cb61e5b0ef982fcc17d6163b38b852bf610020b3d3c78820ec147616f30ef985bac18560beb04a68793417fa3a150f46563f6167a5f910ede82d8c5c12155ab07ec574c4b321d3d0a9e82374e26261252bbec5bcc2ae63c10a3bec56a41662533cadbec91042e222990a5bec314c9c79737d841a82d54186a3ac705b18ac9c2ec56d7d9d4e8c18a9afb15a9299e5d5f660c62440aabecea741352168906645e5f618560beb0b3c829e46bae0800a8bec20042c960c2b0fa485d242cf20a7906608ebf2acfb09c906258316c79317a7d8598969f62b52781cb53ec252c2de61fcb0b3c8809c14f1427d84e987b4c1726280511fa531f660c628acba3ec301c55a2587cb23ecc18c7a0a41292c3ec5cf4180e1e0704838c73414f60b7b0fbd8205c3f0e1fe719b887de42ef26f510f695eef6180233f10b9e5aef610020b210f465cef610020b41060658ef646360c00a1ded514410017dbd8b4e93ca497516dbd8eea85aca9b7b15c90ee9831ec12f6177b053d855ec3ef617c70af385c1c142e176704d48c5a466e228ad0aea8334ccd7b09750bc9879542d655abd862d8596c2de61df305798252c2c9646d0be5ec7a343c995cbd84e4833a416d23ec6ba5ecc3c4100154bd840085d24129a0ca11a7e562f62e0e157b04bd8759c88d23702b05ec5cf43cea3169068382c1c2e0e0a7b0f3d855ec2bce1d67145687b4c8f2241d104e954cf6f03a1e43057f974f2fa7b0bad3dee574f6c07a1fbeb69ec5cf43ba60a63040185c4c10461f830bc18ccf42b8e1dc70f3d87dec182e08670b5985f7418394e3d8b9e8774c14c60d07058385c1c3e0e0a7b0f3d855ec3ef60ce70af38571c3e8e161719b882b4c152608030b8987714104616b30fc1877543cc9503d8ff294872c07b17cf3cee500f63f960c2b0b79877cc1736165b051d824f48fbb77b905b15ef7618021ec50f888f24412ce1d670bb3829ec2af61f7b04fd85c1c2ef6316932eec2ec476824a1cbceec3274106a41dd04f298772e3bb1fc30b5b547763f861d96b0eec7f0c2f5d41dd8fe187b0c3b865add0bd753b76180216c505d8876c415a21e310b2056b76f98a6e8515ec8966479725c1d2c2e9d3742afe09d7067b9b272e9bb15c90b9e8774c175a475d33ae831743cba162f0b5f827fc2ffe16ef0bbe828342ba209671e6c822b2cebb415d31ce51d76180215c90b9e8210418820a710b38825c42fee0c0f0bbe8283412ce1567053d879ec134e1fa73bea87bb412ba0b53049e857743fd9415d8600857242e7a17810fc0856443b220b91051b854dc2b0217970bbe85b1412ce0a7b04fd85a1c2c8e15b119b49567410ea1ea30bec82a4c6159585d8ae485cf43ba60c950f4a82b3c19be083f0f1f82dbc13be)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79cb86038339c2bce33a7369e9fb2c2f6a1ed2a0e5d38f4fe217ecb86009b4f42baa4b050f69859042cea1ea116015eb2e2b92156f048f82954101278cb053d8301c198e1f2505e287d1c2af6170704d48ea745b4d78cb8ae48341c2e8e09a91d4e82f143d1232fd0f925fd2ec5c223351ad35bd2e1802173d057a87c7c10121eeca3a5c5724511a544324a58579c17ce0a7b0abd8341c2e8e09c7040b8209c135233710aea85a2412ea0965052a87712929715c90b6982b4c9c7a09b50bda8cdc413523fe5050b85a242af60cc904b287d1c10121dc4a525c774c66e236150b595892e11a20a68a125c2cf411461dbd18a885b6a989715ef3e0e99282a89715c90554828dc2a6e4dfcac25c5cf414fa5a82a425c5d9c48a21f7b0bbd9eea2809709c9041a8574c4b322e672d0583124ab16093d05ae831a411ba1f5d2d799849416c61d7305d1822d44f261d6b1cab8a9faab1709c9041a82cf42ba60c3d298582f4c2ae61e7305b982d8c10760c3b051d858ec2de609f30ef982fcc15e60d1b0aad8c7a413961f1b0a9d830ac17d60a9b065d85dac3f5a1679053c822d43b2a0ba92d858787481160bfd0efe85db2811732830f0985db2be170c010ae4829c419ee09b70fbb824542d8a4d30ad85c2cf4a3e66ef318bf87c72a6170b3d30928acfc497e16f305798252c3cd60b9b055d9842c16c61683053c830ac3be60b6b33395842e18760a3b0b1d827cc3be60bf30fa5830ac2ed616793505829e2b417086d29055a82e106a15d326f9854caa41708350ae99f5cc3be615f304258592c2b9617cb0615876ac15d60beb054d82d6c3a760cbb0b3c829e440f662f30bb1820ec1876163b0b79827cc17e6094b0f3582aec63d21f4b0bb596bcc127a75f305e9937ce10aa325ebaf9c20d4167a15d30a99879cc16e608b50eca907cca3e71e530efe8344a83e76ef318bf94cf43e396ef3859e876f4650615830f1c8593485aa1f1cad79c2724187a0c69046e87d7493a962f3840082724167a15d30afe876f4130624bf0b41828e412721e390b7982d8c1302094b0f158206c63d20c3b0fa085b04198209f30fa58786c3db673730ed9831a474b57373841a829a410aa427904515f5ce16d61f9b051d87aec16c617632fe9965cc2de66672acb9c2cf42ba61fcb125f859e42bfa767305e9875cc2ae6354b1af75d9ce2ba630df0a99599cef4e677b9049e5e9ce1392083537dc8574a94e7080104e4820d4167a0b190f8c8226419320a990f4b822dc119e16cf0417830bc3c5e1d2f0f0085c04197a1ebd063c87f2c10560c2b0515858ac2de609f30ef982fcc3fe6170b0bc58252c19960bab0b7582aec1a161d8b0595856ac19d6099b0f6d854ec2d160b6b0b2d828ec2d361feb05b185d8cf86644b3050782794123a0b1d3559877248ef96ab384e48574c2a5257332c999d74c2c92093d0ed9854cc3ae61fa3051882ba2896709c9041a83124122a71330a9490ccc3de20d192b9982b943eca154f180182d3aae6715d32c99824f43b660cdd0a998584c73021d730b128d80a866708350b0e8273cb086154f0572964cc127a0a6d063685892b26709c914ec833a45ea5713384e4820d42ba61dc925198587416ba09cf049e9610c2ae6154f0a9982b9415e22b8ca519d08cc139e67d306068ba0a84671f8d0f8e5f0ce139208350ae9857942e3a1e1d068e8283c139e47d30ee499f4cbfa608a305e982374694e2f52afe9c20d42ba617230bca8a9642a6567d38fae900f28fa709c90ae9854a4eba66dd30ee782c8c5e2629d90eb987e8cc3916dd38fe682834f3a575d384e4822c49d727ed113c15e74e106a0b313a5087d44149e0bf90b91830d453b26720af69c2004167a4cd30f8c822643e9e082f063c95c0c8cc56ad38ee89b38295a70c5b041d9928aa5a7094b0ea585bcc3be6083b05ad9528a99a74dc32c6982d94122a43c324699d08ab1a751e3064e97d4a91a708350ae9820cc2c661f0f04f29ac8abea75c933da985e74145e17df055f877fcd5c57b53b1a983454199e1f5f05ef828fc914563538ae4820d42e7a1dd33a1182b943eca6c53052e859742c5e16bf04ff85ffc3d3e095f0629876243fda17a70fd38219c14f61e7b0fbd8301c2bce15670ee38ac643cea1eb5056992ca43aca0c9312b15b14e1802173d05319ce4c14821e990acc82b3c125e172f063e879f43a9e174f27898314c3b12156504e38571c14f61e7b06738579c182e08232b945ce4e2b921dd328c99fb8c152a1695058f85e7ce7060c530ec48271c14f60c070af38ac643cea3b8ca8c9c5cf43ba61d7d0b7187b8c156615370b3e8767c16be4f132a218762456321e07048382dec3ef60ae70ff38a19ab927083521e19024ce12658933f71828fcde261f8eac49c20d4199e6f130b075c24e106a0d1537898223a8127083505ef8763cde2709e53a1153c4e2b9208350ee99144c2f3a0a5d0b2e820dc2c5e0bdf04ff85ffce8461f6504af8314c3b121fed0bd39d78c3f4d4513841a85cf43ba64a1305be85b8c3dc609e30af182acc2a6e0a3f0eff9510ce8460ae50fb28767c16be1d8931215284e180208350b9e9bf8c3d32159904cb8333c159e0a2f04979d08c15ca1f650ea785d3c18a61d890ab28571c3cf60b071d4e8c00adfc715c9041a8774cd5c60d15054a85a5416ae17df041f9d08c3eca179f062987624e70609c70ae39d78e14f61e7b06038579c2cf615671b8c89104590a16c8a8f1c59dc2bee6b713a115fb8e106a6ae30faf82afc137e742304f282b943eca490305475ab8e106a66233bb187f5c3dfe3ee1062d8596c3cb625990b79877cc17e60ae50fb28556c18560beb0b1d85a7c3cbe0b632851821fc129a61a30f265dd8e106a48a33a1182b943eca5c63233194d8c9bfa3acea9b1c5cf4146e17bd053e8557c133e0a9304048314c3b1272832a218595419923d0306038241c3b320a7b0fbd831e4138e1fe70fec9598e15a609b50eb25198e2ba61fcb061585bcc3be6165b051d874f42a7a5b390bb15718ecd46) (ReplayFast.packedGroup 6 0x167b04bd85dec3da20955053d879ec2af61f7b0b1385b9c2bce1e17040387e9c142e176719b889104db720a150ff2821248e7632f50b8987b74dd72177cac03c27ec2b6168078ed89201e13f61dfb053d855ec12ce092713b357fee18022d010ae453fee2daa1ddd1b45876f46a9639290aad56fee180215c904fd8589c176216cd0f6882b442b1a2d00b6fdc30042b9252fb0538825c4115217f70607833dc175a4afb0506820d4b5f656fb050a87f942f6e55bb043b55bee2e7a73b91f1e957448be95afb8ee187b0c8eb94afb848e97c2c166d52fb8b7f833fc180215c926bd856443b22179105548275c175a0a0d23bd95dec2b6215fb0efd879ec2af608a70493985b4159a098d20ae55dee3cea08752dbd51dee3b861ec320ae56dee2e7a3e3d39dc82b34131a177d0449985b413a62af90453535ee2b921dd3223d832543d2a09df0ae882eb4141a747b333d899f418f60a7b0b238589c1a0a0acd0b51991eaccf74d9517e08789c2a4e1e75043a879ec16f61e470bf3834143da616a30fc996172e8f71dc30f6196172c8f7098d2c2e511eebb760c49283d561ee122a487ab43dc2eb480f5487b8ae49776c6345507b843698e4412fd407baddd8d82462d20d070b83829ec2af6162704bd8759cfb755bbb84fd877ec14f6157b063d8259c124e7dbb92208d0d2bb77086d275d926ec12fd75bbb9dc9e932ab771f55321d916ee2cf279bb853c8316410b23888a4ddc5744c52a0bad241d8910462d209671c5882ec29d7715c905f0858444cfa0c7b0b3d825ec2ef60a7b0f3d855ec3ef616270b738579c3c2e08070fd385c1c142e176704d48c79412aa3371122089274142a1fe5042490cec3d66473aa79dc2834175a16dd0be6822b28e77173d05318e9f41126177d1cb98cbd4175a09a2a19dc774cc24a0a730eee85acc782a17130f6e90f6c2ec5793b8ae9957ac63d216790b7987e64107624bf05b185d8c7302172329ed5d8ee106a0cd5211d984946d161fa305b1820ec7b1616f3051c968c2847715d305e98bd4c62261df3051c830ac14f1643b8fe5830ac2de61df32c999528290770d070b83829ec2af616270eb3891049b296fdb843a829d462d209190b83855ec12f61d67133e89104a19a307ca9edca71c3ae62792a1edc588c18e57ddb8b8682882bbb724412dbe8759c17e2286caaedc247c3f3217991c445e76e106a0c4b05258592c3c9616f304f9877cc17e60af30aad8272c14d60b6b051d8bd4c145608b505b1859e453da390d123058b6e173255eb0b3c5f36e12960b4b0b7987fcc107615bb05b1965cc2ec578db8b6287b442c0968db84e4820d43b9215a9202582d94146a15e504f282b943eca086d36ad59d6e1a0e17070f83829ec2af61f7b0af38759c2c2e5d5aa1adc559c182e5d5b922095ca2dab715c90ee99fbacabd6511b332d831742cba08370efb858bc2d7e1d8f0f4f82a4c10120d190b768269c8f3615a6b32dde96c196e636abd2dc5724f8b608a90bfb8303c2f6e08773cfe82cdaf8b7785b2a2d9046c3c7e445b058f5516e3f1e0b0f222dc2a4cd0b5785b866f9046c151d685b8ae48774c97360c950b4a82d5c111e0b1f0404834643e4a0cc7056391e6e14f61e7b063d8281ca3454b9ba08d82e3c192e0b0f0b879fc6c2c12080106008572418a674c30f8e87e34d9360a7b0af382b4c2da609b50bda859d466e24b7d1ff28285c1352333d0abd87f6412f60c790b2085e642c4216b904c08343c6ab20af2b64dc200418020c7b210e859043fb216210b5c831e41a1e17991e34826045486083abf8dc30042b92173d0ee98314ce9861f1d0fc695b0c14f60d07051385e9c102e421d04d48cdc43fb217890569831e43bce1d990f3d82b1c194a1e550b5985f74dbd5511b864d917ac1535411b8ae485cf43ba6541b0ebe85b8c3dc615e30a9b87ef42cfa1d9f05af9510c101246ab053d8341c138e09a90aea85a2412c9541bb8f59e06c137e4902bc0dd512c2b9263eb0aaf8247c10120d1933f5829ec180e0cc9193187a246a027ba8b3f5c774c18f608173c659eea4f7921e551d3a8a232c7d7173d2ef585ef4b0955deb86299caaadbd70c1d052187e842f1955eb8fe5830ac8bd716f30ef98556c15760a3b15545c7aed4d60a931e3387c7c8cd57eeba0559abacc6d658eb0b8785e7c16be1e57048f82a4cf5956aeb86008572414e216710f3885edc166e09b7052a82a4c3e4a0ac70f3d8281c1a320cc8ac75c57243ba6636b2fb583254152a16952bc18223abed70c010ae485cf486d61f75066b87c7c151e0a9304049bd2c134e7c030ad358daedc06160ea1b5d75ac131d7d6b8f519292abad7173d0ee9959ac2dc61ee30af1854dc3f7a167d0ecf857bca8860a55040487c948d560ac7053d879ec140e74aaab35d29acd4d6466b854985c4c133e57cab535c2a4c14ad4a6baa258314cf0d6096f04cf8a234a88674ab35e5829ec8e9615e70b3a82b4af0d70c010ae485cf43ba672ab06118288c2f7a0a7d0f779510c10120a552355829ec18f60d073a55826a4140e09070aea85a243cf61f7b36bc82b1c3fce1fd9065282b4c3b320ad90b3a831e42c827fcb0fe5830ac2b420a1f0b79877cca6f235450b2d8577448f146ab85318301c19ce15e7331589e9ae557544314469d2ac14f615e7056985ed43b124a2aba55c30042b920c7b06838271cc77a09a90aea85a243aca33a72015502ae180215c90b9e8774c18ba165d041b877dc2c5e16bf04ff85ffc3b1e1e9f04af85bbc15260a55040485bb4134e15a705d3829ec3cf61f7b063d8271c12ce1de70f63832942db20ad90bbe8590410a6098904dc9598acc5715c9066487b242d1235011b8c528ae1802288d2a2185b24674e702b053d8579c15a609b50b3a8cdc47fca0a170eb2855ec3d423682b815c300418f6421d2015c7a842c817fcb8600831ec3a8e16410b5c85912af9773cb35e58ea742e0e3a673f885af2e93c233033fa55cf2e2b920c530ec48b38c839609a90aea8a88cf3960a7b0ba387714cee1))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e4d05268790ce96e72170fa485d2418b60b71048485bcc2a9e1f2b05d5950dc88d27436ba5bc312c1496164b0b79827cc3be60ceb0b2d874f44d721f5d0606502de139215292b3e85da42de617490b758a7641496164b0f46827cc3be60a4d06758596c3a7a26b90bae83032da6f153d1f638316c2cb609090b79877cc3e560bab0b758592c3e927cbd0f2182b0c109e57ad04e487b14a86e4469361b854a4677a70372e5e875a4169e09c70bc2829ece62e1e4eb61bc2dc42a9e7437864e92ea2a86f167b0f3d8571ce06e0b710aa7832749e51703784e4854a4677a5cbd0eb482d3c2f0a1e4f06298275416721d64a3ebc20d42e8a7938adebc2cf4abae44d70a9e825343c9a096304fe95b5abbaf0801059e875d416ea0a4caaebc20d4167a15d3226b825343c9a0b6304b18751413fa56d70e9e9c85c185a1db317678292aadaf0801062d8296c2cb65abd0b79827cc3be60af306758592c3e9254bd05608303299af0c5b3a6bc5bcc2dd61e8cb26bd635c89af17430aa199462b1af0b3d0ae9825343c9a0a832bab855cc10c61ddb0b798312c18b67216ababc2004167a153d36648fb1c18b61dbd065085bcc17ea2188a1abc2fac2fd61df305f98596c3c967f96aaabc3004a29235951ee68761c170e1787053d879ec2af60c7b067d8321c3d4e4a570b20824c42e721eb1171a8bf44140a2390a52bc2d6444cd72578ab4854a2a4af080104a082d042a597c578b79959f2b8af31d72a2b5b15e3b3217f8a62bc27143b49745784ce89272a8af15ad322bc2b0ca42d4457841d828ec2c7616f30ef982fcc1296164b0f2d9fe5ee42e153cafcbdd2f4e42d6f97866e878f29f2f094b0ea585bcc3be60c4b0af98af643e916b978a948335411697397841d828ec2de61df305798252c2c964d9795ec91b42eb2f1563041d92a5c1475459784e49e65e3b924d7caccbc27ec572a4997853d8259c5159519784ce926eac32f08010f2c89c0c602d5e9784a083342dd2f0b3d045f8fb8442921dbcb34bc27242eba1f5d14e3877742a514a978b79877cc15e6629795ec945f2852f167b102e875eab92f364d310b855ac548631d6aa4bc774c8af21f130b598775412ea09250f325c25e1802173d068385c1c14f6157b0ec3825ec3ace57150fbc59c5e2e7a1f790bbc8a26411b20cb918185cc5e3b0e228ca98bc574c8c2e0bd33e248dd3c64c96d17841a9c85c11ca16e53af85945e2ba67c493c44854cc12460ba32c7e5c45e18b61e5b0b7982fcc2c760b633c4485d8a9c2f0b3d2c68854f4efe229d8a30bc574ca2622e391d8b99e545ddd7217afd482722a42f0bb9310bc27242ba65ed3050e97f9c12520d150eab859dc3e9e0ccf05ef87f7c147e08330b199234cd6460b653f1157f9e106a4a7326f385e743fae15f7051785f7c3dfe1dff1f7090f0c4b320915057287d942d3e61030f2f5379ed1b608ff041a87f3c9ace0b6504f282b943eca7366b8f3ddb9c180e0a07053d879ec2e8e67eb056388e32edcf0cc90f6487a242b127ba9060897fec18f61d7b0b2a829ec16f60cc704638f632d9cf1dd313fe833242e260c0704838b28c14f61f7b0fa985d1c138e08170ff39b6f446c55f679e0a8e1a464294f67859e8f7642ba557679b0482eb4b775476784e38571c14f61e7b0af390d6ae6cf098f0eef98d9e1a3216ff067f8597c60060a9ea6b3c200413920b3d0ae989664f2767cdb0a94855a415de4da728339569cb0ce0bd33993824f419d22f530ef9857cc17160c2b05f582c6c11360a9b05ad87cec19761679053c8f74c2b06093904c085b047d021fbeac33d84943bba093d04369aa9aa0cf0835059e8574c9f4e311305e993fea9f4f0801059e87cf4497e16f305798206c179a64a7041a830f4e64e61250b6a97c9cdb4f0ba305b15369e3f1a1f3f2a935569e100209c9059e82474d54e093d0eee85da419d26125321d9e76c5ea61679053c855243be60cc10af982e2c16b63406b553c20d4167a0c3d399398494782a16d505b185d8cc87635ef0afe859e2c94f093d14ec964cc16461df32548830ac2cf20a790fa0824e413015f27859e820ec14763d8b0b79877cc174617bb061585dcc13060a78b993c20d4864e15d2b193c24544639432785e9876cc2f66737d17b885d8aea4f714d04e65549e2d8a6dfb0fe68777c106a1dd73a4385bdc19fe16ff3b1d87fbccf8e171105f0858444cfa16b1055883334131e5ffb063d859ec2ef6249d04aa829ec3cf61f7b063a828543fca08870b1385b9c2bce08070fd385d9c2cbe08490faa82c248e7679db0f6e855242ae20968b3e3c30042b924c8704c79bf6cc28e4b4704d487b4412aa52c7053d831ec12ce081712208cdc4dd8e09cd0f138249c3cf6157b067d8321c3bf66587153a8b8d2dd8f0c010b9e824341a1a177d0b2082c0c3f2609311889829cc48e952c78600823ec13f608870b1385b9c2bce2e3504989a31c119a244132c38a99ad18f0c010b9e8298c139a090d0686859042ef6249d0fbd831d4142a17671cb985df413461f9319da52d1e2e7a0d070b8387c1c14f6157b0fbd8589c3ace161712208cdc4139a090d0bbe82c0c3f263113053988ed2c28f15c9041a85cf42b1a098d0ba685534f08e5ffb04d48c1f4e55a0ad1068385c1c3eaa0b09053d855ecf3b608fb0eb3855242efa15710f6c82882f08f0c010b9e87b4412aa5e87053d823ec110e16270b738579c3c2e65870b20859ec2ef6249d0f3d87dec18ea0a150ff28201c3f4e1767042485df48e7608930f6e9bae2cb0f0c090510825a43b32095d0b3c824f43f960c2b0b79877ccb2655e87860085cf418f60967040b859042efa3371060487b6411260a21067d85bec3cf60b7b0ef38769c97d94c87868c961eae90f16f7067f85bfcec761fef2c43c3004dfb665073e8385634d60e1ed105d8827ec3bf60a7b0abd831ec12ce09270b20891047c916b078ae497fec13520d0d0683829ecb7f57d07b403824c4900e0bb10f6882b44bff565078b9e85c4417c21611133e97fec18f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f770f629693ad8bf0b3d2ccf9c17c2a7a6cc9062d8ba643b7a16f3253a94e7ae0bf7f9f1cd482d8c8ede23e4bfcfc2004167a539f23b78552c3a9609f30ef987c2c11560b5b0ede8220c8b3d539f840082cf42ba6153314e385aec110609f30f85822ac8b3f0b853ccfc78841861599f84e482cf42ba61dc9254f85bcc18b6083b0a9e8f1a411d21ddd0a998a71c2d76088304f9822ac17094a9f859e8574c2ab60abb0bdd8a7643b7a15330a9e9fd245d31549f859e8574c2e3a091d061e9613ce7de471f069187c8c642a5f670b798556c157617bb0ede9fd242a65471f840082724106a15d3260f85bcc15e6094b066587cac10360b3b055d85eec2a5215330fd18758c2ee60c3b051d8f05413e61df305958786c2c960bcd310f875a4106209810ea89495c2a5a16c1056083014126a1548b10fc2cf415d20b8505848260c13254c1f840082cf42ba6161b041d8c8543ac61763172287e8c40d22cf90a9982bf42d761ebb0a96827cc3be61d510565857cc13020d09041882ba2e7df0835066a82b5459f23fb90b798c852dbdf15d30ab585dac2de60bf3055d858ec688959ef84e4820d4d72e44ef1cd4547be2ba6094b05a585bcc3fe6083b0add92bbaeddf15d3062d8796c2de60bf3055d858ec95df436f0a995cbbe18b6165b0f2d85bcc3be60bf305798592c3d1634d92087593beb6de44d6a277c20d412961d4b0b79877cc3a56156b062d820ec16b608b5203c8758cbcf20c8527a48bbd28edf09c90eee9583ab6df3f7d1b849d2f296df09c9041a8574c11ba53e0a1b7c20d42a8a1fa305b15b5be2c8e1e47053d879ec18f6096705c3911a4fc59696fac5e8c5a292df08350ea29a522a2df08350ae982f4c2ce60b6304b1875141145766f9658825e2acdf08350ae9854cc10c6154536c45a9be13920b3d0ae982bcc3de615f30b79827cc3be615eb062d85b6c10761eeb0ea587aec3a7a153d04b1876cc2a661ddd0a9487d7411461f3d04fe95ebed77a0c4cb3d7c30042ba232950498859045862357104bc54ebe106a0b63041d828ec2c7632650b79877cc17e60af305f58796c2a7a66af04f29dabcda5e7eaf0be79d2f2fd5f0801059e875d416ea0c4cbb57c213c135e46aeb357ddb44e26146af95ec85ebaf55f0835330782d94166a0a35049a827943bca16e5047292e3c3a7a153d04ae85774d25e1e4305b1820ec147616f30ef985bac17d64d2f3d7c83274da5e1eaf0627859bc18de15af065782abc3b5e244105498314c12ce3af935a1574be2eba3ca4b697c7f0c3f7d4d2f840082cf43c9a5dd7276785c043d7a1e8cb497c5cf4845e097d0abe828dc2fee1e2f0f5f831bc2abe099f2767829fc18a6169d0f628d9242bce4b15053d831ec5d39422fa5e787abc189e084f0b37856bc2d6e1d9704d7821bc195e0aaf0600857249d9e1daf062985a7464ea29f133ad82a4ce29a55d10b698579c14f617a73fe152f3eeb9e0b19056787b3c2c5e172f27678573c2d3a4e14bae7c775c2b921dd33e6783254152a16950f3b8233c11be0cdf0f1f85e7c163e76cf2767d013cee9d76cf8b6f8314c2d3a0a9330bc85b4c2bce0a7b063d8271c12ce7bbd0f325f33e16621ec524a79e53ca19e78cf0f3f831fcae9d78cfb9a797d3cae9e1d2f0adf92d3aa19f08b70ebb9adc489ae1f76afa7c30bc197e0c7f3ba7dcd3c969d574f864e8f41488d27b4f9e829a2d4975267b8a5a7d135cebe1734fab8489ae446ba341905b185bcc12161d2b0af58c8d4bbae6749226b5e53e2aea16cf3827854fa929f1f8d0f889693cbc9e16bf05df9c43abc9f664f05af8767c962a169d3b265993e11fe684f0b4e9a2d2b49f0c010ae4831042ce21e7106548303c10ee17b70b9e85a7418a6476710da8c9d4df621564ac27d213c1391684fbede99ee2909f1dc93d3e5c13e89ae0b632b849d7c2809f0801059e96e3cb5a259d93af885c04197a1ebd3d6c98f62b71f15430ba191f5a971f0b3d062d8596c3cb616f30ef982fcc3e560beb056d858ec16c61d630f21823f4a31e16bd2eeb85b0aa31f0801059e90c3c16320899064c87a5c116e08cf0b67830bc3c5e1d2f042782d3c2a9e09850f2782754167208c53787911a418f6097b053d855ec3b0e17c70b838285c2af2316919b8825d42caa152526de5bc3e3ba66717384b8761c2f0e3169053d855ec138e081704138cdc4cd7a5496a187d135c3f7e0cff0fe78775c2dee17af0f6287c442dfe1ddf288785afce21f169d204a5443e11fe610fbede82a7a821f080104e49ace49d7208b1219c854a2ac1f7a7d0a945983e88ae79770fdf85cfc2f9e520ea507c2c242e1243f6a907da7dc3f9e1ddf360787b142f5d6c0fac0785afc137e0bbf0ad79103e3f86780f8b4e9f3dab01f08ff0b7b85ebc3f86600ea807c24347be1600f8f8885bfc3bae0cff0f0a85a747a0a08351f1e9433451da097f3f1682bbc3a8a1f230eb158fde696a09b0a1fbc200413920c5b0b2d85bcc3be60af304a58592c4ad20980acfbc2674a19969f7bc7b95bdcd99171f78ae98316c2cb616f30ef982aec197615330f398554aadef083505a29e3dc4b32155b05ad85bcc3be60c4b0ea59c85a85ef3fe10aa95f3de1802173d0fba823d419be15af184287854ea4d78f7841a82ee4168a3f49310b5c3de3bbe0c010b9e9eddca6ee1f75047a856bc610a153f059f9a2743edd7b7786278add42c9e15cf314a82f3aa6ef75770f0a876bc3e5e08af05d782eb4b10d7577b56687efccaef097f24dd82bbaf2ef08012bdb8252c2a961d4b0b79827cc3be60c4b0475857ac18b6567d0fc585eac3dd615f30fa485d24bbae1d3d0a9e9d1dc89ae094d0f2682b0419420980ba3bc2004167a15d3044c82a643c021701065e87af43d1a0a4d0f368303459f20b730f3982e94191157b7840082cf486ae5dd72deb82c6411320c990f4b822dc119e16cf0617878bc3a5e1e010b80832f43d7a6d37205b9c6dcc36e084eb8dbc20d4168a6456b0dbc78543d8a76b7275b9335ce42d4eb7ba6b8312aed6f) (ReplayFast.packedGroup 6 0x1e7f262585dfb1d8396c17b60c23bc19de0d1964a065b06adc2097ef360cdc5c6eada6c18b7f85ebc19fefac18f62aeb06180215c915b6a63041a3276e1192185b243d9228ad0ff88759c2c82157b05448c1b3f983ccc104006f306138a394cee60c20ec2c7616f305f994d43998317312f4b87cc3e9830861290b92ee3a98328ad127a653062abab0c10e9e69306106a1de557406130651b274bd54606e306167a65910ae966306180e49973a3e6a3062c3aab412c68bcd03e183d1410bb16c306167a15d3062d8796c2de60bf30aad82aec2c76176332c882d8bde831d3d19328316c2ec60b630b798556c15766516f3a0d31f4e8fa16c90f64830042b921e890ac48f4145345ab418aae8c994c8a18b4185dca9503e6830b3d0a9e874f43aba0b5d270b8a7642de615eb0b6d820ec2ec60b63045193d443e7a09fd0b5d8313413e61eeb35de69506c42e161d2e2b82bcc2be66a6f0b79877cc18b67648e4a0c2eb419fe09153abea4503a2834f6705b16450660c63d051a1a8fae482518141843085c44f7520c7b0b3d825ec2ef60a7b0f3d855ec3ef60c0704438579c3c2e1fa70b838285c2ececa41310b9c6dc3cfe8c40e520c57242cde0c6f0f979ab4c13521e895120c5cf4122a33713f7083324695e178305c18207411da0ad2c620c790c8371f441841a85fa42e6a3da904a58752c169616f30ef987fcc3f960c5b041d857cc16b615bb53c08790c16c617631554bfe0410c2f3810bd77fe0612fef781043685ebd47021e7f2b70823bb1f0377b90b1e7de06175a0cff0b7f82bbdcf0316c5203d69e062f5e3f4905b185d8c55524f6779c08218463ae0cff49c0825fbe7030b3d0b3c8fcfc58319381c1c0879fcedc1a38190eb8c75ca0c183818506992853b020cc50f3767606180215c90b9eb92042deee9010fba823d415ea0b3f04e682eb42c4e0927053d855ec1a0e17a70efd8c5a417621db104e8bdc04135191818ea5b8606438e3f48d0c0c20d42ba6153323b799c84642a16d52d3e7ba063d125ffad740d185ca62e76d113027da063fca0a15052f8327dea0216f30ab5a8a043be61d4b0f5d9165dd50309c9041a8574c2a521f55045a82e542a66476f190a68a062be60b5b6a8060a063f2a4b48fe40c2ee43d8ae4815640ba203d90308931f6a6b2061802173d0b4c87a64179ebe010ebc652063b925a7cf240c30042b9215910ec88275c175a4d951620826c3d10316f704bf830042b92173d05d6943349b2a08f5057a8589c124e0a7b0abd8341c2f4e1dfb18b4876c4dd92f7018ef487ba42fd9d7018b9e875f4181e50cd0bbf71c071a021ec50fe7b2c0419ee77d526ca8cb642b4dcb01f98082cfdd201f301860085cf414c60a0d05d6943349b2a6295067a821f43c4e1e7b045387b9c2b461f2cc680c5add5201f50185798556daa033f493e3f65406180215c90ac885e4413ae0bad05068926455b208acf480d433412fda9018627859bc2b5e0baf3a9a87ed4a1999101841a82794d3ee76d115ec8dc247e91be019fa693653bc030c9d0b7f9f3dc3bbe0c9d0f0a9cffbec0309c9041a827947e921f430ea18556c3ab60b5b0fad85bcc13e61df30ff98562c18961fcb0e95831ac2ad61e9b041d87c2c15960bcb0b9d87eec3a961ebb0bf9822d42a522bd926dc6d006163a64eeea00f8004a4fe08ef063f829fc3eee153f0f3f8573c2dbe16d75400c7b143c2ad0012234832747a09d001864e8f414c7fde001beff8287419fe5fff3fffdf1fc2f5d5fff85dc87b1411fe1dd70f0a85bfcf9ee1ddf0f8887f3c2dee73ff9e8282bbcc7ff28ed1f1e9f8b2fbff0b3d0ae9854f48ede1533055d85aec3d7609bb0b79827cc3be60bf30635855ac2e36083b045585eac2f36173b058d854ac16c61763047c85e8c40d216230491827f43dfa697f0f62833fc3e22080104e4820d417ba7ff1104787a4c11fe584f0fd685bfc3bae17690f429f57c16da1fd90ab8823c419e20981062a83484907e08b505b29adc42ef20b870f3d82b1ce6be757f8ae48774c192a169505b7988c4163d697fbe3f82ebc3d5e166f063787cbc189e15af0b5b8765c10de15d105d685b14133a0a0d24dd85ab4fcf2267ca93fdf1fc3b5d627f8fe198774f8ff2bd9310b571fe139208350ae991efcab7e1e431e34820ecae1216f3055d854cc3f460ad533df85c74187a77bf3ccb8f052ef7f1f5d0f9191c7acf7f53af3d5751efe163a64ef3b778e6a478d2153d041d828ecae1216f30ef982bcc2c9675bfba5e9b45aab7f08352a4f9957cdbde584f3def85574ad7e1de538248330c168659ef1034830d4d8be7aaeab5fc200413920835059e8574cba7e29d90b79832742c36083b0eb18f1a4bcf22e450fd1881a459f21533057e87d0c19aa17690b5d87aec2a5a0cff047f827cc3be61d510eeb85eac2e7615f304c087a4c907e4e5f32ba900b4caea17af0b7b9b4faba7f73ef238f5b4fe100209c9041a82cf42ba629d90b79832742b160c4b04d58586c10761d631e34979e43f462069167c854cc15fa0cfd0b7e833542ed216bb0f5d854b413e61df30ea885eac2e7615f30b55826043d26483f0b7f9f3dc3d8a603ea41fc20d411ca15390432580fe106a15c52bef93f7c2dca3ce2a7efc27c4cfbe0b48abefc2b3ccef167df8eef9a2d4d09d7bdf840082724167a15d33eaf95c2451b21d631e34979e43f4620690a9982d0c15fa1f43067e85bf4157616bb0f5d856ec2de609f30ef987fcc12161d2b0b8d8316c181617ab0f7585e6c2e760b1b05a5854f43d261fad0a949ffc42d1a0b6d0bb4823c419e21f5104c087fe4180a0885107c85a849cbe0861047f833fcaebe1dd70b7f96d7aaebf0c010ae4821041152425eadafc777c3f7e17af39afd8d7c2d3a6778b1afc7b14e21e610ebeafd557c19ba153d04cd827cc14b5555f90b38a762cabf09c9041a8574c1a4620693d579b17c19aa0ad50a99856ec3fe60b4b2b075397e3fca1e1505575597e2b921dd30b2e879743bee09ff0b9485ccc18fe099d2bba5097e2d6e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e150eeb8777cda5e9e913e7b9b2d47a0a16f71f1e8a3b45a7a1ec5041a9843ce7fe7b4f0ff78565473021f23554867a46106a1f770a9f8f414e05a1ec514769ed3da00274371f1e823bc113e2d3d1cc087c8c2b2a17ef5548c58ec4ee259eec548c572417624edd189274a4619feac910f0aa0a443f86fc90c148f7245f92316df5a4885efbb9237cf7365a8777d8341ac918ae78add43f861ec556406d2463c2a6d2f0f9f9c534d96a4d950fdf612461802173d0bbc9d8b43ef19891857987bcc2be616f304f9877cc2ad6083b0bcd8752c3d7617632f6082d8bfe23bb110bd76fc47de221dd2ef88c242c1916fcc0f788c5acc2e267d6ae788c2bcc2be617f30b79877cc3fe6083b0f5d87d6d0e2317635c6082d8b762308357a808279545027c7f0b79877cc2fe6156b062d820ec3a961f9b0f5d87fcc2ec60b630fadae304bd81ed118ae9a044561826d890e9e854f43ebadcc105b18e604c8a215730a9987aec3be615f33fff82ee43d8a08ff067f85bdc3bae1fbf313f87c443f9ede00c088fa0445d3239a90e9e854f412ba23b97c08833fd08220bb9450887b15f42286110fe1a68430c2351dd0b6b7e847542216d70f88a54033423153f0ae7bc84354231fcf0f9fbc8431423fde10ae47c84611fe1ddf0fdf87c443c2a1fc30b7f82725282226b91a0c85bcc2a52156b067485a74106a610f3da78fbb32823c4110f59832758e01c411ac279f57b0823b8e10bd77e046e97a70692c11bf185ff41e811f570833fd0022a0115c708765c3e5e16b70627be38340230bb90f62b5f8300230c010b9e87dd411ea0cf5066b82ddc19be16bf059fb87843eddd7e1f3f085e5d5bc1e7e1860085cf587c216990f4c82664179e15cf15ba87f0c3c2a15d105bc8a5d42f0e0bb50abd877ec6c11c3e18ae4a1785fbc308a906548dbe53bc31f7738eeb06835bc316ef05b7857bc136e0cef0b27823bcfa7a1f112cfb717875542090ec2f0c30042e7a8ee10fba823d419ea0cd70b678337c2d7e0b3f70f0aaa84151de1e1f570854fc2d8a15d105d6b3b84610a1fc30f66932556a41cee1dc70856bb1dc30c010ae4be3842b221d910f4b8275d09c216c5757085b5d69c2b8e10ecb7ab870982ece13a5e82bcc2be66a6f0b79877cc18b6083b703087aec3a7a48790bb18788cfabdece1fe30b8185ff4216f30aad9528b69c31f1105d6826c43bf6157b04938d26309c3aaa1064b7e3862d8a98e0dc70df1fc4272b160cc70c2cf5ed4217cf6a3087cf4131ea4c10436ad98419fe1ddf0ae48774d44c2896105dcb5d8418ba7af92b2f73d8613921dc90ad4974f4b09dd761f3b0bcd8416c5e761841d858ec64ca16f305f9832743cb66d2f0a9e85bfceaee0b6533577cd86139217630f11ab58418b676ef0b798252cda5e0c9d0b7f9c3dcb09e7256d6b0c574c3a7a153d04ae9f57c2ae648790b5d87aec2b7609f30ef987fcc17b615f305a58218cda5ed400c4b0ec58410dece60d8b0c20d5ea0209e5514085bcc3be6156b062d820ec3d761d3d05b1a4404ed81ce618ed7859bca32e0baedb30c574df8c274bd057987bcc2be617f3353785bcc13e61df30ff98316c10760bdb0f5d87d6c2a7a176327b38c59b44c30861290ba3185f8c376fd2969874f42a7a5823368b8866414758c61c75085ebbe8c30c5b167e9cbbba8c3c061703085bcc15e6d0613fff8763c3f1e0b8f0f478783cbda6d921043085a3c8612687ae830c223cf8fe1eaef030c316c10768060e030c777d2f418061eed0874f3ff430801041d828ec424a16f30ef98280411c2155b05f589244f55d97a1e6d0874f42a7a96a1067fb768410760a3b0b79877cc15e6094b33578592c16ca08ff7ed083275074275bf475060e863f1e7518fed0e4684eb7e098eeed0c574c2ec60b630ed9a1a839b430b3d062d8596c3cb616f30ef982fcc15e6155b055d82fac2c761dbd05b182a0c19fe08ff04c7aba843c2aeea148d0e06842f7e1fc360d0c2675f90181a1ef50879fc3f8659f6ef50d665cb17a26e4f750dd2f43c99aea18430919451d431f110fdf7da86189217cf555075a865106eaa0cb50d9d443aba176305b1a1a86e9c2faa18ae982f4c2ae621cf0a9e7aa863d3ae740d550c2a754541caa18b238791c14f61e7b04b382e1c515a1f78d150c30042b92af21419085e043f0215910bc882aa42d520a370a9b8275c2f2e84a104309485c16221d96c250fc2843b2e5ed36c9085b5c141a0d190b6282eb56a41f0a18562ac2872142d0a1868c8a403214309fb0efd82fec14f6157b0fbd8259c102e0be714569fb835e430c010ae48210418820a710b38822a4195217f70607826dc122ae32105648301c14f60967499085adcbda6d92124b087ddb26430ac54c6078c8610c25217058885adb06431ddf047fbd4837a430d190b6295d9b3a430b1f040487b24659a757ec690c2c443d5df5218f9fa64836a430bb10afd879ec114e0cad04568588c12ba32650bb1764871682d5c0cc90c30042e7acc210b4c87a641332172f05e78593d384209150ae4834642d8a15d17510825e43b0e0b870bc387e1c14f61e7b0abd82dec1a0e1e470efd8781c652a16050b6487ba44d5dea21841a8313cbda6c2216ae098e442b9e0ae51c6d820243a9dc221b3a8a2d042ec615cf0b119a18338430861290b82c44189dcc218436bc705a382bbc10b0a87b15ef820d190577ae0843afebac0dc10c5745d0420809054f7a086180215c90f648301c140e1607053d879ec2af60c7b0683833ec190e1dfb356987ac413521e310b2082d64fbb5f7c18b9e8774c2dc615e30af78767c1a3208091566901a37783e3c10b3785dfc2bde1d9f2f6985b14182a08096ae0934c43cfde3c18bd797b4c122ad5c1067fa7705ed81ddc185d6b9e033b83cdc1064f94c0c2f7dcdc1868c85b15928248413d20757062ba65c570579857ccd4de16f30ef98316c10761ebb0e9e921e42ec61db33eaf7c707a382091540e07470610c25217058882ebc1a328140c0e0c20d54d820bb90572b9b051d82) (ReplayFast.packedGroup 6 0x1df305f98252c2b560b6b0f25854a42f2a08b5054f8597c17320b71041287a942a91f5f18b2f87cfd4be20a9f4d7882bbb4be30aef041a85e551a62169d04bf85bfc3fde5bbb05d8876c42da21531049897feb23e315c90e94856a4193abd710fdfa9dc5f1e2165f427882ec413f61dfb053d855ec18f609670493b6bc535e21f6f0677857bcfb75daf18f8fa93c335e30801041a856541732db314e78b6ec536621fcb0415afdc42de609f30b858342c72a20a30ce78caf643ec20af30af985bcc3be6090b0e95824ac3ea220c8d278c767cfb760c9ec278c274412fdf8f18430bc3c43f2209d106778297c193edb314d987c3c63e7e165f0577899f5b7620c7b5fb8829ec17a25806dfb8c27243f960a2b0b7982fcc12960ccb0f25854a53f620b09051e85d234ee30c010b9e9e36df76216470f2382f8414f61e7b063d87fec2f4e1e27133e821243eea08f5057a82b342ea6081cdeb8c76651ce21fbf5cb8a35c5b8a2097ec6b8c5cf42bf61dfb0f3d855ec3d0e09270eec8770c12061dccdcb8c3004139208350430857042cf215d90fe5830ac2d0e16f30ef9829ec12960b6b063d854a44cfa1f6f0f8f8217c3eaaca50c738c27243df21ed10fdfa11c564e208610b3c87f2c1456d2b10b7982fcc12961e4b0a9485d242ed2f130d938c30042e7a0bb104fd857ec3bf60a7b0f3d855ec12ce1e870f238569c124e34490b0185f6417021fc106108773445ce2440c238c28f530e21f3f0b7f995db30e30c0104e4821842b8216790fe585bcc12960ccb0a94b3ec42b620bd14fd88217c16be6506cfd8c20d43eaa0b09057473ec62e7a09fb0afd829ec3cf60c7b0f43899f410fa17d8c3d8c949415e5fbb18f688f8c41761dbb1853c859e4173255dad5d8c2004106a15d3053c859e42e920c4b0b7982bcc19960abb0a9985b54116a0ae914f68c30b5b6309ad71988ec931b6308b50fcaaf2c36b63091d39cbb4ac5ed6208014cd88af647c1a0a790bcc8a30b33630835059e8574c15e615f30bf985bcc3be61ff30ab5876ec3d761f5b045a82b542a661d5d0b918558c3f6617a314a67dac6106a0b3d0ae987e55796208791f06828e42be617f30ef987fcc3d761f5b0a99876f43f460d233acb74ac63f960a2b0b7982fcc15e6094b0f259365b79631f990afc881a42ac5ecb18ae48341c76e1ccb1855582eac98adf4b18ad6becc51681d4b1840082e6410f23cfd0b3c826042a820941701882fe42b8a0839067c722c6100208350ae982e642b2a08b50ab5875ac16d616f304f9877cc15e60b2b0ad5854ec185616791e7e826042a8209410f128301413660d230b097ecc62b5a23b92e2b76cc766620834cd98c20d4173215950b3c87f2c4992082ad998c5d54107239c8c998c59d57461e331dc6085d8b466308351fa482794d3ee1f5b13848af633a630d1936c87b4c68fba153cd698c56b415c271b6c698c20d4107217551d04754c7b46209d2ca98c314c2f126d3d0569714c6139208355f1882b5419aa15290ea59a9f43be615f315ec7c4c61392be3105b4854a43a964f970ef9829242be6517cdf18f98c4952e9e31e718bb8c62b36165b37cb738c6106a15d305b58596c116a17b30f1e798c6106a15d30ab587a6c18b65298dd18c875411a5da318b89bb2033463e2310f3a8ea741a0e1f07053d87dec2bce161747c8788c62e7a5d290ee9708c7b8620c9d1f1e8f4150921dc31864e8a3b338630a1d058e8323de86255191e467d0c63b3a59a93b70750c61802173d2c3eb9d043d9216c9068382c1c47ea1589053d879ec177a16410ec38561c3f823748c818c23542a65e03185cc82093406308350436b9945aba208190e9abef442aae0a7704678237c7b521d4b1cd4877cc3c860b5b78688fdf42dbdfbd199318241c3ef61fe70aeb82bdde7a1cbd18691877f41809f3d19ed48252c3a960b4b0b79877cc3fe6090b0e95820ec16b615bb33a4a37442e7e2aa8c6e8c790cec9a0cff36c8757462e7e17cf52e879746cbba0c00d2e8c33fc180215c9041a8774dfea21e43486882a542d2a1557053b878fc1652f0d10b6f82b0c7efa1743046187abc2ab60b5b0bad87d6c2de61df305f987fccc0521d2b04d5855ac1276092b0f5d87aac2fe60b1f0acab5d4559a20c070b038781c14f6157b05bd831ec3df61dfb0fc38b4f43d6217790ad0874c359a30c01041a87b242d9215710ff8856243b1216410bcf831ec2ecaca51053d9f1e42eaa3a810b91833e4d8adf0d1860093654175aa450c868cc98c120e1f7b0ff39d9347239ff5191dc8575c2dfeaf50cfa8c5c8c3f2a0804d7a8c2bdd84a21fbf2e2b8777dcaa1d7518600820d43f2216d159a8859044f820c7b0ec4829ec2f3e3a816528876642eaa20c8d9a8c2004106a15d30b1085624130216c90b2c8301c180a0bf9053d85c8c19f209c70a9982b54e706ca510bcf7954664c698c10bd7715462b921eaf0f978e47464c615d106038281c2c0e0a7b0f3d855ec1a0e08170643877ec104e3371356987ac4135215e90a98877a477860974c728c300509221f8705bd8781d34a1e65186008259c2ece0a7b0fbd8301c2ef69a518f6485b243fe220fce528c87b410698a5184e4820d42ba60ce90b6a824f42eba1532e128c7e3504a3ac5104c77f146f33e0800de28c5b151521dc5184e88f39338a31fcf0eebab1462deee450e628c5cf4b6fa33710ae68c604b9c21ed2f228c23fd70a1a45193108b50452718451e7c89c123f0a32c5105b16e1463bbe0d190f9fabe4540a21fbee428c572413f61dfb053d855ec1a0e160715dc6814619fe9f90e028c3005c7221641063d8245475e19f918b7f82454eaf9af91867faae439f231e1d4a6063e4684fa1dd2fbc8f2e45e981b791859e8574c3b7a29c72bbe8556b8f230801041d828ec2de61df30579830acd521ab91f9c887efb97230861290b9e723e7231fcf0eeb8777c2dfea390f1c8c5625dd01a39184c7834642dee1f3f24f06f6461892ed11050e82c74123aff1105dcb3d842dfe08ff6948833fc3f9e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf4698ae9820ec2c7616f305f982aec3cb615330f39854f370d30b3d57148574b30d30b3d0bb182d8cc8a20c8343d48ba641a4617235bc8854f340d3086d49d4701a63fde0a9f0b2f82bbc131ec7a90bd77bea63aba5648d7d4c5bfc19fe098f0bd787fbc2cbe0915177679ea611921e9d4c6071ea6122a30ccc3d4ef645c251fba9859e8574c2bd60beb0b79877cc2ab60abb051d876f4db4e1532c9d4c574dcd520bd3057ba76a3075308350ae9874d42f661d3cced4c20d42ba6f5a90ff48575c4e1df5a9ead4ac3044751d5a9c2d4af644eda2e129174c874f30b53080104e4858041452eea90a9e8316c14b6165b0f2d85bcc13e61df305f98556c19d60beb0b1d85d8c16c61e2347147baa79d522c83062d73aa6106a15d30e9e876cc2f6690c90bb179aa7e552083b0b1d85bcc17e6094b0f2d8575c15ee3da919329c4c42a79f2a9840082724106a176305b18575de65217e90ff48206418321d354794afe25618235650bd887ec418e21f170f9b829dc2aee09f705fb87fdc3a6e09150ecea82a42ab616f304d5824ec2c260a256e6482edb41530b3d5c60876f4157616bb054185bcc13e615eb0bcdaf8a31e530b3d0ae982bdc7b52094b0aa58e6a4a3de16f304f9a7d243d360c5b05ed87cf419ba300f04317cca6c8a2bd290aad82d6c2de61df30ab58316c3d7676c0de94c2cf42ba6b9290a998aaa43ae6157305d1bea84ce42153d04fe877ccf14609eb05f595ebb725309c9055d85aec2de609f30f4d8316c2f36153d0e9eb7d2419b9e129d550b1784151e160f059ba3b837c530c4d0616a3e033c5316b30aaaafc435c53167306418a71b1c530b3d0ede8303415060c4ccb14d0d5cc9ae7aaed314c574c17a61db304318258b745315d305e9855cc6521ea298400827243f62087105a4874db645309796914c761c170e0a7b0f3dbb2c43c8e09553c6d6f0a6180215c90ac88764417220a370bcb8215c3e221eb104fd857ec14f61e7b0ea38259c3c8e3c911a5a82ad42b6a0a450f3c85813e0531ef506266c0a610021d4104a082fe3c0530c010b9e85a643d3215990ba78253c3b1208c504ea859945caa0978fbe4c20d4167abec969e482cd416c61763388bbbd04f112f3410b798348c2bd608bb2fc88320c1506cdc8e9e4fd7242a7a6cc9062d8296c2cb616f304f9877cc15761edb065dac7239b930c4d0b368594beb93e5c90e9e8596dc09271f6f2e4c2cf42ba61d5d05ae8a7642de615eb045d8754c2aa61fe30b36879cd0391b1c98ae990bdc3aa617e30ff1945bc2a6581c994e387a0c1899bec98400855743dea1d3d062d8296c2cb616f304f9877cc15e60d1b0f8d82fac3f5a156d0626825342a820b2104c06ab26179a1e2ce564c574c3ba60a730ab985acc127a15550b898257418e582c99d7085723f9930bb70acab80c3b993080905499840ce3cdacc9841a82b94c5b58cc9da6483125b191b4c9f46482bdd7b2194c986258592c2de61df30aad82aec14768710ec64c2bddef229c50f464c5a3c192e1d370b07bde4584a1b0c9859185d74952190c9841d858ec2de60bf305cd85dac411e08b4efa4c7724ef719f4984519092ce9c21edb05d1be143ee938281041a6dd2610dae749066185ebbce930801041a82cf42ba6ac495724828d4126a1de50672857943dca1597055b8783d8f12aaa1171c874f42a7a7a890b79878ac3e56155b059d82aec55520c3b051d827cc3be609cb0595854ec1976e14905e9856cc3b6665890b29833e42b260805192887cf43e820958f0a4c2724167a15d30a999f57c3ce608690b29b2f441a25ae49859e8574dc4921d3d0a9e8c79d949216f3041d822ec2ec60b630aa98754c13660c830f7e963f3949315d30aad82aec2a6615b311649f123c49315d3062d8796ccf2a16f305f98556c1576163b394a6b126106a0b3d0ae987f4c7dc21faf062d8296c2cb61e5b0af285bcc13e61df305f98556c2a760cbb0b1d8754c2ec60b630f7e89c43c0931df30bf1832ec3aa580498e9e99a5c2a79bf89d7c48f6a3bf1308350ea282d143e5daf8984a58752c169616f30ef987fcc10760b5b0addab6c38f1309ad422861e26f7ba097efdc4c20d417ae1ef71f708316c2cb6095b0b79877cc3fe60af3043587dacb8ae6f48e1c4c2cf42f4616850642876f43f3217f91084821e39b130b3d0ae98252c3a960b4b0b79877cc3fe6083b44c482d6c2b760a394cc4c54cc3b7a1fa306918558b131308350fe5855ac10768db1043c786263ba61eb30b9185acc2ac617930ed187dcb3d130a1d18017ba26d2128250d744c20d42ba60b996d98b294419f208d524b7854cb4d1315ad7a589715c6e2e9890dd44c250411a1da89dec8ab4c43d5a09ad067fbd8243e7e097f0b7f82a7c2cbe1fbf7e04b7c2529120af906238291c14f6157b0b4e8589c12f61d67133e9f6eb291309c9041a87be42ba236097b84856c410c2267d0ee487d5417a20c7b04bd85ded7ee20a7b0abd87dec2cf21647050b85d9dca11df0984fd829ec18f6267d0b4e96eeb1e130be12ffd7dc26139208350a9482dc43b2ae30970848216418b23889053c8e8243f96082b046a85bcc13e63fb9068587d2cc495e309841a8574c57b21f610579857cc2de61df3048585d2c2ad61ebb0468829a4116a08dd481879426106a173d0ee98766410b20c590b828e2242d461ea31d0485df42d660b950581829cc538de109841a859e410560c2b0515827cc3be60bf30ad582dac3c9666f904127d82723e21fbf640487be43e7e097f0b7f82a7c2cbe15d1750485a7480f5ea0985f0858444cfa5ffb063d855a414f6f40904fd87fbc2a6215b0c104c28ac2cf1fc0984a58752c2de61df30fe5857cc7c1a2bd93cdd7d02613920835041ca34c43b2a0b950a94968c43a9616f30ef987f2c2be62bd9053c720261002f5f1043082f842c22a7f10fb787c7c10bedbb16d98a6bc43f960a2b4d9882dc42de60bf304a882bcc3c9609810b84855234fe309c9041a97fec2ad20aef6dd887f2c10560c2b051585bcc13e6) (ReplayFast.packedGroup 6 0x1df339bc70ce6f3223980c19cde6446ac9fd39841a82cf540d209450aa287514168a17450f9a858d42a6a8e590f9e87df54272155705ab829dc3cee0acf066f820fc3c7e0b6f0f57877bc3c2abfe945ac8223b4273fbd90acb82adc2b5e0c6f0b378765c10de16b70627b7e24115e963945ac8783b2c73173d048a834643d3ac83904309eea42bc20c11063d859ec12f6177b2425829ec3cf6157b0fbd85df4180e08870af38785c3f4e0a170fc98cdc415a6943905d7ad0e744826ad371c8650e63ba609f51432825342bd617130b7985acc3bb60abb0539959bb9073173d0ee98c18c2efa1f9343ec8a1943b469d31193187e0c180e16071446829ec2af61f530b898341c3a8e08170efd8209c2d662b2f11a861f678aa20baefdecee764122aebd941ec66f663b3abac0f5ecc30042e7a16990f4c82664132e0cb70b178593c129e0b11591460f66180215c90588834652bb21f3f0ae483275d7d216a9051b854dd614195d98620829c42ce20ca90bfb8303dcf51b9d9c8ecac76513b28b59054782cdd83b189d98b8b87d5d83b1b1d98bd8855dd83b191d98b4b87cdd16b2160ee0eceb3643f9aced905c78763c3f1e090f064ba34639db3080104e48574df9b2d2d90fd8821c5d452277d06258592c2eba16f30ef982aec2cb60a3b0a99854f42ae632a4e96ce0a6450ca16f3062d874f42eba2564fe6cc32442fae0c370f1ba3464172dacd98f0aabd65c9b20b8f0fc78243c192ed8d8f26cea36516b20c91061b878dc172ed8d9b4b7bdd65d1b3d85922346a36610021f1705fb87fdc16021eb775149a5bc18961e4b7bac85bcc17e608610b7585facf979af598beb827dd16b21d8efbacc572576b20b8f0fc78343c121e1e8f2c5e9665dcab1bb59f5ac878dc3fee8b58f5acfa56516b20bf766ac62d67053216f3062d820ec3a7afd5912b29eabcd4de74bcfeacc574c17a6a62944cc82f6c790674bce6acc7adcb17a59970ae4856dc11eee559994aa95670ab21531135761566180215c90498854c5bcb209a8f4acc30042b920c370fcb82e5c3dae15d12c5e9665c3d6209310a98826a412aade59d72c82d646262db18d72cf2a85a8b278dac72cc30042b9215d3538c82f4db932d999064885c5c2d2e15570fab85f5c186e1e370fcb82e5c2b2e1ed70f0a9a5bcb17a15d16c2c911a4b32e1eb10498854c42c8209a905ac82555954216056a2cc21143f0a09790bc39e9242af608f304138acbbb0b30c7b04bd85dec14f6157b0fbd8579c142e176742cc64166180215c90f9fbbe642f0216a9051b854dc8912b0a0f7ccc30042e7ad7990b4c87a642c5ed218ebccc774de7320cb30bbf857bc3c3e0c9d0ae8ba08417e21ff16428b014412621eb0f9ccc3275473209ff0b77abfa4183da399c1cc87bbd75818399860085cf43ba6d6a10511875fc143e15d11931ba084180e0bf10ff8829ec18f628f9765861666515a0c9d15026e6663d3a2a6cecccfba6410c217af0588b9c651333080104e4afa6410e20c2975148fb1c17ba0c4b0b7982e6b7d339629414c9f15c6a45ee998bd78775c2dee1ddf0f9f87f3c3c2afa99047f833fc15de16ff34b77ea6611fe0cff0577825fc2dfe1fef2ccb962f4193ac23115b68a2b413860967152899ebb05330af304a59d2f52c51dc99840082724167a175d165282c8c3a7a0c5b052d8596c2de609f30ef982bcc15560bab0aad8342c139615ab0f0d854ec17760beb0ede8c1343f660a83064185a0c3c9a0c4d78148cd242bea09130ba882f24761a09810ae28248410c9e71985888263b4e33bee90fe6a2fa58c329319618c76c6618023dcd14568270c178617673b3787dec2e726b28c98cc555c14eea619044770c67b2320c910b4b87d5c2fae0c370f1b82e5c2b2e8d198f0a962f4d2de0c9d3a8c9665d4a330a63041e8327456daf61961187646752320ab7530c8783b52330af70531820f54c320b8f0ec782a3c192e1f8f0487832742c1e1e152c5e9d46456da696f61189665dec33bc51145685eb412ce0a7b055369867d3d215d2e30cc30042e7a0915580c85a643d3209970567858bc189e0d190588b486612f20c9d0ec387e1c14f60b7b06838781d0591dc198600827dc17ee1ff70adb87adcaaae28832ccb8a2b413860bc304b385d9c14f61f7b047d8221c3b0e0aa70bbd9295c51f2766ed80cfbfa416ae0cdf041f878fc16de1eaf0ef7affa63d3a0d190588abfa3dfd31f3f5bf46bfa7cca228ad47288e9447b99b7e9d93485725b7d216a9051b854dc3b2ed0a10f4ea4283b7d30c9d0bd7bafa619fe08ff0b7faeb0317d30c010ae482104188217b10538859c42e2e17f70607826dc3b6e16b70f0ab67a416220d1904648301c3c0e0a7b05bd8259c3f0e28ad122485d646419d9e98ae982cddd3d391e93a5e857ccd4de1df32fc887aec715191e9859e9eabd2c525f910541999441295bee98ae9b09a525d2083b061d828ec2c7616f304f9877cc17e60af304a582aec139615ab0a9d8592c17d61e5b0a999865c3a7a153d0eeeae5a3a5d30b11059b64ba610020b3d0ae9b2da4538e15333a7082aec2d761ebb0add8258c2de609f30ef987fcc15060a0b062587b2c135608eb0af58316c2f5615f30b5582d2c2bae0c4d0f269865c3a7a153d04309cef416821e6d0b36878942dee1ddf7bb4ba8a4bf2e098efbb4c200418920915068c85b843e7e0b010490827142f4aeb690eebaada3d6d3e02906276ada611fec068e5b4e4da42de60c5b0b6dae8a42a799369859e82bcc1296155b0bdd876f4174617735d14877743db609db04f9877cc14961deb052d8572c3b561d3b0e9e9865d72d315d764b485bdc3f9e1dd77734725a613920a770f57854a4bf2e1e1505ae85ea4111e1613064e8346416221e254e907b9a63e7e08ff057b827242a525f9705ae85ea42c261e25067f8327554d21f8f0b378245564d2f7c0d534c263c122ab2697d6085ebb64d30b110bd7749a610020981060682a341899c2698ae9ae1a5e8d2096304519d3843db61e7304f98296c2a79)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf30ff987f2c3a5609ab049587aac2fe6d4b0da62d52443addd4c58aad82d6c3eb616f30ef987fcc19161d4b0bf998a43318b621767888db63518b08010534aea243e91f0c5b1c885dbb618b17a3051c85613218b1f99069187fe3418b0c15291470316106a0c1905a47fd162be66296dfa2c28e42f46384944c47bd162bba1e3cd7a2c2d142f5dcf45a17085cf31e8b17ad45487dd1618f6097b053d855ec180e17071d4e8c98b0e8be3450fdf856b53a8a0a1d3a8c7ad173c521dd2d5a2cea74b352170710988a2b3668b306314568f415a861e345f0a2a0d15868b15ad0fdf60d163f7efd45858ea75137a8b0a1d3484a751745f21e430aa185d0c7efa155b0ead82d6c3eb616f304f9877cc3fe60c8b0e95855ac2bd61e9b062d820ec3dd6179b0ea587aec2fe6fe04f0a2fd9155c8a1fbf0ad6a8be4143a098f14568346460c5ae458fdf856b5388aa2f8fb22c790c3f7e15ad0aa185d0c7efa155b0ead82d6c3eb616f304f9877cc3fe60c8b0e95855ac2bd61e9b062d820ec3dd6179b0ea587aec2fe6fe054e22c287593f1ec458fc6b11143d5a09ad43c4a9113688b0835045a832142ff1e445850e88213488b1f114182711163f86b1055182a8114143a1f117e827a1162e7a1d870fc3829ec16f609670bf385df411266ec2d022eec150e0acf8577c27fe16102e17e70b5985c4cdd85ef8584c782245e861cf85862487b15590a089d79c2874f42a7a1f5d0baeb7304166215d3365ab78043e465c7f2f3c8f9943ac5f3858400827242ba60c5b052d8596c3cb6f4610b79827cc3be60bf3057985c2c12960ccb040d8556c157617bb06858762c3c360bbb0b25858ed3d0a09815942854cc8ede9481040082724106a15290b6a8342415d21e2104188fb1c2dca43f0cf42c200413920b3d0ae9b2a142a66476f2c279b2d42a5293050ede823f415fa0bcd0a969495c2e8267df0fa472a162eba0b2305e688933650b0835059e85d7416465e790ede82bf419fa3f650596bdd2410aa1750d642d9d442aba235d062d8296de8c216f304f98252c10360d1b0aad82aec2f760d0b0f0d87c6c1776d085047885fd46b31d08584e482cf42ba6cf050a9991dbcb09e15294982876f411fa0afd556473c16106a0b3d0591979e43b7aefa9057e821543f2a3dbcc382f6c15f60b169d7e826ec16133a8cc8ed82c5a748f719b05f228ba323d60b0c070f03829ec16f60c7b04b387e1c5a799305841a85b54fe91a305c1829d15c5d398305844ebf203fa0b1ec53a2bad413ba0b16270a93829ec16f608170bf38cdc5aa61b505860085cf5b8623e3d7c8285de41a1a500efc82c30042e7adc311f1e87de42ef2752704c687e847df1b105841a85fa418321f1104c79a4243d8a647cff02c2724106a82050ff4820641832f4056102ba8142a5217b10f8b87cdc14ee09f705fb87fdc3a6e1e150588bd0c3d40b0c910b8b85a5c2aae17d7061b878dc6b9a089728b4bd0c3840bcc0504e4608163a7a153d620282d743aba29c70eeea5013980b1f570abb854a3e80b09c90acb82adc2a5194058aeb8272415ee1528e202c2004139215d344fcb401415221e910be48337507521db30402a6be3a00b09c90ae4820d42ba6d3f905e4831a411ba48790434ad004538e3235064e82dcc116a0b6559fcab7e43d520b570f3b82b3c19be1e3f0f578277c111e7de90f62834654061b3f9a1de822c3a7f315d3066e82f4c13920bdd0614ad00496de0b65064e8777d5bf31f3f0b7f87f3c19fe08ff7cfcb27e42d6ed2e93c649eac45c19f9f98ecb8325c1a321ec50588a42845201c9f9ce988263b13f3080104e487d742eba5f9114e38758c3bba0c2d0f91a6be42a5217b10f8b87cdc14ee157704fb82fdc3fee0b010f5b82adc3d1a0ac50f0a8293410c2c230cd7cc32442e2e16970aab87d5c2fae0c370f1b8565d50020b96d17cc20d5d6720b65059a85cd4146a09350aeb82bdc167aa1b947bc85e743fae15f7051785f7c157e1eff0eff8fb84dd2e0c5b0b2d8796c2de61df305f982bcc17d6163b2e2b82d8c3f5e0a830bd187935dd42081f04308563c118a9bd8c7bcf49e410c215df0400820d4167a15d35ec8a69e5f66223b9174c90ef43a7a153d78bc85d8c16c664514c348f1a43b6615732fc882a0c2d06fba90a9983134157616bb0f5d82d042de609f30ef9826043f5608eb0bd585aac124273bd7be4af3042eca89790f9fabea312f3eb690b077c5e613920b3d041d830ec147667510b79827cc3be6170b0f1587cac2ab65d2f0595833ac17d61dbd39deb49a4189a1583581482a0c19f20b850474bf14334f387a93228ac304107632650a9e85bcd8e71d279fc3cbf1e50f52b0c10e9eb72e42a79fc7984e482cf42ba61fc90b14820cc2c66f0790bb182d8dbf72d7b9294a85bcc2bd60c5b15417e1e6139215d35ddc87f242c5208330b19b01e5e0f3083b0b1d85bcc17e60b9b0f2d8a3c380f30b3d05b18e605af72dfb98a9e8316c2cb616f30ef98556c17d67a310ede75ee6690616f30af587a6c18b61d3d2b1183373777315d311dc9f5445d321d3d0a9eb8ee42ec658230ed99210c9c2de3b9840082cf42ba6083b061d828eccea216f304f9877cc2e161e2b0f958556cba5e0b2b067582fac3b7ad2690f268253415061583054685b0411820c0505fc876cc19f2599f061882e13437309c9059e8574c3e7aacb93b7e8fb843a7a153d455c8348d16721763044a820ec18760a3b30a885bcc13e61df32e978342c16560beb7f9c82533157309c9059e8574db97216290b199d9e42ec609fd04a68b20c2bd5dcb9d460b1ce42de64ad2d65cfbce41a461763041d830ec1476163b0b79827cc3be60bf3057985bac1a160b2b05f58796c877a3ee10e9e854f42bbe09c9059e974bcd77a0c4d7f9cc2ff417ea0c05043487d43de738739041d858ec2de60bf30f2d8fb843a7a153d0aefb1ce6ba5e87a8c39ccd595b671fb398fb282b95f711db398fbf8577d0f51eb39852987dfc2bbefd38c59cc2cf41a4617631928828ec17fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7f7e4a67a5611fe8e957e4a87f0c18dd8e95848ab2a543e7e0c010ae4aaa5414e216710bfb85adc3eee0d1905cea63041191aa95867fbf253952b173d0ee9875f43dc60c0f0b37879fc173a3d34e14ac7e341586a2f8fe4af68542e7ed494ee4ac5724175a0a0d056685f34cfda08ad0b3487823a92bd8950fc6a8be43c86b40105618783c3d3a9d30ec4ac20d55e8ab749544ae7c55212a1daf4eb285a3cd2129c50c84af9b9416ca1fb5043a856d4142a09150ff2a9f933e2b08614c8a876bdae2abd91064e98c9c3c1dd715859e85cf43ba61e435c8a9eabc3b461703177a87df44cfa0c7b0b3d825ec2ef60a7b0f3d855ec3ef615e7058b8285c2ece33710bbe9d15c16ca0ab50ff282abc113a1f93046985c4c2d661f730aee854f4941e3ec6dc8ac783c929262e0cc8ad885c7e929d650ea187d0c3c86155b05ad9b3242de61df30e95855ac18b61d4b049587aec3a7a69094024a3104db720b65050a824543fca4b6f058785c3cbf22ae8911ea768561772e215550a7a8563f1a9d44d50ac7855242a1fc34f628ba742d3a3d04c90ac5cfd0e89e215841a825142a8a1d45059a87855d1b29ec5440ab9055d67215430f218798d68022865620a7905611deb0150bf771057f02a0d1979cc7e056121e0d0f0f479665c452a696f500a8ca53102b176f05f7ac056b17a696f480ad665dc02befe5500ae95642b91c015d5a2a0057d5421e9d1831acd14515a7096f7f2c298c107a1db10f588ca5415a217ad1b3ab6c63cfcb9ec504e769f96131e09c9041a8574d27ca9de50fce8217417ae1ef7045f857fc3f5e0b457f6264f96106a0957063b85d7c187e16af05a2be2946c999de5857f8575d6bc9ade5841a856541732d06505fc6d796106aaf450598820055dca1e81055b82eddd4521fb70b4e8312c1496164b0b79827cc3be61e2b0aad82aec16560b6b57448fd243d6eddc1047b826b52991aee58bd785cfd3aca09ad0b4eb5b97b5121e43748079b963efe17af6372c20d4168a0aff041aaba9516ca17cf46728306565caa2650f876cb968612e2e561328225bc5cb173f5e72b53947b5291815fc46f39759caf4410f5baf48411edace58487b77043d1d8ce5e0d28577c15ee94e4ea72f09943a6d94e58aeb85cfc139215d34db2831253acaf5015140af644123a0a1d0b79877cc3c861d430fa1855ac11d6161b0f4d8316c3a960c1b0bed87aecb09e15295db29d6ed14a20bcd7b00824f48ede15330591b2a146cf9bb65d5b290245be219b65b484b0994131dab65cc62b53147e918b658be7820d5834ad265062483065daca0957063b85d7c6c9a2cc97a80675974662bd90f6b2c2bdc2bae09c9041a85cfc51d2e1a56832bd4054502bd910b79877cc3c86a3310ea187d0c7e92090b0ac58312c3f960c6b0ab587a6c1076088b0b65824ac3d76087b048e8756c3eb6584f04f987fcc2a520bcb0b9d85fcd50ca2bd95532822d514a20cd550c0833e59149aa65841a87e549b7229c70eee824f3a4cb15df5e328323d44cb0b9d6132ccb3d34618265bf888ea746345bc65f0d2aa695a0caf4650e9b9c525674aeba4fa32e1194d212a465044bace9418ada4659ed4bfa9536098465841a856541732c8653484b8194131da8659b6c8806390cb080104e482a443d220bf8e832c74ad134a0b2af032f7695360a1e431fa48556c16b6175b0b79877cc17e61d2b0ab5824ac3d761eab574485715c06232e30ab88778c639a1ec90f3a99ca3d74b080104e4820d43f620c717e646ce96d7527b2312208259c3ace0a7b0abd8301c2e0e5ba8eed2c2004139208350bf4874d47b521fb10638b80c4176e4ca93d918910412ce1d67053d855ec180e17076f526a696135615ab44d2c5bcc13e6155b055d830ec76d1e1a58ea5b86047351c1a5841a82795dd11fea58f21a4294131ddea58e9b82edce292a0c4d752c7ab4135a1dad0aeba12936d4b08350ae9aaa942ab61d5b05ad85bcc13e61df30e95822ac3d76cec4d552c20d42ba63f497652830d415aadca50b918348c2a6629c70b5d8efc56189dca584028f1451249eca5859eafd143b7a90c50e9582cac2de609f3055d875ac1876ab24c252e0295a149f8a58ab582dac2de61df30aad8fd25fe89c8a58b919a524100a17990fa874297414a097ec852c2e741a32e230d052c2675ba0a2498c052c790c488209670ab38759c2ece0a7b0f3d855ec3ef609fb0af382c5c2e0e0a170bbd8cdc42f9e81c50b9f8577c15ee9324d592c20d4167a15d3045aafd143f2a9988c992c263c106a0c1904f2ac095c24a091d18b4b34951a4a99c54d6273497958a0aeec692c2724106a159505cca4b15b662c8b1066a82b55e24a89250b91937e416e20949353e854a3124bc3890ab17c4961476c7910ef987d846f25e125841a8574dfe8a1df305858752c1196092b0b95832ac2cd60b6b051d87aede04aea255ad8856541732c8b1056a854cc2e46b4450ab17a896100209c9041a8574c11f2f425045a8335415aa15290a9982dc411baa8c505348792c11a20bf30fb087d050411f42584e4820d42ba60b950eca854cc2a5225e50eee875a5dc62d2b10678aaec5818a87b115ec7c09662d2d9c4d812cc5a5958afbc5050ea6b14153e0aef4ce282a4ddf8a7c0535a17bf1613920835469885d5410721f950bcab3625131215290b7982c259961fbc5ffa2877cc3a960b6b0b2d828ec3d760aef7ce2b6714106ab5b141e2822d416aa8dc4c1e2c2724106a15d30fca85e542a6615290eeeb14c31b8b09c9041a8574c19aa0ad50a94854cc11baef4570c47e7162cbea9c56ce2c25fd338be5d1066287fbb538b09c9041a8574d6b628d310baa87e542f2a2ed94f18707165a520b6ac0e2c2e74daf9fec5c562878f442923f48cf62c78543f8608ff7d8273b164bca9f510a997db16112e158f0f87bab132d8b1dd30ec387e1c436ae845053d82dec3b26ff84cd62c26b412fdeac586478283dd889cac598b4af143158b0835060cbfd1444921e3cc962c556c16b6175b0fad85bcc3be6) (ReplayFast.packedGroup 6 0x36f904db9c7743c2adc311f1e8ba439beb0cff52fa85b5c3cfe0c7f475087855c829a5f5c2fa823fd93e985f58b9e8774c3dc615370f88878543f863d34e4fac30042b920cff0f0a87f0dbdea9ec50ec885e5c42ea96c54b6a9b143bdeb0cff722267bd62bae09c9041ab33d417720b450f9fbf3d565ea0c290e9b82795d4520c4b0b2585bcc3be60b9b0aad8596c14763f4976986cbd619fe9d6505298325c3f1e0b370ec7aa253f9eb0cff046b825dc3aee0cbf0adfbf25399eb0cff427a855d411ae09770ebb832fc2b7eda1504d7613d619feb0f5436a85ec43e2e15770ffb82adc2eeef0f58f88a7b1361eb1f3f7bba8775c19fe8f754fba85ec413ee1ff70f0ab11133eebc6d5768887c442deebed4c7bac2addcca9f7758b6b85ddd76a9d7758fc6badd32eeb0835060c87cd4112e0a8f050787c3c2b1e160f5a9a7add71aeaad754ebaa0dd59aea1e0f04d78213c156e15970b57a4d5306eb0b190b4b8333c3d9eb674cebac5cfc2f9ec294d6bac2c74131dcd7585dca55d31aeb082f045f997a5fe6a158ecabac7b1574ea15df0400820d419fe8e75064082a04192217170fab85f5c3c6e9955750a878543c8615450ea287e5c172e58bd34b7ab9d410c2efb4d73ac33fca292e014c73ac5f3c2e7eb675841aa6555d42a15430ba182cd50daa73490e9b6e9d6106a0cff050e82c74192e1f8f05478283c191e1f0f059b8763c3c2a60bd43a29d4642a8a1d4506878243cb17a5997500a8ca554a31b475c63087e342b5ab07577da82c642d2e1f37066787b3c145e0b2f0627a1b5416220b1d0b076c1d61a2a1557053b8233c11be17df0b1f87abd0daa0b11058e8223bdf6beeb50ef0828441622a3b573da876fc17fecdb4f3daeaed42aea1f570abb85b3c3ebe0abf054782c759aa9abb5e6da85e742fae09f7061782f7c197ef9b50ec768ed619221f170f4b8755c11ae1fd7049b8325c163a86d4e6daf46d5736a17b10b8b822dc2cee1d770afb8203c166ef9b5858eb5553736b0c010b20831ec2ef60a7b0fbd8579c2ece0c9d4f5a746d63ec61e370ffb874bc147e15bf0eff87e3c163a9554cf5ac33fda981eeb58ee9833fc2b5e09af0427859bc156e15970fd7822bc3e5e1d97053785adc10de16af6a4a82874163a1e0f048a834653a6215e13dd49212c18f6167b04bd829ec3cf6157b0be38579c3c2e0b470b838285c66e2d8b50fc982b4c2e2616b30bea8acbd9e89d8b58ae485cf419fe177d1f168224c3ffa15550639825d43dba2550d05ac33fd6871c0b5d698bf513016b98c117067fcd6163a9954df9ac58758529df358ef9a8a033e6b0a930f047bcd613520bf1367373cd6db72e6e4c79ac29ec2af61f270b9393ceb2e6b0a0d05d6b7254159a16dd0f0499fb3766b083b061d85bcc13e60aab055d856ac2a767c78d99ac28757a6a0c8f058e824fc3c2a2b6d174ea7b137a6b1615569a824fc11229ec4d69ae70c4515ab99955a28c18b6a6b08350bf4830642e6a173f7c9a714d63d8a8014c29ae08d4127df935fe1a82ee411fe1ddf471a854dc3fee0c0f0fc78f6a412961d4b0b79877cc3f96083b0af982d6c7e92bf890bb1bce0463aec234c71ac2bdc7b52094b0ea5b86942de61df30fe5820ec2be60b5b1fa4afe242ec6f38104308c75c19fe1dd70b7bb08d42d1e43095672708d6d212f440c11ac5c458dc9fc35f21a85ec43e2e0a7704fb82fdc3fee0ab70e9b858541622ec4570a2790d67b52094b0ea582d2c2de61df30ff9820ec16b615bb0eefa3f54106e1df704ff85ffc3b1e086f0f6282c442c2a9ec5063f8fdf57f12f0c11cd4bce631fabf9d55aea9e724180215c90529824542dfeb3d50538859c42fee16b70fbb823243f861ec505ce9d1f367abe3d5051bb5b542dade3d5f6eaafe243c86ddd5067fbec15cdc9ddd5853fa1d143b5dedd5867fa3754173abd44c6eafd1053d8ac1d4daeac325c166e1f8f05c78783c2d1e1e157b627e7563f1aea151fbe828757f12098f048a85bdda3aa1d977a207475616221dd7067f85bfdc689c1d5c3a2bd10303ab0ac367889715b7dab1e43476a85afc137e0bbf3c07854fb1dabbb55067fadb562dfe9ec4eb6ac2e75f3f196d585628a853cdab1f770a9fae5538dab0a8f74aa61b56180208350b9e825142a8a1d4505a2a33542d321e9904cc8265c196e0acf0b178253c189e164f6914b335456ea0b1149aa8583b99ab1e1504bc6335782aae3555c6a85afc137e0bbf0ad782a3d26aa440f0a9f6e3562b921dd30eebb9d54192a1e950f3b820fc3c7e1eaf044782dbc3bde93550b6f8785418021fc31baa9b5bc7b9a09310ec3829ec18f6164105ac8cbc3ceabe65574aaa4d5576aa1e156daa6ed563eeeb954edaac5cf43ba61fc359aa87b8c181e169d1e9a6cd562dee0cff4f6264d5768029954f1aac2185e2aacd556aaa8765c192e1f113d5785b5c3cc69954e6aac56bc151e3085226ba6553aaabe6554aaafa554f55e1e634caa8dbe43e22b955853f879fdbd2999558fc6a8be3d2ab1f8f059b82e3c3b1eda14f8aac7abc111e1f113d5785b7c3cc6a2f8e0aac3125bf2a1f8d517c8550c3c861e63048a8a19560aa1f3f532aa34841622e6558b37b91534cab0c010ae48774d58aa9455064a87a543cee083f059487abc16de1def1baa8277c4faa229523248c79412621d8714ba829ec16b2292cd62ac5cf43ba61ee30607859bc3d3a3d34ca2ae1155c8ab0c6f0b5b821bda92984558600857241a32f3990538859c4195217f70f4e9d1f41191b055860087e04146e15370ecb8215c2f2e0b111a5ab4283bf2b0c013ce4b5e543f0215370b6b8765c1a32bc28ebcac2455a72aab956dcabfa542cde1e7f0fe1b2a53b72b16bf0ad7ace542a7dab958ae4832a42d6e1f7759cac7f0d1d29d3958f3b8337c3c7e0c010ae485cf43ba60a63048abfa54192a1e95041f87ccc2dbe1eaf05b7877bc173a1fc3068caf4847b9a375536b7bac143d921d8705c3824c414f61e7b11ba831ec3dce0bbd0b208268c5cd1fe95cf4a829fdbd2b))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16ff6d366e9b7b05aea14ed36c346411feca6cf536c20d43e6af3cce536eef35a4da17af067fbef33a4db0835059e833fc17720b4544d687fa410321d350b9a9f1a5c8da15bd0bab85d7c117e85350ad6ad4d3c8db0801059e87dfd10da1f19044c82a5c2e6e1f4f043c8a5fc7b51886d8aebb0d14139215d3067fbe4d43e2a0895063b820cc15beeb396126828753a62dcc9068faeeb5698a0b9918548c94419c20d230b3c883bd7359bbad8f6fb0ce506721d6f5cd6827cc1056ddad7ba28c98c180e1607053d855ec1a0e1dfb0f53b98b3bb5b0cff04309eea414f245bb063d87f64173e0a7b062992df4852e0ce70af3826d53359b9ad8a9d8584c4dc599ad8ae4833fd2a621d89779a626b6106abead05eb820bc117e087f6016856b4146a09357d9c6fab6106a0cff0be7b2ab43eca0ae55356a14d42e3e1f9f0ad6a7a253ae9a6adfd568577d085a1fbefd56c33fc15ae1657062b856b53d12c294e556c20041392173d0ee9833fd565a0a81054885a443d2209910f1485f2414520ad759a6ba0b4f8d215ad614a8218418227ba9050e831ec2cf6097b0bbda74c5b9920a7b0f3d855ec3ef60c5706038221c2c8e17c70af38785c3f4e170705238285c2eceacc919b882e5d416a1ed758649849414e616b30b898555415a60b830bbeb62d43ffa0a032b3c6acb63f7e0801041a82cf419fe15ad0561a75d4143a161d5216875d42eea09770baf82404117a16bd6e6485c7ca5c2f74573288c98c180e0a070b03829ec3cf6157b068385d1c138e0817048b877ec3d4e1dc519b8bf0b43a7e28934316b98b42ede1f231cc085654e5220c3b045a82d4413e6bb350ec587bc3cc5b0a63041e85b151e89862d8ae9833fc2ad6176b0fb585bcc17e61ff3055d858ec12b615330bb182d8c73021623656485dbbf85b0835786282e65aba216b506629ce0c17de1f9f0baa820e594a2c1c5043c690b7085a0c772e4b610b7669a0861057b9515bb05b0a1d6026660b7799a1faef416c5b14198a0b975b5287e5be05b0875048c85865ae9a16114784680b62b5ad774e016c27242ba61f9d042e87bdc105e08bf0effaef3410fe15ad049e997a46e2e99550fd7828741622c04cfde6c2c458a69bbcd8b88b5d33b79b08ad067682bb413a29f34e5e6c5c44122ad04cf9e6c20d4128a15450ea282d143f9e0c010ae4b2734188217b10f9485c5c116e16770ebb8303c2d6ec5cd0f88878542d3ac04ce2e6c7ddc2b5aeb75436a831242c2a0b11050eb1a33939b15df0be785cfc180215c9796687e04192215910ec885aa43e2e15370ecb8215c2f2e1e155d66af0a43e220d19064b833fc14a6d28d0fe187ab4c7edbacd867f85b5c2b5aeb75436a83124143af9f8f966ed3343eae17d70f1b8565c3f2e0b975e6687855b999bccd867fbc3d3b99b0cff056b856b59aea58bd34b782c452029b4cdca668218568e994cd867f8294d919a1e15048a99eb43e5e15af7e06826b42b5ace60e466c5bfc3e7e0cff5fa6827dc10dea78d4f62a2e34143a15ad436a6fd3619fed74d53a682adc2eee1eb734b7b70642b5acd74eba6c33fc3f1a9ec5737269d37d69a1daf0ad6aae35a51a0a1d66c6b7633d69b0cff53c6b9054143a15ad55c66cd36106a0b45064ebf533c69b9d750b6b82b5c2eeee6d4fea6c200413920cff55268324415221e910aab87d5c2fae1e37056b856b5d6ea82657ba28298c107a0cff068cb732464c60c5706038281c2c0eade5053d879ec2af60b9706838205c190e09170efd8209c3d4e16c55e288cdc42f5a15c90ee9833fc652a6ad375a28acbc13521d330bee857a440d9aa4d857b8777c11fe924d0fe6a09343f7d924dcd6287efd03aa824ce126c56b57e69824d841a856b4a8ae9d750426a9a25d6ea0ae50fb298d9be89b08350bd885c5c116e16770ebb85adc3eee0b450ad69515d816a9d750426becc503aa6aeb0572a9a23a09b1f8d0b7b833fc11fee6e4e026c57241772a78d0bd8822a42e2e08b70b3b857dc14a6978d694687b158d19978d84d6856b55fe9a78d8eef833fd3d8a8b8d0ad6b5dd43d8a08ff65c66ae370daa9d44e5c6c33fd80298b8d841a833fc18fee7e5043f82b7c127e1ec543a2855143a8ae414eec6c33fc3b2e086f4e988783b9b1b173d0ee9ada342dc61ee304f1832cc2a6e0c0f0fde82ccc3f1e166f0af78787d0bea5443482c87f3464c60c0705038581c14f61e7b0abd8341c19f60c8706138569c14ce1dfb0f539295ca0d1b68d8ae4833fd8d1ada8d0b54be7e38d1b15c9067f832a5016a16b6ed46c5ebc19fe9ec51456bca34f5f2e414f946f5dd41a32e650e946c20d41892fc0d05dc82d1413ca1ddf04e4b5dd42e7e9d655140bd4057b223f49050e824743be616f30f2187d6c3a960b6b060d8246c2cb61ebb0ac58312cb09e1ff30a9485fcc2ad22bd90598ba83543021eb30fe7857243ba61f3f4186aac35ae1a0c5d041b9597bae1b1fbf067fbec3413ae0bad5d86b9203f61b16f76d866ec363f6aa0a4ed86c33fd9e6a1fb54ec06ac362e7a1dd30b7187b8c196615370f3f85dfdae02933126ca60c362dfe0c010ae4833fdf21a0a7104b8832a43eee0cf705d682834adf60a150ff285eddd5020876fc86e64342dae0c7f20dc664362b921dd30531833fc17c216114b06831742cba1e5d041b855fc4cfa0a0d05d6831ec14f61f2704d385b9c115a1f2d19ba857442b45960d8eeb833fd9e6a267d2ffdbda0418f6097b14c4a3cd3d41b09c9041aa2944116af601049e877742ed261250aa482e55950a09f0fe06c33fd3fea940d0aba8235c3aee1ecf046f832fc2b7eeff504d7650363bbe8ff5050e85ebc3c2a1fcf4630820d5401a16d70f3f87ddc18fe153f6eea87b142a8a1d457bfa680362dee1dd7067fadb542dfe08ff5dfa67fd63bbed774f7faeccd5f9e9aff58ae4832a53bc18ff58fe7a7bd3efeb0c010b9eaefd5e7ea16990f4c826642c9eb22904a76efd61802173d067f87dd411ea153f0fe19d49be7eb15c90b9e833fd9bea0ca9060787ddc3b6e) (ReplayFast.packedGroup 3 0xb650fda856d4142a1fe56b7285ebb89db9775501685f3d41da0bd70f7b857dc117e1dff043f8fb842b1ebccd0b2db7cd43f5da0ed8aeb8294db6da9f6d04bb85d7d76d99f6d841aa1db418ee0a3f0f8782b7d799a16af7a80827942de6156b1b2661db615eed28d04c76edb7a51a0c8eedb6c5ec42e2e16770afbb4a34166d8b6d8600857241892c66d0bd8829c42ce20ca90b8b822dc2cee1d770afb8303dd4da0cff068cb85b43d5a09ad0ad6833dc3eee1711048a82e7411920c070f038241c14f60b7b0fbd8259c102e15270ff3b3143c2dbb5350529824556cda8e6d0fbbb39b41772e34d050ebd1339cdbba6d0b5b639b6173ac04d65e66d9b610c21711058887ddce36e16b6e336c294c122a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ad0ad6876b42f9e15d70fbf820d513da0c1904c7627b614a616f70fdf8577c2dfe173f067fa0bb44cfa1611063d825ec2ef60a7b0abd87dec2ff616270f938269c2bce1727050b85d9c48828aed19b8a6b1419fe169d36dc828552e698aed8ae48774c18ba165d0f2e855fc2d3a0a0d6de660bb6131e0af75e66823fc19fef02d484ab5d34143a) (ReplayFast.packedGroup 1 0xeef87f3c3bae1f3f057f820d516dae5ed05a287cd5d4daa02d0afb877fd305a087ef2f6f13b43d5a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 128, 145, 193, 206, 213, 215, 249] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 96 ||| pos 103 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 78 : Nat) ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 206 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 249).testBit k = false
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h78, h86, h97, h106, h113, h128, h145, h193, h206, h213, h215, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b64 b72 b96 b103 b106 b107 b124

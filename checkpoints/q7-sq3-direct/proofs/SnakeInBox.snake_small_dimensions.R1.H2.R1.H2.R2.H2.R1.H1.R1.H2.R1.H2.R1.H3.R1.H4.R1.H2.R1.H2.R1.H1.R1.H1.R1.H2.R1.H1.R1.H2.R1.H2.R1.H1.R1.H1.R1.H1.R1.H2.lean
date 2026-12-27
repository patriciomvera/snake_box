import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (leaf 108311090339971)) (.fork (leaf 90719709601923) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869320014209030)))) (.fork (.fork (leaf 79791760605869320014209028) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 110512261243017) (.fork (leaf 118482109776547054372307076) (leaf 14844279480323)))) (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 94018647187587) (.fork (leaf 1155085) (leaf 42334217674757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 95118293049477)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (leaf 25840603750407)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 96217938911367)))) (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423)))))) (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 101715094462601) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 6107127819))))) (.fork (.fork (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 33537051025421)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 88521223397517)))) (.fork (.fork (leaf 121506572230797) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)))) (.fork (.fork (leaf 122606352326811) (leaf 122606218076303)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 53330676293657)) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005875364007)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))) (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864))))) (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 33538124849165))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 61026049810471) (leaf 61027123585067)) (.fork (leaf 61026049810447) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)))))) (.fork (.fork (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 106114751766697)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 33538661720085)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 134702322573477))))) (.fork (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65424633258007)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 100617327796375) (.fork (leaf 135801968418967) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))) (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))))) (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))))) (.fork (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595131529)) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403999518663131274) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 51132458639373)))) (.fork (.fork (leaf 59929625468941) (leaf 100344827885064449117683724)) (.fork (leaf 130306960662733) (.fork (leaf 121510062301325) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 122609573945487)))) (.fork (.fork (leaf 113813078204559) (leaf 131405532684431)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (leaf 114912858317001)) (.fork (leaf 140244250521373594172883088) (.fork (leaf 102158438020456222074355730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045637) (leaf 51132995510293)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510330785941) (leaf 134704470319301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117112149942421) (leaf 134705007239381)) (.fork (leaf 121510599237781) (.fork (leaf 121510330671253) (leaf 134704470204565)))) (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804116164807)) (.fork (leaf 118211661586583) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (leaf 66526963769369) (leaf 103972048106303450790821912)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 138003542139035)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (leaf 53332555767885))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699579599)))))) (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699579551)) (.fork (leaf 140202699514015) (.fork (leaf 1843297) (leaf 53332690051161)))) (.fork (.fork (leaf 53332690051153) (leaf 53332690018385)) (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 135805324288227) (leaf 128108608643271))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))))) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489)))) (.fork (.fork (leaf 62129856913457) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))) (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 112434676557187077582389332)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672215)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323415)) (.fork (leaf 140204310323383) (.fork (leaf 140204310192311) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 66528440295513) (leaf 66527500640313))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 141303956283625)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851)))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 16846315707)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 141304224768221)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227337) (leaf 4260105))) (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4292877))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4243755)) (.fork (leaf 4292907) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227385)))))) (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))))) (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4276549) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4276551) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))))) (.fork (.fork (.fork (leaf 4309357) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4227445) (leaf 4243829))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4292991) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4473221) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4456839) (leaf 4505991)) (.fork (leaf 4456841) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4440499))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4407751)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4538837)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4522455)))))) (.fork (.fork (.fork (.fork (leaf 4538839) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4456935)) (.fork (leaf 4424169) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407799)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (leaf 4440571))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335435) (leaf 11274616843)))))) (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 1794187) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 9663832080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176)))) (.fork (.fork (leaf 113259361976336) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 1597459))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (.fork (leaf 13691412556) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (leaf 92369177608216)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 112160387203096)) (.fork (leaf 113259898847256) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13691543628) (.fork (leaf 13825761358) (leaf 745507))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))))) (.fork (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 112161460944936)))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))) (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 14698250284) (leaf 15771992108)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 109962840309806) (leaf 15772008494))) (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 112162266251316) (leaf 113261777895476)))) (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))) (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 113261912113206)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825957966) (leaf 1794107))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 1925179)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 13825065027) (leaf 745539)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1925187)))) (.fork (.fork (leaf 1925315) (leaf 1990723)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (leaf 14698479688)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 136352864600136) (leaf 113263388508236)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1990875)))) (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x768076303a580ed40edf291b94848a484859803b101d280eda0ecf075f90590a4a64c1c421601db80ee2d25d451b81da40ec00ede03b801d851dacd1f20faaa3b1d0ddaac818687077143b4947e4a4b0899fa4ab076003b81491076b43b59a10e1dc60caa076903b801d800ec2876e076b34920a488899f029151ee82a5228dc14ae51f1456f0ede239c0ec7a77c81d880eda0761476781d289df485b403b8a1d851d7f3d3608e40760290c93071a424076203b481dc50eda522342cc0e93924961db6476783afc0e94076e28fc947ce8f8c3b3c1d7e074a03b7147e4954eceda057b810e8a3e24ea60a948655029601dc0a424076203b7521183b6d1fc83b4840dc1dbc520c68ff3a4e83a503b3ca41051fb1d8f099f276d147fc9f26cf86421602d7c61fa0ebf579b0ede02de8ae2a7cd4154a7e9c3b781d9f3b820caa05230292130718f061db69d410bae96cd060ca0a1508703b8b434c1dbc076a03b801d809b38842c273b810050a948ede03b0b3d1d165c0b2f03b623b5da1ac51a045af816c85aea85810815a1844183c0e664733a1cd10e6a86ee06ef81bc41bcc070a038d039381cee073e074701c300e3a0749038181d100e32109928d781d919dc8c772676f91dc00c8623fd43b3227dc109e50ba076722a380cf0b938431484cd847f218a81dbc04dd28d081d99a1744f7507672e5610ca0233b043f0e57127cc3b7a69b52f0519fc0d0f034501a500d4406a506a781ac80d6c06c906db01b740dd006ec10fe94440a2d8cf8803b333e000c8609b628bba247c0a6c0aa6689e223f90cc48ede025f0b5d557742b210815a247927ea9512066b0e34c767411f90912b937023b234790d228cf7067f834fca1bc8a6e9939047e42a521d9109b4513f0244ae4dc08ec8d1e4348a33dc19fe0cf60368034fc134e84d4686f2255819ac514303b2a27bc1dbc2d756899240ad1ccc8e67439a24fd50ddc0ddf0378819741c4c0e3f074701d240e22074465e7040042ec225fc0981300e08fc88ff048fd13884d3a34fd19fe069124710662689ab1c688aac15290eca89ef047f215291dbc05751982240ad0c220c1e07332399d0e68873543770377c0de20de6039f03a380e3a0e5e038181d100e324edf23b931dc016bc891e484c815240c5208df119d81138c37d3194735c09a7426a212f8a1ba51040767225f8980c0aa642e2d0f9847f23b78a1ce4c060553343e5123e053403b32aee85642551e08fc85d8433121225a1da895e029a82ef9199e8bf602fe01738677c17610cc4853866b9019b89808b3360bb08662426002ef90bda2ccd4313027587218333e23cae70e0bb084ad265082ef9154c8bf60270062e876f018183a3a7db20a948ede055b015500a58052a052781da80ee00760076721d850ecccf47459781db11daed0a44216142e90c0c113c66d40747466081d920800b9f615a7a1a751a7c8d3f467b833f819fe0cf6035701ad80d223a18662f01198154c88e7422c013f8102e84c10a2308fe476f1398916be46fe439121bb80e020e17038801c541ccc102b1982026dc0ec8b95326d401d95227839ee5d0fa247c7258891e446f8113820e6cee813cd054a432a92ffd0c18042c15f2a2cbc1dae876c43b501dc00ec0505003b0a7c4da08284380376a37790de08ab702aa029380a52047803770377c0de20ece43b321c180e12070315a7a1a750d3c8d3e467b819f419fc06a00353037380d4806b61d1301d9109b44ff603b2a9d9469f2897e053f011204ebc10010b684bc165e892fe497740cfe0477211d9134e84d4437401064084a4bc8102f07614f89a10d8087006ed46ef21bc10de486ee06ef81bc41bcc06fd038301c280e340722038481c300e2c071d072f01c0c0e2207190a40075389ff484dd280c21ad919fc0d3e04d3a13510aea4ffc0256012b4a00c11041d9d047e42ba90cf5205c4ffc280303b39973c07656803a247c08bc50091ce32e185ce3c15290a7414268ef823fa11fc85d94237023d908bc091e42e813f5516bcc75f975d09f74f2504fc876f01d919fe884dc447f29d963be41758928a491225fc92ee8134e84be27f4227dd09f8a76502302873a7f309d955b1411f9092c048942a533f541d9ccfdb03b2a27bc151e044e09e3097e053f0269d154c869d4537ab3d82a521519c2e413d009ec09ee076301d801d9e076203b483a580e944fab421612e8d0ed40770075f93ef4749c4aa7076b33bc5456eff221dbc0af70faa27d55590206ed437701c889f644efc219ece8582a52295c0a5022b75657016d0867b375e0a94cc1c432a93e9914ae3b1e0ee0076a076f13e6d0f0a07b667ab331541dac8b5f02cc4e85a7cba3b7815ee4c559b414ba35d2713d5916bf3bb213dc4f8245af93e350fbc85989cf54f8642cc01d689838865543fd4f7504db4c5da77801d680eb207829d0f074a075fcf77823f32f0519fc0694262b932590a82054209904c8583b401dba7b14299c72eecc1702a113215186e4c5f46dba1b710dba8cf7033e833f819ec06a0035401a900d580d3e98ad3a4e076b31e0c59d0cef042be13a287436cef1474b028fc0a3aaed60ed00ede260e33154749c0ed66778a3b780edd1d8208e44f1644cf827b80a440768023f23b789de2076926b2ac3496184b33b489e22d7c0b640cfe067b818181b4e8694035b01b380dd02e370340812250d0011ec26bc13c8d0f520f5703d2a1e999dcc854a42950293c0f3cb0d71e7f076a03b801db81dac8e9603b0015291dbc4ee142950293c0eccb0d71d9d4ef103b413be916be0ec742a52295c1d8c0ede278521da85d8287be1dac8760074b03b789d10877003b7010050bb28ede0563815901f9e8c2757070ede21fc9f5483a54eea8250815480e980f27078b81e441e5c078c9db510379ddd076903b14e7a876793ba40e940762075fce8585b3876182eca1804267488b03ca03d3a0e7c0e8e276f8cbe8faccda0a39c478282eca32780c9a0bcf4e7347728250815440ed24ebf44cf81db80ed00ebf08b5234990d288cf7067f01a741b6e067e0369044f074e606305873210b031980e96260e21d853a4ec3f21d7e116a434a233f80da4076803b713a589d409db6275983a5a60e415290caa052c03b801d801d2c4ea442c48e9cd0c0c4ea6476f130b26d041fc88f043d9a1dbc474d187e33156745c15290e9a0ee603cc81e600f1a87944fa9130a914af30729bfac7830a9882d7c74e6116703b0afc1c9d18075061f9133a7f91478261f9060d19662cf083b84c5583c183f3e73ec3b180ed0076a074b01d800edc0ede03b84e7983f903f9c0fe339e60c1b03be9c1607699ce9054a4296016f4a36539c581de860d1d8f4ba3273721955d85c15290ee2ce5c273103d999aca079442961398d0c0c1d279a471d277719054a66d0228dc0a54052c0527cdd28216138a81eccce55199d8c24057141e360a9485d842eca33190c0c4e2d57752188c17dc134942f407d550dda8dde43782379d0ddc0ddf037881bd00e7c074903a201cd821320bcf5674a28dc0aa80a4f07af216d8193c065e463f819a90cf085cd05d7ab800c18c15290f1a9d9037e1054a55f2244f19aca0608060b018180da086d24ed6a33dc19fc06a3035a01b300d2806a203740749c74e830fd4fb6228dc0a54052c05278bc6c1e3e87904e430e89898e4267c9be64dfc260da1da49bfa4e02240a28ade1974492d0a48333b459b92da20e6d1e0e3a5c15290caa0a5726fa2309c98aa949c42dc126583b4c78282a5213d009ec055026ee2195414ae4de5262a81da41dacbfe258488ff203b0c10b00ed24dde5ff12b46c0c0c410f3ce90ed65640c339a60da10b00ed2077166ea82cdc96d72db2182e062c1775124b83b0a11f90cc4cdcd05bf4dc683aa81df00fb40fc607afa27b8994e4e8e1dbe074a25d183afc456e876926b2a2cbc0b70076c43b323b391dae8575056b86a110e4486ee0733040ac65ce07644533936a022784bc15cc8833f80d4406a59b4306d04369233dc19fc06a3035a01a880dd0e89a206e0ec744f703b7c99544d6f03b11362d09424d9566940791a0fd936499a4e1d320ed24d8d66c4845a961bee9ce0ec28ebf61f90ecf075fcd88a693877283a501da408fccd7766b2ac349667685b205af833f80c0c069403740b8dc0912ad755c6330b183b0a16f49a4a054a5dbdb85d83312331c0a8650360ec44cc72695a12849ac8875503be01f68274691436185394e66770ebf03a5011f90ed24cc926850c30961a4b33b467b833f80c0c394e43040305822788686068b034780d3a06b0035a0363c1b6e068a069781a880dd006ec02d901b451b4eae37033e81a0409128d37037101a0023d81eff05532e3180a8230dd44db4c9c832189f390802854a49faa194014ec04fc028522859083c40ba1d9e4d214793216f4323838e60a95054a430338e68e2d85200af35332499a04d0a268d21dc93b184ceb99df4d130e93934550e98cceb0ea5116a2659c21985338255c9a1c1d27268407618200211f910ee043c09c306a3666706a482a53338884328606089e21b410da48da6467b833f819fe06a3035a01a880dd00d561d13027d871a49620422a831b827b6047d455f1df68200211f9113e045177271e3952f7040ad1ccc8734437701bc40dfa07033c790400423f224f8153e116a444f8114471a407794f05297b820568e66439a21bb80de206fd0381ccad86aba1ab119ee067d0368037380db846020d28b0de22cf0551029101474147e4cb0265c132f0996887d043c8ac8147c7476380e988ea752fc875283b921de51dec9d8c4bf34cb243034c9883b0a16f610cc3c990f90b2050fa5077243bca76325fe42cb8165e4c60990d06b4435b233dc19fc06d0089e4bc182d912f0519fc069403744c06861b87645138e84ac08810761562a876682ec22a99219686b4435aa1ad91adc84c0067b819f419fc0cff036801a901a7c06de98114c6298f306624667a37390dd08cf7067f01a740d460db703690e94c98ef317e0fea8b76983f0662454b815040a840ccf4c1a237391b9e84c0067b819f40d3a068906a701349134e84de1c624bfe82d90369d72950fe216ec41b02359470120573a4d0c5d0a7f74310a6704ab84f55154c84e166031cb7829b39488533b98382a52295c184e076e2616215299856855d02af0156009f005b81674906c0984e0ad708d621615080285d94a8302bbc0af01bef45e7a20990e7c8e7e4320825bc0ddc0ddf04d7a385c1c1c0e6f04cf217d5419e8b1f02c712c582dc432382dc41b183a603cb80f23307a198c870d470f24c9585f886ee06f301932162506c1867c3c981e2f1ce20edc047e433132db816fd30260da086d246d32369d19ee0cfe067f81a040d3a06a306ab81a881aac068073070ecf980f3a53177d4c020ee3047e5d39066285fb0c4e91088bbe876f81da40ec4074a97f50625026004ed82a5214a4ee643afe5f7417610dba8cfe069f01b9009a889a7465ba32d917bc05fc2def4b8025e0216d00a484ba31d85b2514165e4bd11d8612f711d8ecbc1467f01b740dd0123865e411ec823f212251d8ecbc1467f01b740dd04bc808f6011d92388e4de1a3c86904349233dc19fc06810368037380dbb2f0a19ec8680467b81a041b8c0da78e2b06e68e2b067e59054bad25dea2cde5b5d2ed10b6c47833a9f069d469fa33dc19fe06d006e7478ba5d912e8dd85c2cb80b30076003b54ba0830184cd85af82d980b62076003b512e91165e4ba31d863b91a5d1227b8763d2e15165c0ed665ce8ed79ca9ba43856b823f90a94876143b631bf583da87224391a2adc0aa80aaf03770377c970806ed038083838691c88bf023d2235c123c844237933b0c76f50dff46f301c905c72160e0942055208b532d991a4c8694434aa2d7c175c0cf7067f01a041b6e06d20375129940ed430fc0ec3099f03b04b639ef2327a8597927607bc8e15670aac8d8854f055102a9125148b552a9109e804f5027b015480aa04b29459702cbc0b30076a076f01dc00ec88765476b23b5d0ed88ad725a492d2920c48e66437701c8a37dd28e6197c10050a948554055791bed0e4487234392a1bb81bbe06f40376839981c4e0e1f083112cd8104c844d966105d9425a0110c135c89cf44c79b988200a1765104cb1fa44c7018a027fa26ba1dbe076a256022bdc96248b5f217e92c590a94cb1a43b8a3b780ec28770237e30c482a523dfc0f804aa60f1d054a43e181f10954c3c7a0ee28769081b81d281d7e054a658403b780ec28770947d0ecf257d81d88166e3de44303127641dbc077003b223b5d0ed8c1c38df7054a45578149895ec077095c7040042ec21298129e0405040783cf945944ae5467b81a081a3c06cc043302ebd47d22e0757cd0d260357151f8200a1765166e3de44303040ed93b21dad42e683b780ec88765476ba1db10b3246fb42ba81c890e46872543770377c0de806ed0394039981c4e0e1f1e6d026b9131e098e05e7a2099187c6b4e8fb24abb43b8a2d981f9d2a9e1d9e0771420021761954e856102b103f39591c057d435ea35f91afe8cf7067f033fc0db20dce03728f51065b41d8a40acef6414ad08da90b88af7076f81dc5206e4a88254912a500e94040042a523b3c950c881603c412a4239c41d381dcf2a1a1d5e0eff950d0a37052b014a00ee487794250816d08a66f3021d6e0f0e0767929910942055108b5234990d288695467b833f80d020db7036901ba894e68b2e05d7127980ec5251694ce0769076f01d88928a8b5f03b501d850a948a562510b294639c41da40ec4103b658749b5251da1d880ed24a5c24f382cdc9425287a0a948b5f02da01da8949e0ede252891ce114ac079642cc879583fc216643fb4ee450c0c07614200a15290bb28cc6452b03b7885e28634031a81fe10aea478a20f6927c42c2c295816ee3bd9846d0b3703b14a29a0e1816110aec0aee084584a3509b28c3e038730d391bbe0443037b0393c164c85a2107d4a0a03b49284866764a1e45af81da80ec2854a452b127ee508c10010bb08662593d2c5c0754a91f70eaea2a5c0a9c0a3e1d648bafa0e84a10876f432e82a521da81dbc077003b0a295a1975275893cc49e745af81da87722860603b0a152914ac49fb2179a3fbd0aea41ed0b0d040142eca33190c68063503fc307b40aea478a02c1a2b7856b688264377011b40dfa05ae4b0023979281c520293b2e1560a94856007eb81fb40fd08f26452b02ddc83da30cf51df305600946e97a0ed2103b489ac2a782da014900b8c49cf430301da491b0c2ea08fc85d85d32aea14176c05dc24dd02ebd315e9891067b849251a3c0dbe06e30126809300cb74553211d50a0018fa1b3cafdd067f91ec80dbc317e165c0b2f03b483b789358076202a5322f514ac1d860b68052403b1011f90cc4c794246e12448928a4965447f925b481d0c977454b024bc0a820a7f0336019b4874e8cfe068781a941b6c06dd03741261d0da086d1467b819f41b8c3911437101969181c325e0bb0903b238aa18b91b8ec9764627219f48a6644b4422c017680d3206ac023b21101c8c459d8331410011b8e86e6433e81a041a2e0692023aab36823b41989198e05432495b24ed72348cf703244151823f219890912c95e4663924ed0a8054fe08fc85d8433122e3c92768ccf46e72373d0dd08cf7033e833f81b6e0dc6036d01b48874ead94481d81924177c8bd703172249836d0313a1a4c8694434aa33dc19fc068106db837180da406ea8e2b047e6494240ed0da086d14369233dc0cfa0cfe068f01a340d28492b0244a100191fc11fa08fc88ff246fb90a823f3243c154cc918447f8e4697214c15e467f033dc0d9086d20372037380cfa06dc8e2b4915467b8363e0af411f91a4c0926091306b4435b323546b74100108fc8662454b1237c91f486741604237190dc886e6467b833f80d02068c1c8ca1a483dbc8490023aa1084234c11f90cc48ccf46e72373d0dd086ea467b819f419fc0681068f01a601b8c06e221d3a1a54196c84896471231d8115c46e41e5da0d582ec2f1450bb4325e08fc88ff02a1c0e8a44a01710917648ce917d06cc43672367919ee0cfe067f81b401b9c06e4036f47158200231dc8a66045a0f22232dd08ea8dc646e3a108419ee067d043321aa00d5804165981489703b501dc2382411f918ae0c0e0304840ed306886d04368a1b491b4cc3f8467b819f419fc0cff035c01b141a5c0dd7034a01b10913a05c50244a150c0b9c0cef644d81958166c167a0800882e0ad30400422c823986a12219a0a948528029307c6a4418171008fc866262ff91be458108dc6467b834980d5006ae06e7013e8199e85400a6391ad833123038207686d04368a1b491b4c8cf7033e833f819fe0d1e06ab837180d120d3706a7035780d4406e806ab1218809f405c40667b17fc0a8045f74a63919147a4204c4426d471a863b811680cb48475450f84e7a2ffc3b7c166e47bb23ea11f641d9e4812240d121480f5920520cc4c83c42a8845a91a4c8694434aa33dc19fc068106db837180da406ea065ba32d9907c859803182471862fc1e901f9d1c56906807a407e70e994749c3950193d2753e10cc19890b30076223c1b1ea43150aeef435ea1af91afc8d7f467b819f419fc0cff06e701a901b7e06ce036e81b94315c8baf4318215380a431eaa591c481643d22305c3d6520518f063b5a0fe885988f370b5f1d2711f550c0c2c8e02a53200c0f5807f447ef01ff81ffe475845b3829583cd411f90a9485d845b3016d0195c0c0e0304832bc0f4807f207f383f3c0f288bbe452b11e280da086d1436931f148f7a0cf7033e833f80f8487bc435a0375c0d2806e808b511f8514dd0ea60cc48ccf48b90150819de8aa642e7014d8818c3d3c0fd207f063c187fc8767c7d282002102a3d751f280f5807ee20aea3f780ffc0fff1f83c75882a522d980b680794452b47b9a0f405801290087014381a1bb80de2070d87cd054a427cc75d8200210223d8d1ecc0f5807ee07ef01ff81fff1d6216cc3b5a8f32198a0812075963c1875e8200220580f04c7830f15066d755d06624eb90761d1f9caeef435ea35f919ee0cfe06e701b380dba0ccf58a60baf83f711d2c3fa51e550cea0ce608990baf89570662834121a110d0a8cf7067f033fc0da00dce036e81b9638ac1bb50de086ee037881bf40e0614802c01059882ad4758421611da90b30475523bc8771848f2d1100ba11d7e8ee693f6439b21bd01bce13880ec341570ec3054a5f440cc6847f215290ba00b9f048f229dd96a41fd10f0447661d2747658250924b9fd301e516676860609621eb69677b8d682a522a3cdcd44bc029003b944afc0fc2037ed1d51749c0ed645b3c74b9d2701dc50ec28ed663a5a2d7c59deccf616be1df76077a1818181e060a0a98a1b410da286d2467b819f419fc06b4035e8363c0d980db706bb8365c0d29050615ee432e459702cbc1d7e4704449f012840aa2116a45d7049281a4c8694434aa33dc19fc068106db837180da406ea238a83b5d0ed8877143b0a309c59b644b58d3b0400431304b0d5e308424089505d843312b65120760cb763850333d191e0ce605df22f5c317417610cc48c6f066b82ef90bf218ba8dca90625640839990ddc0722076bb1bec3b6416d2373c2b5c0b6c6a120cc4c6f54324019263644198982a80cb646e321b9119ee0cfe06e70333d0a800aa6429a0e46508b51b120ec29d4e77b343ef8db7040046e721ba141aa8cf7067f012c01a3c067e253d0ed743b630d14896445c00767319a80eccc6cf619c31a780b681d860cc4c6ae619c31a780c92064803b0a333d306886e8463b45f88200211f918ee4533032d30e9d08ea88ee46e32371d19fc04210233033dc0cfa069422b3212250d5006ac020b014d20ea50ce1867a87224392a1bb80de806ed07330387c2a1c0765453f105502880133a20e1876485bbc1ee8200a16f43c4a3a806346215d815dc44f2058721c890e4a86ee037a01bb41c2e0e1f1c6a08268200a17650b0c87224391a1c910e4a86ee06ef837980de80e6603a1038581bfe0740070f8426408f886614330319cd177e05f40ee346078200a15290bb28bcf430181361135e84f9020f04bd827e9199d0cab0ce20bb287716304217d8177e465e45af816d083c01d868c58434302ec219890dda0e662319212d812ce076463198b36585ae8a7e2322a37190dc88cf7067f01b401b9c06dd05df240ec748a333e08fc8cb656ca2182418ae06d04368a1b4930688cf7033e833f80d680dd7034a02a9919de8536590f0ad7869d4390026ca26bd85ae84be053f45f78200217610cc48c8e03240333d30688dce46e7a1ba10c120cf7033e833f81a3c0db706e3035780db4067e0355032dd09f40bd7031730cf50b6c0623062721c8983dc0761453f01bb87a4214c962c70ad78bd544f202c221c890e4a86ee037a0385c1c3e44ea0cc4864803248333d306886e8431d033fa1d3d17b519ee0dc616ca21b451b4c867d067f835781aad17ae0d5006ae027d051282ecb178912dc3a6045e7a2bb81ccc91270b09054a42ecb0f0809b2855822e59173d15dc0584439121c8d0ddc0ddf0717039981c6c04fc05e7a1918285410052274882655e2070c8200a1030118e113a470ba1c310ddc0ddf038d038bc09f814268ad4c57d22d52132089e43a60227d810050a9485d95635a15600aea0584439121bb80dda0e66041322f3d118e06468727054a42eca33198b10896e1d30315f8179e8aee07332399d0e6886ee06ef81bc40e0c070d039103a380df0071d038181d1009b0858442ae815780aaa0558051b228bd194c0a0f2201066a82eca26bd0e1a8e1f437701bd01ccc072505e7a15b2279c11c5d30410050a948576026482b5c0b0887224392a1bb80de806ed038e0387c09b089af42aa812d8104c847188790766627801d858ac10ce208008817467b233dc0d040d1e2a5f054a42da114cc8aa28576026482b5c0b088ca7039121c950ddc06f40a4fa387e0e9514e88a9c856d8a2f05d962a3215b089e48bcf4264039990ddd13720a94c34e227c22bb809900584426c21c890aaa06ee071701c722634100508c80475456b811c4867ac52a24050d1e4349233dc0d0206d006e701b9820764518580f08fe42eca11540aea433d42db011c00e4487235c6181bb81bbe0bcf438081bd812de091e4221083e9e9c8cb6a27a815291c5c071c073301d0813ee44fb2285a132409b08555145f054a42eca3319179e896f026ca15540a3285750653016110cd48723430f0377c1cde621a1c3e86f40392c4f38200a20990dda86ee0391015d42c241005883217660a9484722275a157458ec520274b2854a6273a1555661d13590aec04c9056b816110e4486ee0376838b80e3844c3898d054a438501c3409b089af427c84bd8200a1765290e44c542b6815b0104c8bcf4264011b01cce873546ef837980e3a071904fb8a2fa2618af0625dc100511fc88ef046b011b0161c88265888072289bd810051c5c09f70517a132086cc16f60fbc3719441e371e88060761625401d990a42051c03b8a3b390b7a1e2583ef44a40767228f858aa1dc60a9485d9621d8b1ad885c055d02af015540ab044784376a37790de08de743770377c0de206f4037e81c180e440e8e038e81ce40e880736224302f3d0ad80b77161d0cc642bb013248682058442c3226bd0cd4856d223d011e587f8e15e11de0a0e145f0401622621bb80dfa071a0391111810aec04c902c221619135e856d0413211b008f28a0e0517a1c750e3c8ddf06f301c080df2b17a0bb2c45b2214011e5214ae952080285d9445f01174104cb8570577013200b0889af42b602838179e8a2f553c0e678200a17650e380e66222102f3d12dc09af5d32213209d3c1005099209af425b0209908d80ca7146d070d43872387962d486ee06ef837980dda0def038081bd81bfe148087dd054a5635a1574883c09af42843a59873321cd10e6c86ee037881bd00dea06fd03818379e1f6c10050bb284c902641105d0ada056c210f05d9620a019185e7c39991cce8734439b21bb81bbe06f1037a01bd40dfa0722037c01c0c1bce2c6505872b17823cc149219c423f9141c0a2e042ba1130123c8b97024aa1640338c2d7e192c1b410da48da7467b833f80d020d1e034a01a00e594335a1f64b17858ca11e68668c33c42da01490868a43e50ed907342a1d43b5023f23b39879843cf21eb81d990a6a0639055330e9d14fe0cfe034a1320a19ea1c890e4a86ee037a01bb41ccc0e1f59b342d7499d229f89cfc17610d6886b6467b833f80da006e421d3ab65118de42320bb2870d438730d390ddc0ddf0463838b81ccc0e36027e02f3d0c8c285e8748439009c5011f90ecc8765429a818e4874e8cfe034a01ad8154c8541264106d20372040ed603c10050a948ed7456b90e3509ba438444b70191887202c6b44d7a156009904393446390d10413414311c6c91e0867b0e1f437a01c9619ec4ce80ec8ac6b44b381c39869c8ddf04638110c81c4152986f886ee03868b1ad0aba055502ac437582eca33191ccc073803a102f3d868219aa080288fe42eca33190c5406f5038d01c881c9c0e770e4d216110c420576057702f3d74c00e67439a21cd91bbe06f1037a01c240e06074406f3819a9104c88c7041f2143174c6044202d0824790b2285d202ca049e8200a1c351c3e86ee037a01bb40e4a0826457705848a4e21bb50ddc0722867b05760627813240ca418160b6c7d928670949c5674877190fe926f876ba1dc5235c8b768361124a02db03b5d0ec2c1ee0ed941c33935416a20cc909290b1242d445af90bcc8648876142da126fa17f2b3a48360054a42eca33190c540ba620d4a5418727eadfe42af0156009f2073e473f239fd0ddc0ddf037881d080e780e8f0395016690aea224c5dcaa15b815bc1c9405e7a188862c68c4f0335231fd70741d850b681dc60bb2870d470f21bb81bcc0e6603a002f3d0c829652087442471dc8b0b850c380619061b0315885aac1da481da30380da09834467b815080daa0ba7248b0771481da18240da08cf706db831790b8c1172211b2152909f01d96249d082e84a6c2952151017180cc4c2ab43662367919ee0cff0368037380dbc103b0667b07ee16041d080e80066a463fa59482a530ad5087438d6211a8580171e6c1e8027c81f1585581f060a94879a4fac04994835284f8027c83c790f1c86265b9342a703b0a10e871ac1dc620768609060701b49202ae9d283a205b6214d817080b8c30ba184687718366233dc0da0103b03b8a1709846c100108fc889f022801010101c42422130b09140f1485b820d80b3a484cc0baf42e1017348352854a431502e980aba0558027c873042a0c2dfe5c838e4fd0e7c8e7e473fa1bb81bbe06f1039701bf01c1c072a02cd215d44498ab8345abaad580b40088e092b06ce467f01a100d20086608e9077245bb9092120768609060701b4119ee0db702e30721818bc861c099d420ba1270ee4583f6ba6545bb8772a1248cabd0f148b7677230ebf84710524754b078a4f12908202a5414900c120c0e3b37042c09d7308f40f1485b83ec1052402da023b9754a93a61a3d41fa199dc2209c79a10050a9485d942ae852010e0287024381ab1d8669a86ee06ef81bc40e1a070c037801cd02a1c04d8442b018104cf508552494421958482ef690d04aa7f0d09054a43b0ae161123eed5a64f48b5f2102a10e883da054a6105a13e40f7a9e3b0f7d41d503df24bc20edcb3292bf0055e7203054a43caa1e590f1c84f920fe252710dda86ee735f41c383893b8058a541cf4239010ea0f0c152962d415d91401011f12132046c20f5a15560a7472690e449b7862052c76026c2132563cc1bf51bfe86ee06f301bb41ccc0e1e2a1d2c0502a5307710aba374f1daf2e3966b9148071e7054a5c6b01fe50f8284f902bab35c8282ac5602834155426c4e40c2a5416d20e7416da0df4149020768609060701b493b5aacbf067f0c1c10d28be8a83641e560e448725437701bd00ddacc0e5aec903b436821b4919ee0cfe036601a500ec2b0ba4292016d17d1472683cb4b3a60d4c1c890e4886ee06f301d080e8010997293040142ecae35c2a0c41a2426c22b796e5410050bb2b8d70a830136509b0ab83457782158929411f9127c093f0250012840aa2124a20c1a3afc09128694467f01b48207607614efb815298308855e03b8a57e1c80cb3283b8c3afc08fc84895d3984a991a4c8694434aa459c19ee0cfe034084ce81b6e0dc6036901ba80c60abbc1df181d8582d832060ee330f045afb8f383030309c5902415a20aeb058d09421d8682be87724292016d1d52cccec3b0c69bc23f41e690f1404a1667704721602bbd9822f23be82dd13e685b30305e077c1ad10d6c8cf7067f01b400dc8b6520b32414742bb0327c099205864893949f8200a43e858f288264380a15b4894411f98278893f025001d2a09a42ebd826685c502e2060d10b9c074a023f23afc244d04340e94047e4331304950900092605c78c2443068c10f067702a99146f046e0cc485c84663811f9173c848418488bc6d146e410f03b401da80ee00ec6076f01db81d2c076003b8a1d851d8e9e7471ad0b6e05b7879a8200211f90a948b8e02e30721830688c5e42e702c580c38074a0244a22781d2e077403be83bfc0f0a0f0e03c4020381dde877643c5215d009f20a5702bf210b1c6dcff89146e055002a882a5c0a9c074a81c9066242e42333d2c96363e1d7e4031081b9023908580ecf0200217610cc4b33b204a2e578244e11b905d7b02bc0c608c5f4e488fbd022f2066d033a872190bf40bf61f748333d0afa8dce46e7a1ba1105c0cf7033e833f8102e8d5f035c035780d54042111e02ef2062b2851c205a01daa059cfbe43c641dc01d8e87714ed80761823f217611b6e86dc436ea728819ee067d067f01a200d4006a603680bb080d4806b906bf02ef947803ef842bea17f477ba85fa04db227790932e31264f49c91589d836dd175e8cf77fcd407a20448c9e96276400e175f047e42ec219890904048503320333880e40630462fb01a180c0a100467b81af4abbc11f90cc4c05b4241012140cc80cce2036236dd0dbc8cf7067f836581b3c42820bb08c5f481410180175e86cc4367233dc19fc06d006bf073485df455c919ee06bd06c7897482e441989244e11b905d7b01480c60a5c14336817155f7c10010bb0866246dba1b710dba9ca2067b819f419fc0688035001a980da02ec2035201ae41afc0bbe5f7c22bfd0b0085fa02fe82b9c106c04180272213850cda09b65837011284ef411f90bb0866242ed1002c4848103705d7b00650c343fdd4318214c01b6e86dc436ea33dc0cfa0cfe1761034380d480d7e1ff98580823f217610cc4c00e4242833383f10063042f6016012ae61af6628a3fe6467ba75d9ff7a18680c608db7436e21b750dbc8cf7033e833f819fe0d76068701a901afc0d9e081b82ebd1d9e047e42ec2bb084784057d45ef815a009c8849208813fe546dba1b7919ee0cff06cf040dc175e8ecf1761327a895a040dc1d9ec9ea08fc86625f4302df81d9eff5a0bb0861a0318241e10dba8bdf067f1f9982ec2fba909e804f5027b027b80aa43fac42ed01da01d8ebfbd5f8383b180ec00e9603b501db80ee28ede03b801d910b7431720a0ab210875f81d280ec2bf46467b81b301b6e3fb209598bba95e148e760cc48cc71e67afe750db49574473b06625f8e2331c19ac05c603a53fa582dd14159fc8210b01d8e8760074b01da01d7e3f937e870400423f2fe4d08a004841e60260c5173c8d1e467b8d969e9aafd1959e257221d8e8e9603b001da00a948662466321da80edc0771476303b780ee00ebf076ba1d910ecaa2b71fb28c8400ec2bf46467b81b301b6e0baf4336817340c5a8b6e03118e36d281293f6432e019741cce873446ef81bc40e9207440d13866a82a521989157c055602ac8c5c80ec2bf46467b81b301b6e0baf4336817340c5a8b6e03118e36d281293f6432e039991cce873443770377c0de20e8e03a481d100cf0cb5219ec0d2611cebd3582a521765198c876a03b701dc51d8c0ede03b803b5d0ec88765515b81d850ed8956e18b9010d4271086ed46ef21bc11bce86ee06ef81bc40de80e3f073701d240e880736084c819a927ec0548055fae874211672020ec03f1603a503afc0ec2bf060cc53f07076301da01d2c076a03b701dc51dbc077003b223b1d0b7431720a21b210881e38cf8f13854a9f7fa8e750cfcaf0a467f072190dd0455e0bb0aeea5e9aa72190bf41c991a4d3bd51e6f0400440ba2b5815ce15f60bb08630462fa72440bf2327a48dc81868186e354d175f0b377dbd05d8433121af51afc8cf7067f01b401b9c06dd05df2aeac667c19897d7a8cc7075f819897dac893f03a5190482e306481080084031f6082ebd0d9886cd43672367919ee067d067f033fc0da006b906bf01b780c608c5f430c3dbe8331219b419bc3b210c613eb246dba1b7919ee0cff0693036780e940ebf08b5073785d7c18c118be874a1f55212807d568ebf74e70ebf32011c911f5121b410da48cf7067f01ad00dd068e60bb086625f490333d22bc0676033a8189064149a7245d7a17b019fc25fe435e035f9778411f91b9c8dcf467b819f41b1e06cc06cb82ebd762e17220cd4853c65a90400423f22cdc7bc83e4644870243c0806040602408f99c196c8dc646e3a1b910dca8cf7033e833f819fe06d006e701ae40d9006dd06bf818c118beb1491edf218602e4417610cc4be5746dba1b710dba8cf7033e833f81aec06d006e7036fc1afc06e41f0e8cb782ec219890c608c5f4673017e47c9a8cd7030c0442c65bc1989199e983446e724ad00c340cf7313505d843312f810196c8cb7481b8f8e4754a866409d1a1ad10d6abe0a1add0400423f217610cc4893f1f0aa1218101c3e2a03182317d19ae0bd70673017e4c1a417610cc48db7436e21b7519ee067d067f035d80da00dce06df835f87a723e1746638323c0c7c85ee77ad066243360ccf87678198922d4ba7309532349922ce0ce6067b84b2061e018c219ee067d067f81b401b7e06de7511047e4331237191b8e86e44372a33dc0cfa0cfe067f834981aec06d006e701ae40d6c06dd06bf818c118bebde645bf03b3c080085d858a4845a908083dbe42ed3d5489d1840ddd52c13d009ea04f604f7015480a980a9e02a80f4c80cc4876d03a503b3c1d7e0ed65ec9a33dc19ec0d260357035d80db20dce1edd032d91b8e86e44372a1b990cfa0cfe067f81a041b5e06ce036e835fc0d24f6660bb08bbe456b017e82becf6e07b3c32de0bb086625ed121b310d9a8d9e467b819f419fe06d006df81b787a723da7466b831bc590c18b60bb086624667a18f919cc419e0cc48baf43360339c667c37190dc88cf7067f01b65ea242ebd5d842cdc1ead0f5e57a66333e0bb086624366036dc1b7c0dc605d7a32d9196e8ce703360333d0dd08cfe03690f5f518ec0bbe482b82fdc0c5a953c37cb05d85e57818f917aef0420bb086624354035d80da006d906e7027d87aa20cb646e3a1b910dca867d067f033fc0d720daf036701b741afe0baf57610f568199e866d1e67a18b50bb405fa1c670aff82ec219897996867502ed018b50bd8057d51e105808200217617a823d44467f035f80dc80cb75e5782ef90bdc057d51e08580836701b7479a42ebe08fcbd39065ba371d0cfa06ac0b11a1240281c17610cc48639063b2db396820b4717754f321e67c198915ee3d1d436821b4919ee0cfe0366037180dd0103705d7a32d9196e8ce7033603b3c667c1001119c04764211051183b68f2dd1b8c86e44373233dc19fc0681067b01ab80db20dce036701b740d240baf42e68f4281d8cf41208581f5449d485eec0e940ecf5b3b0ec74200210050a948760074b01da80e940ede03b803b3c1d7e076543b22bb0879a4076c476ba15d40b320ad702db0160d0e448725437701bd00dda072807330387c20c4150e452b014980ec28ece5e6d026b9097c098e0a6585148200a1765096a04b405e7a20990c50044d0b2d05d843312339de5d41989198e066d0627062d83312331c0cea419a08fc85d843312333d246c866d024c0c3c4316c100108fc889f0228011d43b9455a04774333d0cda107a0c5b0cb6465ba323818dc0768076301d8079563b1e0bb085da06478ef91e28c1db80ee0076a02ec21765788e0e961e2683b787936842c0faaab2042494874a0767bc388200215290bb086625df18f1d41d9e074a075f81d950ec887665e2521514098c0639063b01434293e8bbe4377017d8191e05f9037e81c34199e90cd026aa1ba10ec289560845a33f85dd4a0d5441f819f8ab7c100511fc854a43b2a1d9112ce05391e2fa1514098c04d54386a1c390ddc0ddf037681c701c6c0a3642862231c118cb1e2080285d94fc38135527be860004c70418920180e66441321bb8118e071a20290662431f2333d2c9636fa0a9485280293017610eccb0c31d9d054a42ab01564156e0e96076f03b3c0e9405d842ecaf09908581f555640849291d7e076543b221bb51bceace61704a1bb80de805f9038681cd8177c85e8063b02f3d0ecc898f270b05d843312ef8c29000ebf03b2a1d910ec2bc0f42ed031bc17ae3c12467b83738199e8ce60673818b5225c2ebe0d980db70959862d8200223f90bb0866245df217d8191e05f903248b8351d9c84c61df20333d1b9c86e8467b833f80d300d5706db836f80cfc06aa0ab40bc390c5a863e44fb0140524928c2f027e81054092c149f440ba24790ddc083f0493838982116273e0cd8198a0e028703567a81bb80de22cee0f750400420b01050270c48f02004dad120c49095290105740afb040142a521765095004a9025503cfd0f38846e027c01514145e930509ab05d842e18eee10aa00c5f43182afd83a9ab124467b818680d7a0dc60e43217e40bf4eeb277540baf4ed681b310d9a86ce467b819f419fc0dce06d781b91dcec15f50b3819620bb0866242e20171423ca8cf7035e83718196e8cb6431d0167019ceee5e0cc4ad94465ba18e00c742f14199f183445fb857d86138585881a88fe83bca299dc694ee0908e43b7f1dc623afdb8fc23f90a948ebf1c2ea1228122e048c048f8128c712ae2ee0ec28ebf66771d32580d08fe474b824586e3ee1760946e2ee1d8e852303a5011f976aab2b108b38edc0577c8480765b0400423f2656014dc0b8f031822a990dba8cfe0c16a1a1008583b600244a1010101c10ca08fc88fe42a5212100ec2b85d424502458122e048c0251b895823f217610cc48ebf1b8f81d8570ba891f1d95236dd0db886dd436f24b4d19ee067d067f033fc198e1958067b034980d5006e1034c834f80dc80d6e0244a19b019bc148b4553229fc13ec12d04b11817680bf815542aa3371f048f8e1743b0c17610cc48630462fa656025a8abbe067b8ec69d88c36dd0dbc8cf7067f836581adc1907154d0dce05eb8ec58667c23fcfb7419890cec0ce60d39244c032cc18754f809be546d7a1891c2a41830763c2cdc75b88606030604c7d0c120c0e060b81ed81ddc07b003d903cdc0ea00e9f03da81dd80da086d24ed6a3d9919ee0cfe035a01b300d2806e81d3a0c31d1ece8a370292028f80a4207b443c6a76241ebc87ae42370794108c0072453b20379829000dff11ed040042ec21989206e3aa5454b815380a480a3e0291814841d3e077603c6ae994640891f705d7a757519ee06a0035301b400dc20dce08af21b710dba867d067f01a640d480dbf03720eab9198e066c0336875b80cb089b6064ba271d20f085da041784b2823f217610cc48ccf583aa339c092406585c68863e82ec2198975200baf4c488ea5519ee0db706e3018c118be8cb6465ba335c0bf20bd7481f066246e70333d0cd811453b11066243662367942980cf7067f837380dbc842e0c608c5f45eb9057835a235bd19ee068106cf98af8200a11f5243c86fd46ffa15b40ddc0de6037681c90104c8aee0b0d2c8b175f3a6e22d505c402e28333d0a8612261a4c8694434aa33dc19fc068106db81b480dd4e6d2165ee15674b21db20a94ac6b42ac3a548200a423c2ecc2ddc6204047d5867a419437ec753808fa85751b5a072cc6ffcc7cc4d7c12b40c3404d24317213a02714166076b417610c4a09d6027482ef9095a04e2486984d2831301868317411f90cc48a7e04bf0e6c074548cf7067b01a980d5006ae06e70e66509f43997469f233f80d6c0aa6429b029b809128ccf4497018984ef41a740d680db71cd904d283312255c72a6144044db015005e2a333e14ce399128810c4f0326320382cc0e61465fab3c208fc84894457014d074163a01425702578220809a74865a1a750a804b1e0cc491ec467b219f919ee0cfe035a01ba0154c8b8f71a704d4434f234f91a7e867d067f033fc0d5806b6034887f20280c34990d288cf7067f01a740cfc136d48f62b4e82002299c12ae39531cef8e71972b0869d434f2e75519ee067d0344034382104225a23d8885f067b219f919ee0cfe034301a8c0d440440227b047e434ea34fd19ee0cff069301a580d2204895ce4a11980baa11da14fe0466126d1cc50d3b09a7426a2255d59e410010cc489a7426a211d91a3c8cf7067b01a581b9c0ccf42a182a99126c94422b2f0b2f1ca892a68553229b9cd3c25f9cd241c88f2841a751a7e8cf7067f833d81a4c0691599d04ad0270045c8317434991a4e8694467b819f419fc069d06af019f80d5404fa732f06a803572cea82002269d2aa805114c6601085c2941ad10d6a86b6467b819f419fc0cf6035001aa00d4806ac069f398382cc0e579892c100112ae04d24a9b01351102e8415020a0e34909c289f644bf09b682002198912ae0a67055321ad10d6a86b6467b819f419fc0cf6035201ab01b7e0d3e026a254d8102e8415020a0141909c88cd7030d063d82cc0489d678431fc123c862102e50b2684ab8299c09a8869d48a0869e853f025f88a7cc52431841f740fe0ccee2278852216d8a369d21fa47b27204198608fcb92e42a1015040912869451f2233f80cfc47b20a9485d942af02ad80cc08661464f12e383280518823f2e4b9125e0489434a2b35d19fc08e6033f23f19c852b215c8d423f90a948e9603b62b5d51dae9c9a455b8293c0e448ece4377029f80e020765448f211380ba07e62721806c90b91067c035081aa423d809b604fb0271d646419891b1e0dc61603a19b02e4419890d6c59da0cc486b406c79eaf8e4a215b8267085a9570704f85fe50c7f61a105d946632c40d570486fd438024f6d15de06ee037a02f3d0e840741063f12f296618cd712c008578057781bf51bfe94990377037981c2e0e1e04cf04d89c6ea2af8290087014382a1bb80de8073e03a3382f82eca77a06634e35c16dc15060932b30185b7142d82de07894dfd4107889d41500667c255c280c186817bc1392719a1006478015f666028e1e46f3037fc08fa847c445f953283312150cb19cc1bc200410051ccc8736437701bd00e440de708be058382a523b180ed40ed6476f01dc00ec8b8ae451b829586f820ec74e3bb87c82ecae26d0b860ed75902211100b62077155c1257e06fa08aef0815815b0620693db5bb1a17d008b8408a08bc047d437f2377c1c1c276570f9047e48b38122565620ec61c3281da81dac8ede03b80e1d408bc3102023ea1bf50dfc8dff43770377c1bcc06ed07330395c1cec387a076badc85a824172815ae0b4f4d5a8e1656ff4170c1dae876c58a9adf410aea05991c2fa148c147c05b11bdf03b1d1d9c9ca2171c382e82a5228dc0a520a4e07672e1783b3416c58a5c299c9ef43b19c2dc2358517c3a580ec0e16220c46e5e0edce14e08d808d656c505c33b0f107518bf0768709f0400440ba41fc219415290ed40ed6476f01dc06fee8abe02ab01564156e14804380a1c090e06870543770377c0de206f4037e81c680e440e56074701c740de00718039a01d18703e37e01c168ed791ef8cc688bc87658200a176515ae2dfe42c2a2bbc0af00bcf4413222fc11ee85aa1a7f22c782d2c1765198c9062081583b1d0ee2abe55bf20c4c00a460ed7587422b5c356e0bcf42f4017c417cc1fa80335219c8700a8827045f8d4340a181d9a0802b444041329d91107e04601a81a1d9913ee04be051783b390984376b37b3054a5be18df856d680ec75bf203b5d6fa00ad71bf4228dc0a5207665ba72209dbb6457e046708aef0d5a98889b90adf046260c54e6fbe85c36eb1054a476badf4015ae37d3451b829580a520ec743b32dd39104eddaa2bf0310209d223389be0857e0467085f605778ae080ee285b118faa72880b880630430d240f82eca2efdbdd4152914ac052c6f7936b4030883b1d62601dc6080288fe42eca3319166e056e1bae0d1106ed4b6b402f8817c00c2237210763a1dc51dae8523187421374550237891ba6211e92aa886fd437f212f80ddc0ddf0376837bc0e02072e03a10395c104c891e45a7a15e010ae85c9024e8225c0cd48b5e43b2a329812fc3b3a080288fe423001d99673884be1bb6058010dfa86fe43770377c0dda0def038081c980e5c06fc072782099123c844502bc0215d6b28049d02c4016b1167c164a6eca152a186e60d20a94b758076badd8c2c0085540df0076c8200a1bf51bfe86ee06f301bb40e484c12104e08bf1ba60dd5d0b12d3be0a948ed75ba7a28dc14ac05290763add383b34c408fb3caf956a1ac3a211fc854a42eca33196d6805f105f3018441d8e877155f2a148c6e420ed758742d4340ecc85290eec877c90dfa86fe43770377c0e020e2e03a4038d8123c850c450ba235c0ab40aa7053b013f10cd485d10653019e13f309f934278150082c48dc783b64d3c58a7410050a9485d943b0a1d801d8c076a076b21dc00aea35851b2aa1030104e0ade045f8dad01d8eabe55b5a8db0d177e05f105f3017c00c22077142918dbb1156c05540557814a40eccb50d03b22dbdd0ddc0e56299108fe438081c40123c88d702e8011e93f3086fe42270377cfc0423f90a948cc645d3058010dfa86fe46ff21bb81bbe06f103808385c1c5c071c039701cf40dec06fc072b81cc80e40091e5a8522d3d11ae05d00447a173116bc853c03340337c2772065444fb81518145e8abf4fcc2277c266c23f90bb2b68e0c8e85801217686fd45ff01bb80e02072e048f2235c0ba02d7a6ce8dace6a10152a0bb085d944cf8af956d1c31534c8e858010a4610bb437ea1bf90bec060005ff01bb81bbe071c037b0da6912ac083e422081d9121a040a20a94b52e1a9383b390c608c5f4237028d9186c061908b9015143b2c15290bb08a370296014a4149c0771485da1d991d9c85f61a972134012bc0bbe436821b452c648cf7033e815000c9006b406e30357856c0144a0a9485d942f882f980be00c26030883b1d0ee2abe542918d9911bbe06fe0b0022ad9b30423f90dec0e571a83b50a82a522abc0a520a4e03b323b396a1a349343b2237b908827ad6080288fe42a5217656bae845e1b17a17c417cc05f002f9030980c220ec743b8aaf950a4636320b00211e9156c0aaf02948293808da07664767220990dda86ee071303958169e849404e7b595837f2377c1cae53220802854a42eca33196c2031534afc0580120c40bcf437ea3b1d0c000bfe03770af950a4606ed06f781cb80e84082642368215d16bc8b9f0593819a935d2853d02b3340e82a5228dc156c055c02aa02abc14ac052c0294829381d8e87715a8b21d991d9cabe542fb0ce7c0ec8b5e21af921bb80e0207421a8ba17080dfc8ddf070703a3da104100511fc86fd038301c281c4c0e770747011e9097835d9423681250104cb420543406f0820021761105c352e44af02ef90ad486d0467b86b883150d08424ac15290bb0b4441ad70d14d0ddc0df7037e81c281c4c04460b00211e9146e0ab60557829580a580529188703b1d6a2c876655f2a17d8673e076444e7a30bc0c608db7436e233dc0cfa06c0036801b0c161e0bbe567c02579a93c15290bb28bbf05f3017c0184c06110763a1dc557ca85231aca21bb81bee06fd0713011182c008ab60557814a4149c09cf03b323b396a001d92080288fe42a521bb40e020708039701cf4104c891e42e8057a116bc854902a306548200a15290bb2862a02ab01564156e055d02518520162a6991d11df01c050e0487034763a1bb81bbe06f115f2a148c1bee0e26038d01c881cac073a037c01c741cbc06f0038c0d5200c2885f105f3017c00be4354e0413211186888083f04e789d910ec884601a81a27dc0ecc84be05178ce7d09843b3a117e53220bb0866245df260d148081b420bb085d942fb0180017fc35204413822fc4ec884640237013f01d9cb52e44ab013400a12076644af02ef90da29632433e815000c900d5e0a2905d85a93818c10c320bbe488208408368410011b6e86dd467b833f819ec0d3e38f5040144132d1104ec885ae45af2215d0b400b270b0706ed691d05d94663218a80c2890bb439d218d00c6a06ee56b70400491388f0d9ce4d4182ecc108049b429591edc12505a7c2f980be420fa69de3b5a0800aa81091390d299ce213099cfc17650dea0e56041f217d05a7423f91bbc86f046ef81bc40e12070308be891e82160af94edb4ce0869d6842c15f29f54876303a580ed007700200a15290bb287614763a1d800ed4076c55f2ad301156e04a30a4021c050e04870343770377c0de206fd039101be01cbc06f0039a0c33d0aea058542b702b78179e88265a22023dd0b4005ae42d62180c164e215e11fc854a42ecac38d0a461d8742ba8cfa069100585439121c8d0e48b10243770377c1bcc05540557814a4149c06ed0380839980dec0e0e06ff81d991d9cb48e4413822fc08f488d7048f2d24c179e85f602e1012550882076455408255c2a6c43d60bd0110419ce01d910882ad8e080288fe4413211b408f4845e374904004331215980adc0ade1a3901d91244e1028430e0cea51b6eb3eb467b810500d2c0dce040ba108408400ba702e312da8200210050a94b4431a220d14d0ddc0df7037e83a38088c047a4b00211800b400b4705a301570155e16b059c9230bc1bcc063059f5a1bc81b6e84140413233dc107e445a080288fe42eca1bb41bde0701039703998104c891e45e7a11300ba0085743018b5e8236b0d88200a23f90a9485d943150117814ee340e4236811b8104c8ece4376a1bc11bce86ee037881bd00dfa07060385038981cee0e8e03a201cd82c008bcf42ae014a40bec04bc1a1021250172c52820bb08cc6424aa21f867d68c2f061b01864177c98344368219c80c900cf70335237180ce28c6e0cb3040142ec2176508f486fd437f21bb81bbe06ed06f7839981c1c082642e102f3d107e049542fb021f867d68c36030c82ef9306886d0467b81a080d3a0db70219255515e2e04be03b2a113442bc18c138f292761b6f04004200a15290bb2862a02af01560156c31020b00257e0619e8585437ea1bf90acc056e056f01bb81bbe0bcf437681cb80e84073c0747817d8104c883f02368ce9c0ec889ef03b2a1708676e8c2f0310218c119ac0db7436e2c1f419ee067d040ba1b000d860b0f59f105d946632ceb9164e0b9f088aa19a90c06201e0ce30cc642d622d79167e06515fa9047e48b392a38200240a10c3810f546dba105019ee233938f32a8104ab854d99cd4aa0412ae134a08009028430e0255c14ce10f5436e21050897c11f911fc8cc643820397c0e8a091e42d6212580ba2066a45c7019c509128c2f17ef0d26892581da01d8c0e960200210050a94877003b0a1d800ed4076c452b015d466b8855d099d25801244e1028430e01bf51bfe8db743770379819ee06ed039201b000b0a8b0f02b302b7838f28826443f820fc40bccd34290015f80b0021bf50dfc8dff43770377c1bcc06ed070b038780e483301668707014381a4bc00ddc06f1038501c340e4406f0039a0136509b0858551e2815b815bc12f60ee29e2561c732af45af82d9c0b6805b219742267c64da077003b70cc451dbc0ec602a521dc514ae0e9603b40bb041dac876a10f7849940ec015060a16854386638933a57fc0c1483b2c8eac6602076543b221d9922f2861c02900299c0dbc909a5feb0ede198701f999844152914ae3309461381f79983c1da16bac1dc50a948a571760ad7582bab2e787330387c080285d9426c289ac26cc33d90cfc8cf7067f01ad01b6e06940374018c13478317e0a948a7702220cb5109cab142432682e7c09b885560314867899608ec782a52ae2d4476855c02aa02abc0e448723439221bb81bbe0de6073301d080e900e8f03a00cb51173ecb46198c866a463faa2b82eca19340cf0865e462792e3867b219f90d008cf7067f01a041b6e06e806d3818c16292317e6184852218692c1f919ee0cfe034021ad01b6e0694037401a040c608c5f46d38c524d1e41ad1236e35ba0cc4b294589d875c8175eb08202e102e3862ae0c5f4814072440cea21fe0667a1ba119fc067e183fa267c2674076e076f03a581dac854a5840308f98a50c9e923720baf49138ca001dbc328144cf83b59456e076803b701dc00ee28c2717ce02cdc5c6ec1d664f83b1e473a1e4e12e0ac92191dcc1f923f2c99a0bb0b21203b10c9090bb4076158a502cdc64b80ede1933a267c0edcc9a608fc88ff048f88e6171bcbb0c43fcb5e61d8eb0c242910c34919ee0cfe035a036dc0dd00c5f585f9a3983312c921473a8cf6433e219f90d00af0a467b819f419fc06810366036dc0db406e806d382ebd0c60abbc3109242413ad82ebd4b82ac2248dd06dd991e0c8f519ee0cf6183f876186dbb21983b432308200236dd0dba929b467b833f8080404300368035f820bebbaa642a0baf590783b7864328db7436ea33dc19fc0cf606930bbad0d200a3703b70c87d62941d860ec2877003b8a2db860ec2ec15aed066243182317d0cdac82e0bb086cc52578d9e823901d89902455b9903472880b880630462fa6f950cc48cc7033a864905d7c16e9897416f52fcc2dbd8fac23f90a948cc64553829dc0a78091e43352174833c410050dda07150413226384f3c1d801d2cc7ca0a2c14260ed0076e03b503b18166e319918ec210b0631eabe51622a28f862de0ec749c421d991d9c86ed4378211800ddc06f1023701bf40e06148011ed054a58d9a29582674077002a523b780ec88ed743b32c6040a720967023001dc5588a8a3e07672c5a809aa84c602640c6f808fa88f7428b2b318200a1bf50dfc86ee06ef81bb40e200e27041321370088613960ee00ec753bc2c3f8633831a9076f01d991daca4780ee306625678233d90cfcaf0a467b833f80d980db7037407dd80c60866d60eb054a4296014a47cfc152962e0318f18c4228dc0a58316f43e0a3fb91ffe71de08582be50763a4e211dbc07700f56877198c3228fd874c1dc01d8e8ede099d01dc5080288fe4a128c51c62e41bfa4ac3011f108fa93f6445f81cd1104c86f10235140c8a40255b83b241485622c1529146e052c052b0b1143dcc1c351c3c86ee06f301bb40e020dff4bdf040142eca1bb41ccc0738041322f3d20c4057902650605827d13a5828e09f686dba1b7919ee0cff3939054a43b8a1dc00ed8946c598f042c15f29f52833a8c5f82e1ac4582922c4582ec271f033141bf559928f660b6005c30e57312482a52331909ca89cf455fa1371187e4b820bb0866243662367919ee0cff0368037380dbc06304e3e0c5f82d88170d87f48f6847b2047c423ea100511fc88d7023684994af4c267d88641761175e85c402e28afbd23ca8cf7035e836b81b6e0630462fa1875394885da02f60373d0afa867d06bba3c2837701170a67410056200176657c885b01678233d90cfcaf0a467b833f80d98762a24ca776a0e48921b61c10be6020f04bc8291ac4583031ef482a8845a91a4c8694434aa33dc19fc068106db81b480dd4c3be17ec145261dc198a61d83b1e31348cd7196f113c08af02cdc1dae87700dfb876482ec213513300464a0ee00ede0dfd07718ece847d834a260c889e41989199e9a72496a2150d1f2c235d5b1411f909128a7f0553214d496a419f80da4c3020c824c56080285d945872161915bc056e02bb02bb8843c19895e362f21199f0a5627a90c7621190cf60368044f183f414885b62992048f6243f889e416d020768c0e030482ebd0da49834467f01a51796c11f90a44113c460b018200da086d143692369d19ee067d067f01a041a2c0d1e034e81a8c0d6006b406c7836dc0d120d2e069b81b881bae0694037401a00154c848948f61eff85b3afa585afac5483b8a295c0ee0076a03b4010050bb28760076301db13ea62ce902baadd282da01490e6ecb7801d8e91ec57c90662467b219f919ee0cfe06db81ba17eb48e756114c1c00b908baf4364219f4366c620c8f2c1080225411f90bb08662447f8c17119ee06cc06db82ebd22f2849902e70333d30688dcf42fc019f41a9c277a0bb086624368037381bac11e505df2333d175e9da7237305d84331216d00b640ba7171b8bff06080861a030e04b51577c8cf70368037381bac0bbe4ed38ccf8200211f90cc4b015467b833d81a4c0696035301b000dc20dce06eb01225199e8626062f233bd0db886dd4969a19f419fc06a4036181a40161e301a449701124102e887f167c01635106c041a027221538473c1761126c89de4233017f064b410010bb086624361036dc25a88c5e431824a040c4c11724924a333d0bd40dcf4374216350cfa0cfe043f834b80cfc081742328112449b415040a8412490c41923683b701dc50b8cb5d608fcacd057cd116797ea84ce90eca876908bca46e41b6e9d3c05d7a33dc19ec2eeb5761014900a40051e03b8a2db85aeaa39d3a390cf72127066243662367919ee0cff06e701b785e2e333e0ed2bf4e0ce219aa5f4a2fc0469321a5119ee0cfe036601b4820760662499d21d951dacafc217c5a29b80cdabe920a40051e5f5b066257d522a5c0a480520028f0be7426748765476b2beb50d988cf706e703758199e862617968769d794c2ebd0b8405cd5ca7133a43b2abdc1186e0a6e5f492f2b5a372f9a17cea40ed0da09dad467b81ad178dc1dc50b8c1d1d5aeb0d26434a233dc19fc06a3035a01b301b6e06d2055327dcc18bc9f8b0274876949a4c17610cc4af7046932349d0d288695467b819f419fc0681035a01b301b6e0d4e036901ba83ee615310667a18980a840c5e5794a2a99137c05f85e31047e42ec219895e720ccf46e72373d0dd08cf7033e833f81a3c06a3035a01b301b6e0d4e06af0365c0dc4067e035501b48175eabe64fb988e740b8405cd076b2bd045e529349462b02f585e948492049304e4823f212250c941907024c02a9914ce04fa0b00ae53823f217610bf00625171b812250932049a13bd05d84313015085dd4af2117958bca517de2f2d05d7a33bd26f41b3208fc85ce47cd1531487f239d89a4a186818bc8db7436f233dc19fe2e373939047e481da30380c122cbf16439dad823f21989171e704a0a8413b209ea062618bf04f63b23066246638339818be862d427b061d86d7036dc1b8c12000c5b047e42ec2198919ec867c433f233dc0cfa0cfe035e81b301b5c0db706bb81a500dd00baf4316a19b4199e85ce0244a2e380c3a85da02f608f082bec10010bb0856102b1057d8c901cde9706a28dc0aa0054e0291014900a40051e171782ebd0b8405cd175ca181818be8db7436ea33dc19fc0d7606bf0bb003f8c21fe176181ec01e6e07b807b701ec80f7287ae47af23d9920568643032803999249e93e65d821dc60b8c4aa6184e3b5a080085d8457fab4e85cfc880f02ee8574876f0ba6c0f600f37079b01ee00f640eee03a801ec40f6c07b943d723d79080288fe573f03d990ca005b81071842b456420643111607304197e873e437701cb92dd43b181d2c08fe46632b9c10a620532053303bf80f420fb703ee01f900fcc87d147c7ab9f80fbc865002dc0190c3f1a8cbf439f21bb80dda071c073308f1428c4b9f05a3674723a78121a42e18171418be8cf7034301a8c0d7a131c569d0768968dc100511fc854a572a2104408a408a6045381150091c078003c483c591dee877a571981e0d0b70065015dd016b50a348519439721324154e06ee0fd2292e971b21da80ee0076e03b8a3b390ecc854a51d4816e00ca023ab4efd04c9441c6055e0ef721cf91cfc86ee06ef81cb81cae06431067a96c8118c2d3e0aea1db22758161a5c6811fa0ed22e331dad08ff47cb0762168d8317d3a7874720bb086ce46cf233f819fe0d7e036b01b7818be8c5e4303017a45c4085dc169d060e83b10b46c1dac8ec603b001da81dbc07700763a3a580ed0076e1709287f4fa9c1dc50ecc85b816f3a3ab85cb067196730b5c45b3a0ed643b481d896fd419891a4e95c8433e8339c19dc0d5e0a25046604672dc88200a1619161c85782a032db116fb03b180ed0b7d20bb0adbe0cc5054a56f2a13d0156c0c5f462f218180edc0ede03b801dc51d8e85b8099d218716bac1da80edc07600763ab77d184e1dc6080285d9476f01dc0456e0771474b01db10b70057510f7849940b8415060e60850b44458225355c1a136156ac056e2165061c18bd0400423f21b310d9c8cf7067f033d81a4c069008bf881796d7a1b3119ee06d006e7040ec5b28862d465ba2f5c19ae0bbe46478ccf96c9ab66ced6c11f9175eadab447fad9083312b68c57cc8d1e467b81b40246c8ce75b290662434a2572119fc0ce703692d9486e3254d567f4b64d0da086d2467b833f81a3c069457cd103b196d099f04f7044f15f2411f90cc4a3a011f4a126019ee04764368047950d208cfe035b0171819bc066d0553218b513dc0606081d83b7843fc076e03b801da0456e0771476b21db11dae85755717040056a2a34991a4e8694467b819f419fc0d1e035c01af40d9823e90346835781aee067e0477211d95a740baf56ab0b46c0b008aff420d0109840bc10010bb0866242530253c080a080f05db817740ae8057e42ce82b5924928cee067381448234cb4105a74076202ec2b4d85a360baf42c022bfd0c5a85ec5a55040042ec215840ac415fa0bb08662568d8160118be862d427b017b057cc8b1603368648868fc10010d9886cd436728e9c19ee067d067f033d80d720690047728e7008342b5a5a32860a06079ea382ec219890b008aff42fd0b4390cea0c4e436ca33dc1a3caf9a080085d845d7a76b4306286cc45df2109819ee0568222d0d7e46bfa33f819fe06ce0348acdd837221b9919fc0681036701a4966ec10010828082e0b1b0703497821bc40e68418a19ee8fa63198b3a232364fda0e1a06f0039a04188a87413e8288c2dd8a3c416600c1aaf961b6e86dd436f233dc19fc0cff069301a401b3c2be6175f239d57cd05bd3c150415116f04d851e284d9869321a5119ee0cfe068f019f823d823ba09128541154d11ec3965062e46dbab21436ec78951ebc1bb81ccc4fda0aea2b82455f0adbca4041005290e2cb7219b09f60a0905d8433122ef90da48cfe037402e3c42aa333e08dc0dff46f30387809b084d942640132458fe209a0800847e475f81d281dbe07620763a1db40ecc876903b8a40ed0a420c17036821b491b4e924b467b833f80d020d1e034a01a00094205b4023b223b908b008ae040ba1194244c1fb9182e3f3a2acc100208fc85c605c7060d10b9c12260bf22efa19ee0cfe067b047b11f8c4189210a5272080285d944b781078179e906c08f310fa58d90826446f091e8200a17650e028703437701bc40e1a06f0039a0839826cc57651d64176509b284d848d3a25b80992421a080288fe446b011b0123c8826422111aa8200a23f9117c08ef022e82099123c84c802262afa82de9e3985b7840dd628c74c83cd4b07c58649d870eaea33dc0da006e106e70b10c588a852402db1d4f83312647d5f5c17610cc4a600436e21b750dbc867d067f033fc1b7e0d7e0372036780b008aff45d7ab010c57c16d82588a75d53ad833dc0da02600436ea1b7919fc0cff034803678175eac2205b7079a95f3214780a4074720b8a05c415f78170c58141df74e9e0477818beac14560623a7890d2729119ee06ea468f01a040d2a1cb2476b216e0e9f4afad0a481d860a4832da0a4832de16ee1fd20b72753e0a422bfe0667a339c0cb085ee0c7d06624663819b40cd805d84a18a28f817ee325e0d988d9e467b833fc0dbc0c5f4ea6863082ec272b8175e9d2523cb06624e6ea47dc3134a14c328b1e4908fd099f023f219894ef08b5f15e7a12200a5a075603bf01e800f440fbf03f083f1c0cc80cce13a5a97b1146e052312eb07e583b1040dc5658076e07630aec5146e05230291028fc0a3aaf0e1bbe377a0ec28768578112d6219b0e9603b02bb58969845d496a4176123d4198a0e38871d43770377c0e7cac620ee28ede03b809ee4767411f956962b390244aae80166eaeaa0c48317e0bb0ab8c103aa4b4c0a860c5f431826cc0329885ed09a905d845d38ae3040ea85430b768ae5c18be862456bd05d846dba1b752dee8cf7067f018901bac0d3e0677a17f04d3cae20331488b111dc15290a5851b2198e066d066f09004213818c2445816160bb295f80815849943bb486fd46ffa1c0127b686ee06f301bd00e84072403a0842640b0a866045f3931682eca1c050e0686ee037881c880e7c07340815816150cc28be726a704ba107d0401480c88fe8553227f832cc2ef92e2411520da10401437681cb8104c846d0b5d0ade023101615169e85a5463f816a0ffbc1351134e895e0257110483312aa04231e84d4467b812b41b6e1985062fa18c120500c370c1a219d8b2a433dce6541f19095a04ac22090d26434aa33dc0d020db703750317d4f1418c20a9485590a402142539361c0608fc88ff048f89ee1146e0a97029181488147e051d059bab158380a1c0d0e0a86ee037881bd00e7c073403a32b16873381d0c205677e254e8aa81155381db8561e8775546f076015820ac21554a87e403f32ac147c7c1e640f348f1f4321ab0283ee0aa94793c1da0554a079803a683c7d0f20aaca4463aaf98577085782002100511fc854a4328094ac0b6a8af7156c21bb80e7c0cbe465fa2ab80ab4055e084ca9008398c0744448f254490de204be037802699104c84ac041f82658102e8f1e48e90cf68200210050dda23344413212f8107e099604d323c7909581179440ba561c6dbc100511fc854a42eca33190ca0252b02daa2bdc4aea86ee038081c840e5c074203a408cd1123c9099025f0151808e00cbe44d3239f912ac0ddf071b0143114ec066a42e8819e13f30aa8416bd06c6553f8d8e847f215290bb28cc643b8aaa350bcc0c67031a018d80eba05e105e383e790fb0a4cd02300a3e10ddc0701038e024790a8c08d60a332a7a154521fb123543a581d9c85d95542a17813ddc19414774181010ac059515ed069d469f233dc19fc06d006e701b748af4a57c54ee1dc61bbe1c760c86187f43e4a962946c8a9a4546e2a4e0c4521e410fa207d803aa01f190c86a076080288fe42a521040082204520453812341e1e078902070207c1e2c877a43bc214e40c860a16438d238d90ddc0ddf037d01bf81cfc136c52ca0876847f23319546e2a454298814c814cc07e6525f87928200a23f90bb2aa36456381d601fbc87c94793a190c08c027fc472b2915472bc9ef03c6415295368079903cc01d340f34878e478fa190c0a72065054550c3f4fa30401447f215290bb2a7ca13e20a829157c055d065f21cf91cfc86ee06ef81bb40e020e66071b02479126e29bc0fc9a1431118e0b8e041321e55132c04cc026e02f3d187c139a080288fe42a52176553a829ea437701c680e7c0cbe465fa2ab80abc067a084ca8e18398c13f503a2224792a2486f1030001bc0179e84b902f80143109cc88c7026e226584134100511fc854a437681c041ccc0742119a224792132054602380a6f0197c8e7e46ef838d80a1888c70413210a449f47e62080288fe52f709f390e7c8e7e43a021bb81bbe0de60380839981c6c0724048f240ac0f2ca9bc02862231c171c082643caa2bb911dc10050bb284b9025c02f3d104c88de02661f9382a521765198ca99e4633818d00c6c075d02f082f1c1ffe8f9e43e0293340a720460050b2a3e11c6c86ee06ef81bf9472c152952baa95f14b103e7d0f8287fe0322814e452ce06460230023f90bb28cc642370a61411ec86fd437701c040e5c0e6603a10a1b9433c10050a9485d942ae852010e0287024381a1c110ddc0ddf0378837980dfa0e26038e81bc00e680712047ba2f3d194e0519451b2283c08500997041321370106e139611fc854a466321518151c54a60c860c7f03e6a843875f2190c7534100511fc854a549c210f4087c075c0206820781d7c8ea643a8a11800a72065009c109f105276874046f3037d8527a8af70aa7215290aba09ce4617818c10dba8cfe069f265d8237021d847bc1529197c8abe2a9d08fe42a521765525a865007cfa1f050ffc0539023028b0838d0a1682a52a4801eec87cd07cfa4e08499a28e5541f01bb84fee873e02af0cbe847f215290bb28cc65479a1858185c05e005e301ff91efea4cd0230014e451f086ee03808a395123c86fe43802151811ac0ddf037a07e4d1c6c0741025f01431197c8956025c01578134ca84c034ea1f0d19ee0b8f2511062a037e81ce80e7c287330eb054a547701f050a7204605137054a526684e0851ca86ee039f032f90ab4046e50c50401447f215290dda0701038e08eb1123c8546046b028d930e8a136080288fe42a521765198c8b7f02e083ad80f0c07a907eb01fe81fee07fd4797a1f310fac8f7e4321814e408c005a6472b2395d0e5a86ee06ef81bd00dda071c0733039f81c6e050c425c812e0179e8826464f811b00998990e514a091e4a4002358508e88f6437701bf91ccc0ddf071b289e82eca1c050e0686ee037881c680e68050c425c8329c5e7c10050a9485d954422155829008701438121c0d0ddc0ddf037881c680e3a06f0039a01431097204b805e7a209908d804cc146d046e0200a176511ec86fd437f21bb81bbe06ed073307e4d1c6c050c425c812e0179e84cc104d08fe447b211f511ac1018234505d94663239980e840bcf4329066a837887448fc9a2479179e866a430223878200a1529270424cd023e261d050a086ee039f032f9155c055e084ca73180e888a364378810a0abcc10050dda2334421408268200a1bb40e2a082644cb04f2837e81c6811ec8a2e142d283c541f252010e06988038b71c044ab1a804847f215290ca0046e0b0f0a09c123c85460adf2a0bd0ddc0e2e04fb9cea82a521bf40e74073e0c3a08e5c504c855a0cc1238638b7040142a528e5c0a8c200f0330220990abc04282aaf08fe42a523ddd0f8c853902300a0310ddc06fd038d0285909f88718437881c0c123c948030e308fe4380838b8123c9480027e0235c2a70285a37f0132330d9074443a321bc40de806f00382a5ef8200a17650aca07c942300b4e847f21529270424cd13f121cf91cfe86ee037881c041c5c071c03a101c80123c909902a302358157e8519429c89f7847f21529197e8cbe51c302ab80ab41099448f273180e8888d60378823d90a328718023009f786632426425b619aa197c8cbf484ca7398815c1c410e2486ee06f301cf80e8a4df21c4c8e2743770377cbe9417610c3a8bbe48400dae923187ad82eca2f1924ec919c3b342cdc4f248cfe033f01a380d20069a034e034f80d5a06ba06bf036380da406e0037201351134ea7a00318211f9124c0b8f05c7218b823f217610cc485ed05df217f0330a84c00261033dc1a4c06a0033682498be141ad80dba06e8062fa18c14ef8278a467ba77e82ec219890d3a1985026a217b44efe8cc7033b019d42e246532247c198a08fc9f700cc50662461b814d8239e333e080085d853b7a1294094c07a007a782699490099060cc4a754081b89d9d0cc80cce03f2a148d2f649d550a461dc608886fa20e028703437701bc40dfa06f008d108f78366036dd2ffc34990d288cf7067f036dc0da49802481497160a94a5ab13a6a28dc0a58103713a5a5c583b002db93a3419890cc80cce03c8a14892f649b554e7e85be03d401f800fd40ff64ccd2739429681e881f6c0fbf07e3a5fb847f215290bb28cc652e2a28fc0a3a271542e0017040f520fd603fd03fdc0f9887d64328011b80b5a872e472f21cc10ddc0ddf037a01bf40e7c0e67071f0467d157c0556065f277b9146c86422c17040142eca18a84df684120254812a81e8c07aa07ab817880bc8079e479fa9b1c0ca0046e028d21c710e3a86ee06ef81ce80e7c0743030a9df8847f21529198ca6e91337a14c814cc0f8f43e8a92e10ca0046e038e21bb80dfa073e08cfa2af89cbc1765198c85e60633818d00cd2075d05e383e790fb0a6c71266811b8233e8dff4380237980de80e7603a0987b881b89b284d9826ce1337a3f1c4d901e660f4426c80f19052d1364079287df83cbd0a44971611fc854a466329acd0b7c05c002e083ad80f520fbf03fd03fdc4b8a851d03eb2194008dc05ad4397299e072f41765198ca6a045e70319c0c680635031b019a40eba0fc707fb093344b8a8a3f028e83e790fb0846e49a9040142eca9a29095204aa074f01e881e8c07a803d509715147e051d03cf23cfd0ca0046e028d21c751bbe07020a40154e847f21529198ca6664296814c814cc0eae03f001f884b8a851d03e8a194008dc24b8438e21c750ddc0ddf037e81cf81bbc0e6708d1040ac24e211f24ccc8fb603f501fb04b8a8522051f8147448d43c9e4ba2903712fd89715147e051d131c22bdc4c82246542a5217650eb805e005e303eb90f9a864302300194008dc249a5266814e811ec9561437ea1c0112ac06ee037a026990e380741025f032f9155c28da0cc4869d469f233dc19fc06ce036e82ebd3d6818c208fca60c46dba1b750dbc8cf7067f033fc0b840d2606bf0367809128baf424b017344c1a858042b303a580ecc8401447f2190c08c00b4f472b2395d0e5886ee06ef81bc40e0206fa037f0383c2900091e423ea23d9226888370427887683f9243b83312317d0c60a6034369276b519fc06750374123e859b898000fe497f24bfc25c1175f06cc4b25a5c383ad246d83ab01f852efc97b823441e394815a39990e6886ee037881bf40e06148047590de74a349dfa82ec24e8d0d6886b646b7233dc19fc0cff03680597c1a7c06de0cc10bbe8c8f01f754bac13a3435a21ad919ee0cfe067b23f6851f814741f1ca4670fa1220b2085103712e3a1e450a4413a3435a21ad919ee0cfe067b23f192e2a14883b0c46f84b7c2ebe0bb0a42439bf06624318219b4e7c4198932402075520211e592d902d3d118c08c7048f28cd1104c842844e1040142eca15b815bc0bcf4413215e89cb411f911fe048202418247c48148a370291028fc0a3a076005b70920049ea0790478fa1e300f30079203cc83c9c1e5e074d4b230e6603a1040ac8534100511fc854a42eca19400c8625141295895944aea86ee038081c201c2e0721039708cd14a70891e42060151808e024fa05af212790c080af6422704cd847f215290e34073e065f232fd155c055a02af08e18398c050c448f225582a2484be134d0401447f215290bb288c7129c21bb81c4c073e065f232fd155c055a02af019e82132a3860e6304fd40e86874443a2a24791bbe06f106f3011c02a248709037801c480a328600041322838179e89960214817c009b8049e4273017340f1c91b9175f0401447f215290dda0701038408cd1104c891e446f810a40a8c24fa093d0401447f21529157c0559065f21cf91cfc86ee06ef81bb40e02072e119a238d8123c84be023801270134c8b5e44ab02158fe1c100511fc854a527ca1cf91cfc86ee06ef81bb40e02072e073308cd11c6c091e4815812f80a8c047004d32255849f40b5e5053a15e00ab27f0e0ba01e5a0a948cbe465fa19e8a99c23f9198ca4e645bf817000b8207d643e62194008dc05ad4321811800e5c98e30b4d05d94663293210bcc0bce0633818d00c6a0636033481d741f3c87d85266817144992046e07f3a118011ec86fd489321bb80af0072e0b5d054a455f05201255032fa4966176211fc8cc6459b8918c496c85310299029980fa28f8f432181180142c871a437701c700ca0046e0a3305d8525189195495486cc46cf2909019ee0cff0368037380dbc737e0bb08baf45c7873e12590a45142ed242782eca17940eb805e005e303eb90f9a86430230023f90a94862a0328011b82c3c08f6437ea37fd0e0086ee06f301bd00e020e2e038e07e4d1cec0741048f212f8197ea33b44d3218550ab4558a0d3a8d3e467b833f81b9c06ce036e87dd862fc51f808c01e394815a39990e6886ee037881bf40e06148008fb191e03e52919c7d3c1d601f4c87c9423705878aa743a580ed490be080288fe42eca12a009540e9e07a303cfd0f3c864302300285d0e348e3643770377c0e0206fe47f3240f43120317d0db886dd436f219f419fc0cff05c7017140d720d3e06bf03678175e85cd121703b180ee00ede03b501db8486087de47df21f451f1e86500237015d40c8623fd3d8f0e960c8f0ed68200217610b008aff456b217f4106c269a48480baf42e2a41d82ec21b391b3c8cfe067f835f80dbc7396080085d84e7c236dd0dba8cf7067f035d81a7c0d7e02c022bfd17be12d70ae905d84e4302ef918be90ce0da1066248df02ebd171e1cde503aa33dc0cea410e0ca08e1a152c182d062fa6170318440ad0aea0e6749380b5e8a400247911ac23da1a7c0d7e026a2269d31a0100208008690069f023b908ec84d444d3a1064a9d411f91a3c06cc23610489448fa3328693233dc0d3a04d44c2109a78330a19810c9a125426a715f820c515f827ed06fd4841a3d48afc049943bb485d9437ea37fd0e0093db4377037980de80742070f01d04213204d9426c2729433041005216817660844205e080084230ae9040044170ad68200a23f920c48b77073321cd10e6c86ee037881bd00dfa070306f385200123c847c423ea11a886cc5e3c200c16e03bf478da184e05b83c6f06cc4367233dc19fc0cf6069301a40e59411f90934092f3063109f08010400423b21601084c54d246d63b5a0bb28cc64315017c418fe0615430002ffc2a24871d471f2377c0de807430398019a90ba22d7a0a9485d94663218a80e0287024381a1c150ddc0ddf037881bd00e74073e038e81c600e8c1099065f2190c0be20c7f04fb818550cd4860005470518847f21d800ed4076e074b03b181dbc076803b101dc0466607714613816e020568ec747332399d0e688735429101714403611ec03770377c0de20de605c701cf80e3a0729038181d100e320ed7448f2426446760ece510d01db10b32057502e808a3919ee069d4443054a4527a33683600b0f82eca3b785e7c151808e0583e41c223fa0a4889420a94a273451b82adc0aa822db421608b940ee2852a0527887f8456e840042ec21989461885de0318818c818cc07ce47d7a22b80a68050346aba1ab119ee067d067b01a300d5c0d1f034f01ad4299a1eef154d05d8514301714403622f507e781fc40eb4078307f387bd01f4e921605c70886818be863045c7881d53298854002f685958d39423f90ec0076e074b01da01d9c87664457014d00ed88b8e02ba83b5d15ae0599114e85828200217610b680edf112821294094c22ca4268a183108bc3b590b6c040042ec28ae50b6822d04252812981eac2119459505d84331289410c6206320332a2698200215290bb084a504a781014101e0f36429401e75115c05340280a1ab10cfa0683068fa125876f88ad00a948ec7452b8771847f21529450c05c5100d847b00ec0076e074b01da00ee2852a052781d991d9c88ae029a02e380ed88ed742ba8166439348722437701c040e50091e42e808a3919ee0d1e035a0239d154c8464053f08a1cfcc41b402278221a062fa188c44a80596422707658200215290bb084a504a781eb10a540a4f03cea3cf90a68152e46aba1ab119ee067d035a82a990a8048da4420851e076fa265846f815e03d8e858542b71c94825a812d0859416d00cb4953e4ab98dc69130a87f944a085b60f49224603b1089401dbc076a10f881da00edc0ec603b623a580ec022531dad0626246d057503b8089303b8c16d0449286cc50a612c78932854183e6688ea0cc485b410ffa0ff83b10890c44843b5a0b6884fe0ed0077143b501db81d8c0ede03b81f6a82cc9e3d8200a23f9393405854a93815b815bc091e4e4a020990ba008df0f63a31fcffbc33190e4487244377037980e840740084c819810cc2864d25cb05d8490b0661426da863042f686560c99410010dba8cfe069f0269d26da84c2026085bdd12be205e4410882a19ee067d035401ab0fbd44250fb741da00edc87f216be21fe4292016d80cc48fe603d2084fc426e8cc742ab05b6258905b80ee30662509e219940ce40cc710ac01d8843e6852243dd05c510eca1ee90f223b180ec049be1dac8771505203b78272a21e143b503b180ec00e963eab0f3703d903bb8fa9c3b1d272a150603b507e7c285a0760074b20d6823f2806c23d805c2024802498171c2197467b834781aae06b406db836f8346e0aa6462fa317922788c16061781b450da48da6433e833f819fe068d0374035583efc0771505207eec40600ede0932886a5398221af03ad01e0cf6fc86b41d2c7db2080288fe422901150e61c1529198ca1994fd3a7e890ca00643065fa1cf91cfc86ee06ef81d081d1e066a484c9f9483ad01e0d0c0434d80da0113c090b0862c0cc48c5f50c5018980cec0624026290cb8c169a7782ec2198918be8630433b0653134e485ed067f034f8a9b410051a3c0d57035a036dc1b7c1a370473a2a9918be913c460b01b450da48da6433e833f819fe068d03740355808d29f7e041f87eec40600ede093287304104ca15c03e523f7d0c8608c702b88b4f8fd122b780c8608c7169f05b4029201d8808fc866250a602ebd39ba8cee0493040ed22842a9a0cc486cc43672367919ee0cfe067f81b400dc806de081d832d919cc317e0c1805c5100e1e46907488491133e0edf03b8a19890b6805240964084b041fe86cc467b81b401b9c103b4217040042028203c246c8cf703410347810cc48e2080085d8507d08410421485b4096408449094a04a6079b2183009a4869d469f233dc19fc06ce315f0662507fa1b3119ee06d006e704c7c3b10333e0f5807b942e28806c23d811be42030524029107b98c2e84d2907f877186cb1f6e83312149025901f7345c7916d82ec219890bbc0631031903ff91ede85b40292019691b8c86e6467b81a0419ec069208f61238832a882901dbe838a09b084c902641252899a054a876f20df838081c70aa3c54181d8c20aa43b504994285a0e9603b0049bc419e3b3a1b9c86e8467b833f81aae06aa2555054a42eca194029ea20c4065fa19810c82055e05e7a132426c4100511fc854a42eca1cf91cfc86ee06ef81c041c5c071c071b0247908e01512428ca1320099209f7441322f3d0c861e2b4463825d80ab014320ec4209a42910ec78ff6a540109e07e6211fc854a42eca331918ce0634031b01d740f121fc20fb10401447f22e9840442030059b87eec40fa8452022a03c3c1ddc878343bd23bdd3982201b03218194023d80b4e42d3232fd40ea8ad7073f233581bbe07320b990ec7476f049942a0c1cc10ffe83b391d2c81a60cc48ccf46e721ba119ee0cfe06db81b4822781985031826188c1a453d40ecc8401447f215290bb28cc64321832fd0e7c8e7e43770377c0e020708070b81c700e840e36073783a3c123c9099023805449407e1ec7442b01810104c8bcf4266a2b98118e097605a7a17d50a18867002ac87ff109e0127a0a948cc642e8819a90b840b8f091b229d80ce28cf70617836dc3f160630460b18348200a1765095204aa074f01dd40f54079e479fa194029ea0643028c2503c65fc22b80a680b37100e8ec7859f85ae85c79fda88f6233d90cfc8680467b833f80d0206b406db81a500dd00da7089e1f79847f215290dda8dde437821bc90ddc0ddf0378837980e7c071d038181c640cc0891e44fb82ab895141940767432fd0e7c86ee03a104264dbdc17650c821c9405e7a2bbc28f68585437a02cfc0e602d5e11fc85d94328053bc2a0086ee039f032fd0cc08641084ca4d4c179e8743448f22bbc1bbe0470072f0b5e83312333d1b9c86e8467b833f80d3a0d57035a036f80cfc06aa0553247b013ec1ef14281a257831ec239d143c2a9a0fe287fd461387b68fd4850c865fa1cf90ddc0701038e024790a8c4a8a080288fe42eca15900aca075803c081f251f4c86430328032fd0e7c86ee038081cb8123c84700b5d08c7104d061e25b707d547d307e803ea417650c8472c21f2c8f974f999c9a8200a1765095004a9079fa4e304d7c35f82c0423f90e020708024f091e853b0671847f215290e02071c048f2151851b41429270832fe0bb08c5e45f706308ab98db78386a1c390ddc0ddf0717038d809f879361c4e04dc09cd06624667a18f40a8009f60a070630462fa2e38d1e41989175e8b8f239505b4081d87620e6ec2498239e48da0cc48675173d074a0fafa7ccc171c0ed7456b81db10b32793e165c0b2f03b6278f876bc7d683bb47d650d988cf70368044f0fa9c4994a4e47d44fa9c4994293811a20f1b149c1d8f13a93ea5126f1d8f124b0f1b047e460b01820227886d04368a1b491b4e8cf7033e833f80d020d16068f01a740d4606b0035a0363c1b6e06890697034dc0dc40dd7034a01ba00d000489424b1f2d839121c910ddc0de603a101d00e5dc17083e248b2f062b817500bac1f22451f814883e269dfa0ecd047e4f8e02a99125e047609329f13833122a5819bc0ccf42e4233bd39640c8e0856846883b0c49940cc491a203b0a148823641eff0553214f814fe054302a083b39199e87654336831790ca00623298d0400423f21989152c0cde0667a17210b9c1ec4449707bb0473c79a83d6c860d1dad04d148f305018be80205d095c13463dd089ff022c0565c268c1001116e85384201010640c381354444b213a862f47b70553411f90bac48de0802847e4331217140b84049005c78239d199e863d0e608150008d289f6041f8140c104c87ca420e810700c862d3e197e8b5e498e873e820021989154c8936466f0119408cc0ccf440ba325828840cef4268a45c8262c7accf3bc42f04e7c19b48f2c3b7c0e9407620f560ed68553233782e447a902a5416600c140c0f05b3840dc1d7e0ecf03b49ea3852b94258a98a1b410da286d24ed6a33dc0cfa0cfe068b034780d7006bd0346835dc0d2806e80f3d0100108fc9e85447f82e3809201238423a2147808d28402021302b582bf4100108fc8489424c011d908e88520045ba1008083405740afd047e4331217148e9c3b1d24968c1703b0a10050a94886f021a829581d8c0771476f01da0933424fc094004a10f2b81d881dbe074a075f879710da48cfe034a01db41d9e45aa3cb2924b43b4953187b321ec4a98c30580c10060d07f301d640f480782380705993c7d05750b0505c43a6f054a429c8259c285411b88cfc11d924700498091309ee090b1cd1863b81168196e88ee437321a04349415d415ae160a290077320b3205750b0d054a4f0a85d98efd149c8200a15290bb29e2b0efa242650cf40742498181bb80e1a76d2080285d9439f276e83a0414b014ac1ee60a9485d9455f01574290087014381a1bb80de2070d039f01cd009b284d8433027294330c7829157c14804380a1c0d0e0a86ee037881bd00e7c07343b7d1dd9084c877143ba005d9437e81cf83b9886614381a1c150c840640037881bd00e6856620de090fc3b8b10993bdb1d273a810661495414808330a72bcef7411f108fa88d7023695db8ede85d98663219810cc2864d0320066a8afc049943bb486fd438024f6d0ddc06f403a101d042132066043268327892ac5734200c1d090e888746437701bc40de806fd037801c14ee641bb80e020e660ed90100511fc847c423ea22f808ba477e085426be0bb286ed46f3a1bb80de8073e039b07384330c19810cc28c9e2b8b06ee06f3039981c3c76d2249613a91ecd04d9485a04d8838021bd0e71c3b780eca943e1d9d06d04369233dc19fc06cc034a12b582ec22fb891ec17610bd20bd609c5040042ec21294129c040520fb08bf022f12318200211f90bb0840a040b0227c08a00bbe423aa4a84368430dc91cc1e350b7a1ee60e9885bd0ebd077242de878a83741ca485bb878d8c5806628eb9076011b6e86de467b833fc171c72720cc48630462fa1864390c86240667a37390dd08cf7067f036f81b8c06d220af06624663830d8257418c208fc85d8433121b750dbc92c8467f033fc0cd806e406cf01961175e8c97424c818940bf8277a08fc866246c781b301b6e0baf43182317d0cda067502e42333d11fe15711b9f0b6f0f2905b90ec305d8433121b401b9c1ca448af0333d0d9c99244673033f817ae06e40cb107f442dc879a8292016d83fa436dd0dbc8cf7067f8367890d417610cc49cae05d7a74c090d416f016ec1e5219ee06bd06db8160115fe8c5f4567817e80cea60d20b7405b80f290cf7035e836dc15fe8580462fa17e8159e721a16ec3b5a0800847e433127421198e066d05c7818c10db886dd4964219f419fc0498068b81a401afc047442c02106845bc100108fc9cf846dba1b7519ee0cfe0346047950d200d7e047f8124015fe847442130469823f2198918be9c91033a8333d1b9c8dcf467b819f41b1e0d9702e4223fc5cf433190e380742088605198846874482c0217b03184176527b68640032115988e4c0bbe86e718bd82ec262bd19ee0db706e3018c118be8cb7465b22f5c0bf2721a0bf42bfe237c0baf4c57a62d531220cf70cc2963b83312373825108542199f12cf0a950cf70693048982d2a2b5c3c2439591cae86ee06ef81d081cfc10990330219850c82725208fc8662424901630e4943798ae3411f923884726179e8640260706cc43672367919ee0cfe067f81b401afc06de208905f426ab066248e58baf86dba1b7919ee0cff02e2017141b3c485e0ddc1c6a15ae61c220582bfe0cc48630462fa189091f417652a0c4c5a0cda17220bb0866243182317d25680c360e43218900bf40ccf4b25953c82ec21989177c98344368219d494fc2f3d187c0570032085f5830c830d88ac454d840bc18c1275016360b120b6f0dfba18180c1a060c060b018201dbc0ec603b00717431188ad70e29252010e02870343fca1bb80de206f5039101bc00e6811a235bd1c5b0a401c528380a1c0d0e0a86ee037881bd00e7c073403a31bff8e242100511fc854a420801148114c0f1642960568447b415290bb086624e078709c380a07dd07e701fd10fe00bbe42960519d0da086d14369210b019ee067d067f046f80d6806c606c78365c0dd005b505d7a4c7137f805c8433a8641cb3b411f90bb0866243d103d1c0f500bbe436821b4919ee0cfe035a01b181b1e06cc034a01ba00b6a0baf4dfe0172109128cde024d0aa682ec224fc09401c034e02a1e881e8e07a805df247ac8b541dc537f06fea0bb08fce0818a47ac5df415290bb2852c2b4b131c45c79a3982a5214b0af346fc02a54649d206e1a6c457b82b5c1d9e07693791052c28fd05d94815816150cc286604320818085e7c152914ee045e379306624667a18751b9c8cf71b5d08fe42cc815d40b068722437701c04dd2419890c608db7436f233dc19fe0dce06b706f39198e054034ef06624667a14d4154c8a7f246d05ca092b1b99449f045a91a4c8cf7034e836dc0c608c2f0dbba10b00ec00ec6047f215291dbc076c42cc86ba5156c05540557815d40b0687224391a1bb81bbe0701038401c401c4e0e4f0dd12110c08881a3242e8091e847f22739164c84dc42e5024790ba008d70227049e83b01b90861f0bcf82eca18a80b068b0e45ff840ac0be2185236e48cf7034e81ad01b5c0db703182317d0bb099580d1ca68dc0c3a8dcf42ed017b40cfa04d2436d011f92c4a4b52198c874203a4133b8835148082ec2661409a8997402f69932867b01a301a4c0d36035001aa00da006d406e703b18db3c29f8553411f90cc49b1208df03b7836541b2d48d1237790de08ddf037881c740e881b440667a65550db886dd433e833f80d3206ac035c836fc0d200d3e06bf036380dc804d444d3a4b4d34ee89262f9d054a42ec2331919ac1974433521768339886dd467f034f8134e84be0261013001d9c876542a2811b8194c28da1a7c8cfe0b3a1a72876f06ca835d06bae0a9485d84331214b0149c052903b8a3b390ecc9b1605df265d012bc0c760667a13510c900d3f432ca33fc372c17610bb419cc48aa13748331210b035a48cc7033123b7835d018b0447f215290cc486dc436f219f419fe0d6e02e1019b019bc0b8f091b22a99092c0a7f04fb03b392c460a4e03b32118008fa86fd437f21bb81bbe0701070702479088844d20ed8859902ba98888a4021c050e0686ee037881bd40e4406f0039a01db1080285d942cc8160d161c8576057702f3d104c8be602219117822189cf82a5217650cc48cc64667a19c81dbc1ab4455f01564290087014381a1c150ddc06f1037a01c881d1c073403a3019a9187e05c90338a1910179e8aef02c1a16643b646a0818be86dc436ea19f419fc06ac06d7836fc0d080d3e06c701b900800847e42a5217610cc49a774969a2a580a80067402a10124013ec0ece452706a35082c04d00219220fc0846186c02ff01dc5177c8bde0cb305d84269254d80a0204c542ed018740c7c148b0b6b057502cc858382ec219890c480676067302ef934e48cfe0d3b818c117ae69ba08fc86de4969a33fc1adc54fe08fc86b603649885849305c886c701b90b5fc11f90a9485d842eca1989339a1a2643b4868ac0c608c5f476b22d98086218cc467b219f919ee0cfe068b0355c0d680dae034a01ba03478852e052f81df80f4407e1024101990274687e5445b01875127c052c0afc017a017ae160045e7a140c193c0f8e432193828331245a80cda06624667a11f90cc4867605532249896a4100511fc86ed038081c20104c95e8123d0db7467b833d831983b5a0a9019e2080085d84331268750ac2056205db03f393142409a0bb086624cf2818c118be9a0b42ed0661517ec0cf704d3a34980d3c867d06d7818750cc8116a3399047e42a5217610cc499740c99217b417ae04d4434ea1a7919ee067d0346034980d5c06e1035601b20336c893e049f812800a9a0a9f08b5240c514be07e1066702d980a04064a03f2a3e392a98052c0aa707d086dba1b750dbc8cf7067f033fc19ec0d26069f035f81adc04d444d3a6749127e04a00818a6510337a5bde274619cf0ce40ed68200266342ec410b0cd4c19890c608c5f4336994c82ec265d0326498cb0cde818c1336c85ed08b52135130ba349a1b6e86dd467b833f819ec0d3e06bf1934823f217610cc48630462fa17b430c484d4433b034f919fc05c8435b153f8200217613338856102b101f680bb80fce481321af519ee0d2608b5177482002176132f68ecf0cc00661519ee0cf60cc421b7519fc0d3e06bf01351134e85fd02618205d1dac8836204d06624318219b4caac17610d3a0db704d3a2fd862fc176122d492a6469322fd8c3ec176132e819324caba3b3c22d496641a4d066246638199032b0063046dba1b710dba8cf7033e833f81a4c0d360354035980da006e106e701a641a7c0d7e06c701b9022d404d444d3a59f9152c5fc20cda198a0bb085da2ee905d84331218c118be994c42ed06189199c06762dab06624aa3064c90c3a93a30312036b92c96333e080085d846dba1b7519ee0cfe067b034981a7c0d7e0818a4de5134e85fd02618633481344de53258269e0bb08bbe4b7b81b410c608cf73103040042ec2257c17be1150102f047e433122df8c8bc1b352a88367a0cfa0daf0c3b0662466399128a3f0519d205687344afc21bc40e0652020cc49903466381990320c047e4331219b419bc0630436f24b2119fe0d6e06cf058285534455823f41989127e12c831610ecf0c7f2128022d498831a4d047e42ec2198931c48cf7034e81ad01b1e06cc06d7036dc175e8630462fa17210c3a86750493017680bda0ccf4553213491b9e89d6033e81b6862741bb872b411f90cc48dce0667a62f4175e86cd46cf2367d0cfa0cff034081b200dbc0d6f02e42317d124c473e0b008aff4427020d840bc55e0200417611b1e86c84365233dc0cfa0cff067b01a780db806d809bca18c10bda187608fc86624667a47950cea0cee04930427062fc1989315e8cf706db862690cda18c21b9c047e433122ebd31220ccf4c4a92368200217610cc4856102b102ed80afa86be46bf219f419fc0daf036e84c18318417611b5c0db706e304b24318412680cd8167448980cb78331219d419ce0c5f48a20cb68306818303fa414740a461f662c00921c0b0706440beb153f0b910675189d05c8467b8d8f86d7061d8846902b851f814743e3433dc0d3a269e0bb28cc643150319c0c6805e1030a8cbf8200a11f1083823da11ae23da0b322c3a0e180716026709e78200a51f82bcc902b473321cd90ddc06f4037e8379c86d417610bda0618026a2597d19ee1a76080085d84331219b430a484a507ab01351199e964b0d3b06624c258269d0d3a8cf706e703b7c667c176117ec09d60c2281351305e1a760bb085ed076f98348200234991a4e8694467b819f419fc0d1e03468359c0cfc13e5040ba1064be84176122dc198a19fc1b4a08ec9530175f0cf7036c8c4e8200217611b6e86dc436ea1b7919ee067d067f033fc19ec068c0693034d80d4006a806b301b400dc20dce068b81a640d5806b906df81a401a7c0d7e06c701b901b3c04d444d3a40dc094a17ce03a505fd02f760edf0200211f90bb086624667a48d9171e05c4024d024bc175e97f04473a1064116e881744af1181823905f5d1dbe0ebf0200217610cc48ccf48c7848d9171e066c02e20150414fe09f60b1185f750bb40bdf0262a213815fc5d220bb08bbe4abb017f40bf80afe2d7f047e45d7a12681dbe0ebf246d0742073f137c8473a1440234c19890cca0cc7033a033b80a86054202a002ebd2f4417bb03a501761136c17b205df217f4098617892f6d0400423f2227c08a008e70ee5047e4244a5ded092054e60800847e42ec2176817be0bde0262a1964101c084e021281225204c05c502480239c2dac100108fc85d8423905e50177c84c545ef82f78080c080e0427040980cb25d2a0bb085da02fe8130c0e945e3208f890d80236082684db05e241d7e5dee0800847e42d802d9815fc863d041b0205d15ac889f022882c5c217c050312cd0400423f2205d091284ae02e2818f8b5fc100108fc85d8433125cf114bc07690ba2236dd0dba86de4b7ba33dc19fc0cff05db833d81a4c0d660370834f81afc0d8e03720367809a889a7481b8257c17be0bde040ba25fc0982084e081305d210ce80cee02a181964175e848942e285b58b2fa15110b8816752c23066243182317d0cec1628481b819f41b9e48fa080085d8433125a250ccc0cce066385b552e3e9028430e036dd0db886dd436f233dc0cfa0cfe067f81b0c1a7c0d6e026a22a99094a09bf08c7a1584158c16360ed205d8433125bb42dee0c5f433a85c4809a8869d467b81b400ec42efa0800847e42ec21294177c86d04368a1b491b4e8b8e067b819f419fc0681034e81ac00d680d2e034a01a00134e8aa64244a5108102e8424021289368200217611b6e86dd467b833f80da00d3e05df2129426a411f90bb086190318236dd0db886dd436f233dc0cfa0cfe067f81b000d6206c3069f035b8161e04d4455322f7c12bc058d42488538823f217610ed216ad45db85af91b6e86dc436ea1b7919ee067d067f033fc231e06b1069f035b809a88aa644af0249829c419642dac11f90bb0863042f6813510d3c8d3e433e833f80d9006b6055322498166e17220e140e26025e09cf8200211f90bb086624b2a25825094a04a604a78203c19ee04d4434401a301a4c0696035701a791a7c867d067f036bc0d6c06dd0553218c118be861d4673019d40c4c0536028901225112c0468126d04004b25059bd2ce88cfe069f01b4809a889a7425201da40bb0866245df218600c6086de467f835b819bc2a9a25a016d60cc486b6036e82a990cdc18c20bb086624b29059a10f400f4f05db964d82ec240dc2ca8965f467b81a741b6e04d442f6863082ec219890da00dce0667a4e8d2a2886b642f6833f81a7c13520bb090812c1305d8433121f680fd20bb60667a582519ee373a2c9007692c77040042ec21989094a07a007a7813510d3a8d3e467b833f81b9c06dd2c5305d84331240dc2c640bbe430c818c12a284ae60b8c333e0cc486d04369233dc19fc06b406db81ba02746123a0c6106da034f01b70ac6c313913ac54fe08008d170356158a84ab8299c28141529157c05560a4021c050e04870343770377c0de2073e038e81c60b07c11f92b2c582a0ca00519465f2190c4fbc18005e7c12685d7c1a740d680dae06db81351154c86304270061d853f8a268200a23f908fa847c445f8117811ae046d20330401447f239990e688736437701bc40de806fd03818379c08fa847c446b811b42b92247a08d4044c093d0401447f2176528f015a1023ea11f1117e045e0413211a8ad7c100521d023fa0bb286fd438021bb80de80e6603a101d042132066048888327c5e7c11f508f8846d0ae221170413434992148349e0e48161a0c842f3e080288fe446b811b4123c95b5104d046e03280553808f886fd4377038b80e3809f70a3307014382a4d4d0ddc06f4056f93b4848f21c050e068705437701bc40de8073e039a01d18213206614320831fcacc417650dfa870049eda1bb80de80641063f8399828f62f3e0848205e0d9886ce46cf233dc19fc0cff036c834f80dbc09a7462fa2758627414090a068419116d0cf719ed05d9422f011f50dfa870049f621bb80de80641063f83998179e93f628f706f0104d085e26eb0b160b010400441b0966833e867c867b836585cf419f41b2e2e7a082a205e0e0686f1037801cd0271013f625e10400420b04b182812140d083212c620d840ae12ac04600321814310e348e3643770377c0dda06fe08d1047d82a5228d9259c527e080089a7420b04d282002205d12cc54da08c006432a930512451321304467c11b80ca050422a24247a0d6a8d6e433e833fc1b5e06de030e863084930aa682da04b6032d41af4162c15f6084a205e08d2239e1c6c91c711ed112a08010cf71a4d0ace102f13f52057046d104d13080bb1112b0d21086611dd054a451b814a80f3a88ae0a03091e4997866a8380a4d4d0ddc056e0391039580e62073e2689051e0200211f90bb084a604a781e801e9e0489453f81198288c4e8d227842c20a94865002a3011c051b410050a9485d9427c0136509b0898f04c7125282a523999260686ee033d1337856f0826847f21c041c2e071c03970247908e00a3645af22bbc0af0133611fc854a455702a380a8c132d123d0401447f215290bb28cc64a56a1cf91cfc86ee06ef81c041c5c071c073301d080e900e36048f242640cf004700335228d90a328c7f04cb8265813ee8bcf4413229d812ec08c70a190701123d04c104670a27841322338104e205e0b842d3e08cc289a080288fe42eca52b50e7c8e7e43770377c0e020e66072b824792964899704cb02f3d104c864102b7011885a7c527d273888c60321815b85a7c1765197e8660463f819042132930303a1a2f3d1bbe0aef04cb81ce4302c18804e7c38b80e3809f70a310401421c821b8413410050dfa8dff49b3a1bb81bcc056e0376838780e480585426ca15e012de209a0c18052303182451032cc1bb50de086ee037881bf40e0610cd447f247442a5446891bce946928f10cc643a081d18985c15290bb286ed46f3a4e55215a86ee037a019e40c98073e039b12e488d12379d24ca86f4039b102b82a52176528ac84a2046b8502d08f88641063f81bf50e009303037701bd0179e874203a09321847f215290bb294484320831fc26a61303048f22f3d0946045e064f0442823ec23f90a94940b455f0128c9eec50949c4412b0095c14e20a380a67154d054a4237019400a8a04c6051b21c710e3a86ee06ef81c341cce13f627150b66060b818c1228819620e1a8e1e49ad21bb81bcc064103a101d00853417650dda86f046f3a1bb80de206f4039f01d100e6c109909fb01981272a8661432612e389c42379d24ca86f4039b13f689c108f68963073e86ef8702829c0aa68381891e89ed841b49f141765198c93f509fb04ff10ddc0742084c819a90c9a1325097e12e1825a8bcf82eca1c340e7c04d9465fa12d498b440902ecc33191ccc8734437701bc40e7c0744084c84f8c335417650dfa93db437701848183e494224ca4e220982097f0a89064d197d0401493284f6c86d440f493a429fc553419852550247a0dfa8700437701bd00e840741214d095726b7054a497804f2908bc04a3023ea37fd26ce8de6025a938b847f215292782891e4236826380af0089702511115847f2152925e01274448f23879094408d726bd08be025c0143108fa91c71c6d0722039f01d180b0a909905ab066083b9210e83bb44e290e4a86f41c3f043a1d8f11360db908be104d1080207705150a4b0aef0b0b047e4331214b814bc2a9a14dc2a9a0c7805350a0705d9473301ce0179e8aef0c0b0643197d047116bd0cc64376a1bc10ddc06f1039f01d100cd49099266b0650264b0e1e09b3054a427c135c8200a21bc086a209a12ce135a1cfc8ddf1c6d06fd438021bb80de8074203a08426465f441ac866c33dc6eb4100109a884d24211010c440bc100109a889a7426181308102e84ae0f8d11ec09a90401447f21148114c08f71dcd05d9437ea37fd0ddc0de6073303878179e898f09b10de606ff847c826304d8853384e282eca1c35264a86ee064f125083018bcf843f89c682eca1c050e068705437701bc40de8073e039a01d1899141761177c860e4368233dc36ac16150a948ba6032081985197e867a02d48173099c419e03354152909f21d920c82169218fe073e0cc30c7f0cc30e664981a1bb80cf4073e0cc10746437a0705866321c050e0a86ee037a01cf80e8c12e50cbd070d496f8e1e8236047c85e7a426497142e3c244c40ec22781ee60ddc1cba0bb0866246d7036dc18bc85e9260d0c9e179f05d9466321c890e4886ee06f3039980e84074005e7a19a92132064c0cc1060a06078bbe8336861d8963070d88fc05858663239990e6886ee037881cf80e884bce08028660485681d011bcc0e1e026ca1361096842c62132066a4326866082eca1c050e0692c1437701bc40e1a0734026ca1361096a418e18fe19aa0cc28641179f0c9e0cc112d5179f05480cd506ee06f301d080e80429e0b9219c6199e8543126d112c175f084e134d12c60dfb04b509b30d8f0b9106dc433e81b202e44325c32cc1c710e3a86ee06ef838fc0e86427620e818761b6e8cf7246d06ee0e390462092b0b6e0fe9062602a104ee8200a1c050e0686ee037881c340de0494e0cc48db7467b817181b9c333e22d42ebe0c324a9e0cc484f502a902ebd0cea0c4e4667a1b690cfa373e13ec1406171c4796249e1c060c1418c20aa4116a49500c5f85c7048982380519867b8d1e88670d26885a8baf823aa23b90842205e080085d846dba1b7519ee0cfe067b01b401afc081745df210b8181e0ae715ff05d9484582f3d09b290791ccd0662435001a981b9c04da0667a189827641989161e858a036021b0519ee0cff06db81ba418bc8626199f0b0f467b86c0826ca1361131e422e157c19821bbe397a08028ed643b8a1da00edc0770074b010e410dc08264376a1bc11bce86ee037881bd00e7c0744039b01765198c90ad484c832780c9a066145e7a31f8335445ec4134209912de2f3e1ccc2f3e0ddc1cfa0a9484f8027c87ba876b210e83b0c11f90cc485c605c711f082ec22ef90c1c86d14657019f41bae33be0cda333e17de33be0868840210cf0c36199f0a6e09c5047e424808ee823f219891a4c0dce08aa84898200a23f90e4487244377037980dda070106ff841a4413433d90cfc8680467b833f80d020db703740369c8af42c3908fa872446f30dff82d9017140b8811e5175f05d8433121488231e8cf7034e81ad01b6e04d444d3a18c118be85ed05fb030dc09c00bbe455321b490cec47360e44903c104d05d84331214900b680cb7433682f5c30ec16c88ef415e041341b311b3c8cf7067f81b401b9c06de239d04894667a1a550d021baa21821002202a1b4a0c4a062605df21860667c14384fb411f90cc48d2606e704640244c377c391c41a0413411f90cc48cf6433f233dc19fc06cc034a01ba00b8a0baf48c88489867b917a82510128c48f419d8553440ec8af433f80dd0333e0b880675199f0489445788ee86ef86fe866b83398667c10010b6408ee423b2116408ca205e0d988cf70368044f08cf433f834841b311b3c8cf7067f81b401b9c06de22bd047e42d9011d909302ebe184e46b20b8a122615ae0b76161d056d025b0118441f4100509b284d8425b013204134100508700436104d046011ed05d843672367919fc0cff069f01b78134e84d443182317d17ec05ed177d05c402e70ccf82002176119ec06d006e7045790dba8cfe069f01351134e84ac02568205d09862efa2278457a0912845611dd05d0093d056d104d04b409b30db703182317d0c340c3722e50cf70368037388af417610cc48625031302ef9199e86d2467f06e8823f224fc094012261a4c8694434aa33dc19fc068106db81b480dd405d84331218c118be861a061b82ef90c48333e09342e7a171e333e0dba8cfe1a7d0cf7034e84d48427102685338255c154c86b4435b233dc19fc06d0069f044f0269432dd22601b7619ee1ad221001ad219ee067d035001a90136c13860bb0860821b7054a426ca26bd09f0267a0cfa1b0e216a1b420a94853a092b06ce465b233f83724424427241b7919fe367a0dc88cfe0d9d04d2421104d4858721bb8391410050a9486fd437f21c010ddc0ddf037a01bb41c6c07410413232f9117c055a142d08bf107d0cf6102f047c442ba1bf50ddc37be198c90990330a198118fc064e0cd510811b8d06fd438021bb80de8074203a090a7820021761098404c105df2205d1b4e86810d0106f103a2109982eca379d21cc06f4039b0bcf820021761102e8cf64340233dc0d020682034e8369c08640bbe425684d4822e822f880cc33190dda86f04856a1bb80de2064e039f01d100cd48c7e0cc30c16177d047d445f8826847f211f108fa88d6022e091e8848869e84d3a42fc269436dd095a420619ee36de08dc05b908f90400425082a990d6886b6467b833f819ec0d3e04d3a10b410be205e082c205e0c381092205106f10e2905d9431502f3d0c288e664377073a867b86cc84b7012d8179e84ca104d0d6e4318233fc36f41bb50de086ee037881cf80e8810990cc110990cc3096e179f0cf7033e81b301b2e0b9e175f042e02180817884c8abf836f22a9919fe35ba0a948cc6433d019e43354405839a442406cbc36dc318441d84e3c19f4352419f4368c12d812dc421e0de21cd20c922efa080285d9425a012d4104c8bcf46f3a1bd039b41bb87334100822042ef919ee1b4219ec8cf70d0504e1427121870220417e462741bb8386c13890c6086a4433e86dc85eb8cb7847f215290e020715048f22a3c278c11b423e439990ddc1bf60ddc1c0608f8846a123d0bd70c5b061d0c5b06ee0733106282650bcf82eca30980c202f3e080085d842c022bfd20a205fa040ba15a05df41761177c85f9065b219610a4218fa0bb08cf64340233dc0d0206bd06db8369c15fe8c5f4318217e80bd82efa2084317e1b6e317e0bb08580457fa2b3c0bf42efa131c13620ddc1bb60bb08c0e03048bbe837b083e823f22df8331411f108fa88d7022f091e823f21fc00fba12260bb28be612ef0cf70d7b05d94308830785e7c2cbc0c3818c20b30060d15fd0612060f8bcf82eca1bf50dfc86ee06ef839980dec0bcf42b9083e8413224790de086f10e070cfe0d2905d94286214250be204fc45e7a1c651bcc1cd60bb286ed43792379d0ddc0de6037a01c680e320736027e02f3d0be2142a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17023 21118 == pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17023 21118 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 18, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107)) (b8 : f 8 = false) (b32 : f 32 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 65, 78, 86, 93, 97, 106, 113, 128, 144, 213, 215] := by
    by_contra hno
    have : (pos 8 ||| neg 32 ||| pos 39 ||| pos 43 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b32 b39 b43 b46 b48 b53 b56 b64 b72 b106 b107

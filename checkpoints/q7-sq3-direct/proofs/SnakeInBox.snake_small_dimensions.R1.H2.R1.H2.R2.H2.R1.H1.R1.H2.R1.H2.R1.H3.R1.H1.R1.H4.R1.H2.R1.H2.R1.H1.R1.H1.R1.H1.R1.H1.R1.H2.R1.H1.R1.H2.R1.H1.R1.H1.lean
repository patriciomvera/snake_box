import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 21442020368391) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623)))))) (.fork (.fork (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269272494218) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 43431850270727) (.fork (leaf 43432789811215) (leaf 81605370723245044522893318))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 113811198828687)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 18143082815497)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 101715094462601)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 6107127827) (leaf 3959644171)) (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))))) (.fork (.fork (.fork (leaf 10671579275) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429)))))) (.fork (.fork (.fork (.fork (leaf 51129237069845) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397525) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 31338833174565) (leaf 22542605918217))) (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 1417261))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130303739125925) (.fork (leaf 130304812884139) (leaf 130303739125901)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 131403519221903)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 35737416605713))))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 106114751783085)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 99517816152213) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953443865) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 69823350956063))))) (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))))) (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969))) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175)))) (.fork (.fork (leaf 56630151012359) (.fork (leaf 98531217821735768226848834) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 137221566992417901034094726) (leaf 1646665)))) (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 48933166964745))) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 99135164195684672269221896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 128107132035209))) (.fork (leaf 128107668906121) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 51132727140365)))) (.fork (.fork (leaf 59928820162573) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))))) (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 52232104501263))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717199) (leaf 131406606491847)))) (.fork (.fork (leaf 122609439662223) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209))))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 44535388905489)) (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 132506252353743)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672078421)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 64327403610133) (.fork (leaf 102762089264516544363790356) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))) (.fork (.fork (.fork (leaf 135804653084887) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526426767385) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364353055))) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699579599)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345490653))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (leaf 57731139051561) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 148707174052606756505026764)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 110621361578709332567638062))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 141303419363537))))) (.fork (.fork (.fork (leaf 141303419347177) (leaf 132507057856721)) (.fork (leaf 141303419347153) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 66528306045013) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511223) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383))))) (.fork (.fork (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 70926621139033) (leaf 66528440164409))) (.fork (leaf 66528305946681) (.fork (leaf 70926621024345) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))) (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833451) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255266907) (leaf 8255266875)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607277)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4276485) (leaf 4210951)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))) (.fork (.fork (.fork (leaf 4309265) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))) (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4358439) (.fork (leaf 4227369) (leaf 4260137)))) (.fork (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))) (.fork (.fork (.fork (leaf 4211007) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4260167) (.fork (leaf 4342087) (leaf 4227401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4243787)))) (.fork (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405))) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))))) (.fork (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4227417) (leaf 4260185))) (.fork (leaf 4276569) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4227449) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4292993))) (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069))) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225)))))) (.fork (.fork (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))))) (.fork (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4555183) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4506057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 4440523)) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4538831)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))))) (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4473317) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543863340) (leaf 12080734260))) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915))))) (.fork (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))))) (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))) (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 98966247473176) (leaf 100065759117336)))))) (.fork (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 113259898847256)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 131951596797976)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11544059948) (.fork (leaf 12080930868) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 11543470124))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 113261777895476) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246))))) (.fork (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x63cc07ff19000c77e074803a483b380f180f9b07ed63f987ff03ffc0f708f7a71e0b8f2d135d8e0e1ffc0fff31e601ff01d9e0f1a07bd81f381fb60fee07f781fd10ef2894f07ff02a68c79084d8051f033389ef48e4e4727a1ca10e52872a458f0363c0d920d9606cb83668be1286d9037f01c300e2007040365038ac1c0c0dbf02b401530a4f61f6209b58f06c782866904d7639087ff03fb80ef284d8058f167a5159f7c26c76663be426c638387ff83bbc1dd60eda03b801d380e600eee43b9019a409b17e1e18de8fff023701360c7228a3e0290819a41994066607f303f9c1fd60744074503b181d8e078803c481ee00f7207c903e501fa00fd2064a4394236581ffe639345678f154cba43ffc78ab7c26beac84da31c4a1d041d0c07610775b2b86e5858ba11cdc0738075701dc15b9772c208dc04a4021a03ff81ffe636d03a403b380f180f7a07cd83f680fe8e372451f0c90d09e153dac5d08a3b2a7b213c051f156c60800847847ff98d85101e0481024101d111d16074a03348136b10fc31b91ffe635a463f031fc1fcc8669c69b0fff31a983fa81d8c078803dc01f2640ac19a4c698047871a7223ff1a6cc81809b58ba208f08c6e42c881648164e0e86075f81d841e160f0e07b781f181f1e0fd603f703f7808f8047e063b031ec09b409de257481001c5f4056c16cc03ea90ad062fc023838bfdc632089f444f2b05d10fe04410223033581e56840a56130335d4fdc066c067b81f89119cd72d45dfb1e985ad23ff80cec8cee4677a33580cd80cdb03350353c0d7806a6035c835ec8fb80aab4555221fc08820beb45c7840190b5c0b8a0318a119062341fc517ac3ea3ab69067c560d0cfb82b618bd50b0207e26ffe07dc83f8b2db157760bd63089a363c0e280e4e03f12a4291c7e8d9707135a0085ad231b91ffc627b42da02da816d605ec05ed02f6c0bdc0e8b074701d901d960f1607bb81f301fae0fee43fc02d780b62063a063d189f5094862a2457f010d013bc62c702b662c082b4816089ec2058003fd23eb9abb63eee08008ffe16cc03eb90ad031ac1b6eabebc0cec8cee4677a33580cd80cdb033501a981ade62a503fd22f2c17ac55b444f301309130c87ac44b736a9b13f03eedc51e1f92c53607fa42b60a30017ac55b4427a0f46827818a51159e056807d72b661161c1f920fc88434314703eed0b0c056cbff90400423c389f8113e889e443f81100088228be466b019f01a5c047044ff021180930a39eaf6833be1dded898b9610b5a47ff189890b6c0b6e060f01d281d2e076803b501e381efe07d007ef81fe41feee26803bd367f6e5858999161c1f9ab6808acf02b40b6603ecc100116b48ffe310fa2918148e0524052502dbc0e740e7703ac01d680f0407b107c703e5c1f368f9f0202020380b600b663117188d9c46e846e0252013c0c4808acf02b403e19b3f4b662c470056c161309fb8c4720f866cfd21f098fcd649843555d5ac4f622083e9388c80ee48b1fc441046e02520c7e4518188aa15fc6220423701293112d598957760acf02b40cf447c34c7e4acc4856c02b40b6607c3572c03b94100116b48ffe3101212a00954095603990399c1d3e0751077f01e040f0c078a03c623c6c0ad8620a076d36272cff588141e0c8568021a0c6b3101cb661161c1e120868770e0800847847ff1861d08700439021d021dc1cbc0e660737839d80e84074603a423a58100c0405047b023e80ad861d330f5215a2ce652b188f06ad9830eb8c6510cec8cef466b0336c1a760d4f035881a30c3b4073044ef61d984a7cdd097a22d31829b42178c3a804340e61094f9cdf056930de83a69c3968afe058f9866510d41cc210d631944677219b00d4c61c0073d386240e60894f04f54d77920d090408bdc980ec3728afe02c1186925b3c21ac63288676466b035984bf609df05ad2c6510cec8cef56570335819b60d3b06bf81a841af625e002a0ab63c31943ffc15fe619d18ca229ec14fc567f630906764677233580cd8c6226328cf62033b233b919de8cd603360336c1acc0d0f034601a844cea054242a0a14a93f3c129010d4d0e20800847847ff1852d08a0045102290397c0ea0075603ac81d801d940ece43b492b040ad8616e70b683b5d17ac4155021a1344dae5a1d7ab3fc1d3ab16684a4027818549177e05e905e70423924160e2b527da36580cf88cfe436f01ca019ac067013f7035981afe0d7e05aba16b14bc0381c2ae28ebab0a7216040ebcdffc1d75614c3004875e842f58e485ada31bd1ffc5f87423701290c2668612061301918191c074c076b01ff10ad859f92da0215a00fb4cbcf53f7236ed0d920e1645050ffe2fe816d01159e05682c5198260c22407d8473d83c1c1f0e075c07db23d9c1f560bd620aa810d09ec407947089a363c0e280e4e1485238fd1b2e0e2605aba16b1aa6a1f521c76d1460802847945ada31bd1ffc60f3441501cd00ea40780078783c69103405bc078fa906848200bd6060da18394b34c1550300019484a9c064a4ebda3939090805a206c7a965823ca31bdc132bf97306fa16500fe4ae975330a2f580a3c0e264805a365c08680bfe071f93d882416a6630f2d0401423caf98117ac60d542460205c081c23501197d7c2823ca31bdc13e84f9027d027dc1d5e090e0643810d09ec42bbb03c92fe1109e860bb159a18308c162a51216b686fe46ff2363c1b2c0714071f33ec8200a2d6d0a7005390fd42363c1b1c07140415aac9c5c3c10051534054a4547229780a5c60a246c7836380e000e07038a020ad0a9804283b0706d1037201ba8e9d4100508f2ad98701d01150115580f6086956c608028b5b47ff0225818ae04f0303201d241d9e0f1a07bd81f381fb607d8520d09074086854f6428f028d820ac0fcb459f029bca6b48b574fe2a2b180e20871143892363c0d920d960703837581b3e0e363032a2efc976285da0214021bd17ae84160f3681068172e1e6a04cf536caa169f228200a11e5bff460554413021e8087c048c048d0205c081c0e7b519788d40b00d5f0ac08c8eb603d901f201f0ea41d1172a36791b3e8f8b46c783658167c0dba038956478200a11e5c0668454045502458122e075c701d03af9167c0a6f15f5070a470b2363c0d920e3b07150393d13fc11e518dee022459583ead4cc2871043892363c1b2c0d8e070381c501bfc108e0f91350b47e3580451ece87b6453782cf8c0342ee043011fa4854d042391c548e2b4364836580e08070202a62e6796cc17ff41f4e85812bbe81f51086859e72b3bab0985af027ee05abab4a5aa6a8d9606c7837f81c560e3b63ff07d456130b5e2b814100516b6882a039a01d480f000f0f040d0207c0b780f07520e83c2914de0b3e2ff082a68112c5fdf53f7236e91b1e0d9e037d014c116f57f784fdc06023f8b0a9a06dd236ed1b7c8d8f03648365c0e2007040703016a10a98254e43000aca857f0a30109e05fc06d74a19a919b48cdf466b0336c0ce00d7a0360035a85e0ea506bf1158961783b7e604bc05faf5283235990d688d6a466b0336c0ce0067c03408337c0800dfa408f10400423c37e8519ac066a067f83598bf108d7e4338033f808e084714457584f8637234b81af44b0a6fc4231990880585d464d09fe8200211e11afe86c04360a335819b60670033e12c2919b40d060238221fc0880490e081525e070390ffe2fbd81d241d9e077944a7953941ffc52a62d01a1f61159f7a7695885f7867795f5eafb117c25159e05681e7c17dc50e79607ebeba894f0e1517dad0e720eafb3fd5f672cff21d715af0746208028479443d021ec087c707a0e980ed62f50215a2f4ec1cd2fac43a780eec077103988b660773c1d48b3fc3b6e1ffc0fff07f303f9c0fe88fea07f581d101d140ec6076381e200f1207b803dc81f240f9407e803f497c7d1ffe085e2f86211b849b0866a466d2337dba800cd6066d819c01af406c006b517cc50ad17c2e1ffe07d66c58962b046a028d31a2b17c9c1ffe59eab6630fff05eb042390fec871452f00363c6bed7baa16b4bc63428802898510edc06467fa1a0508824f62466b0336c1a2c0d1f035a0968978cc25060dae05b8821a0eee87ff8f156f4ec3ff81ffe5be62f4e97b741fce07f447f583b1c0f1207b903e501fa41ddc87d66f7103ffcb16204da2c5612e3c46a028d31a2b074d920b20d960394089fd0e288d8f036c8da900802dd510477a1529152c85393ac30a3e02908f1510e50d8b137c70ffe054d17acc0ff80ecf078d03dec0f9c0fdb07f781de50fb0894f2953228f86486cf7a46670277c1c9c8e4f439421ca50e54d4f66c588363c0d920d9606cb8366810bc21c7036c81bf80e180710038201b281c0c0dbf02a6527b823ca19a4bd508916048b81d981dac075c65b50ca9909b567cebd405ea103bc01dc41dce8ad7026d59fcac58d9fe877b21f6915af67fa1ffc0fff02ac97a511dac07fc47f5a3bd90cd372c218de8fff2f202146814740a3e0290014846486de4d4334833280ccc0fe707f503b1c0f1207b903e501fa41ddc864a66b58277c4a0c0e4e4727a1ca10e528d8f0364836581b2e10e04cba21b640dd406d406ed01b280dd2060a06078c76020b208ef6f2e2a21d19fe8681466b0336c1a2c0cda126c0aeb826141005ab66a4d84335233581a2c09ab44d5212d810b6098a4260220ad095c083a133d0ffe07ff83fdc1d9e0f1a07bd81f381fb60fef03fa2277ca9ec886ba1670ffe07ff970e0b87a5e2e07fb83b3c1ef607ce07ed83fbc0fe887794f9213ddca16655b144efd4f685ada3ffcb9660fe707f503b1c0f7207ca03f483bb9ab66cd6b042f010c010cc24d843352335d19b4866e466b019b019b60cde033b019e41a0e0d1f069701a641af40cf7034b01a040d1c06c0069517500b98204da2ead214640a3834564253025281b748dbb436f236f91b7e8d8f0364836581b2e0d9a036881b640dd406f1037f038ec1c8e0e56036a037680de80dfa038d01b281bbe0e2b037481ca83a6c908e0262177440fec8c6b67881776d571aaeb616b68fff0797226289e6c888a04d52c6680c0c2ba9170f047845ada31bd1ffe250612f0176e41e5c898a279b36d9d1114088e02cb026a9618a0907430302ffc0c948b2f032a22e1d0c383eea08028478454d0225813165d900483aa3186070888a2ed2b75d5110c841e040b020e80a928476446b9757053b4100516b68fff07aba26ec0f4489b72792820adbb2e318e423b2259c10b69ae618dc88ab1a57019010c440a0e046589ce823c23ffc08f4088e181c221f8baea0f5744dd814180a2c87a24200a2d6d18dc8c6f6792827f910568c96064d0192918be860103100305d56f4cfae08028c6e47ff9758d102c046a025d0275d08ec84e94310026e918be88be026f03ee9ab7e8c2b49ef040145ada22581056844a1b3202e1d17fe097613575d3807ff865d11b2c06de2ea8974cc0feca506b981047947ff817a4211c8714471724fd91b1e0d9a036c81be80dfc06cc0477a3f1d22e80469091d0fff02760277c13b407f647aba1e8917acf11e1ffe5ce603fb22f5813d4047845ad231b918de8fff0262174741e5c8441279b2bd58111c06404483a32a813f43c6604c7216e1095c05d21a9a87a2ae8ba1424b97c8d960870211aa8ba573f11b748dbb436f236f91b7e8d8f0364836581b2e0d9a036c81bd81c760e47036a037680e4406ca071581ba40e5431d80635abc906340342818ad0fff03d1211e108f2dced181c22238120e891e02472285cb97c8d9608702233e5e0411e5518cae8b449783658091c8db69e650fff062b89418b9825cc0484722f38181c07144715238ad1c5c93f646c781b241b2c0d9a036c81b800da806e606ed01b780dd006cc0477ac760b98c898a43d1227fca5043f1e080289aa426a2142410b612f21ffeda921ffe31921f8f0c6f43740376c1bde0e3e03940ba2c0a44b038450302229a25572bd0ecc077844a7dc02ae5621dc5129f704608f2dca1451f8253c1296094e074f03b980eec048e42b62c268200a11e50ad859f1026d171c10828091726b5971c8b8e6a50616bc016b10b2c5c8e126c0c6b0b80f71060cd48cda466b0336c0cec067906838347c0d320d7a034081a380d8036dd42620978010bc086610ea36d9c0db28db64753a363c1b2c071408472effad04076c82760277ecf9567f81dcc077626b59719d09d809df077ba2f5aada411e108f2dc4743352336919ac0cdb033b01a04b8a8cf3644470241d584c2d78048f02d5d091c85a01dd5076e56130b5e00b588b57423ca31bdaa82908e4715a36580e504d121dd524d818d61701c0edcdc3f528316fd96ec6130a1dee8bd6aa830fff03a901e251db6cef2b3fd0fff025102898510e8cff4340a335819b60d16066d01ad0b844dc2743a901e251db6cef2b3d70fff2e0f21d981fcedc020ef10ffe03bca7c9049b153da1ffe5c1a47f5215b2cf8c3ffcb8225c1503e50136ae06c1368b81a8eb62e010ee687ff83abc0f72d5070ee30fff2e0083b1c0fd224d82e033500a7b143ffc701a8f2e45dfb6fb82b659eb926c1566d4a0c54020261226196dc45bf643b101dd90ad92e4e0ad85beb2df7955741dbc876e6df60edf8753a3aad1d54ac2266175be86cf5a13c8755c3b7909e23b7e0802847947ff03ffc082204120413010f010f4087b0246024681d148e8f03a4a3a5c0e98040e0243012200e62866904a7935acb76e8a261443a33fd0d028cd6066d8345819b424d82acdb67bc4a0c589458d501309130c856c026d039a91cd6b6e216115b43add9839ed15ae04daaf8305592dca03a6d13d404da02b602f587eca5ba92a87552c823c2217849b088ef43352336911560cd6066d819d81a0e068116bc016b116ae85962dac039a908824f364447140b84ef894180ad804da0637ab0885af005ac45aba1658b690885e0433093610cd48cda466b0336c0cf20d07068f81a641af40681034701b00098825e02db3839a9b6b0908e438a238a91c568d8f0364836580dd40dda03940cf9d618a064a451b28c1823c231b908822fd257ab022380c80890744fd012490a2c8659062fa18c90ae4116a18deb451577fa38ed1b2c0d8f06ff01bb00e1c0e4e02a52c3140b4c864a429d028195b1d500870348e6a4735add8c13ce09ff147b873687ff03ffc08dc04a42d72a315c09e05b32474523a3c0e928e9703a6019a6d8156cc2d34cd1382a556cb1147c0669021a54f68637b6c91183c0646064716c34654c5ae60fb50c6f6d8e2323c0c9007f92d868ca98b5cc3ebe1ffc5b1447eda3f7cb61a056c120f96b987d5c3ff8b6080ff7076783c681ef607ceb6190582b40b0ffe021a135ac4a0c547469d087a0c6dba1f62b5fc876a026d010d09ad64bafb5f304da021a0bebc975e5af52b439683d6dbab1acb3c10b5a46372307c0c2007d02d3e210010b040bca2c4da18c5afc2150608008432042f840a821a59e485ad231b91ffc0fff1921969e9183c0e9703b501e381efe07d007ef81fe416be05b2031c818f01fee8fea47fda136808f2843426b58277857765a7c6d3ea2b5c0fb2b6dd433b233b919ac066c03f3219a819fe068403530357c0d7257202d55317b90c1207144715a363c1b2c06f6072b01b780e5033e545a7016809e32123a1ffc5aa205f581e6568380fbf42c0014a55cdc100108f08c6f47ff81104b50a0907449782238b488da8607dfa1664166c339a46cb01ca00e5833e5459d02cfc2e82864a453301860140e040a56da865482c02854848f027e850b05a4447dfa168067348d9667cb576eb0215a0f42b6576e87ff03ffcb4d407fc03a483b3c1e340f7b03e703f6c1fde07f46ad8a21a8654c50b30fb15a68021a55b385ada31bdb4a085c1030881848184e0646064701d301dac0b76032101ff9b4b089b6818759f51953015b017ac07da421a135ac13bd5b2ab41a043417d793d8809b456862c509683d0ab2567104ef015b2d1cc11e5091ccf1b06dd236fd1b1e0d9a03880391c0e5452db0b550401423cb6858b446843c043d021ec0918081702070121809100e9b47352d0ec17ac343a5a28a28bc146c2b6345ffa90b8200a11e5b424576e422a022a80818081e02428243c0ed88bd61e5755b683cb21fc94cc28bd6acf90479448d83abebb7562c4aedf60429784086a2cfb2db7513bd0c9a1d3c894f04f5552a825212f0ad00c3ff8b3fc1de610d567e216aed5350b59094fb3d705880fcd584e4435a40985870f8a85870fcea5d7813c28e0c277a5b8d2f0810d55b8610d7613aaa543a7a0ed459eb0ef5056905e5021ac9e6f2f2e97d33bbe1ffef156129e0b1eaabb046e0252013c2ce5c15a0635836dd57d7819d919dc8cef433c233580cd80cdb066f033d819fe0688034c035fc0cf406840353035dc19f60d7b069bd73ba5634783823ca31bd09b459802cb9213e409f409f604fb839bc121c048906438322809b00401454d02258b34e85e90847215180e28d92c06c783d9d1b3c06ea071b838ec0c04290c460d210a00bf49fab10df04016cc922c5cb2580f6743010bb8152189bbe0fd2238ed1c7e8428029c0363c1b2e0dae06e58379c0e420e26471b04016cc103d9d5dc0a9445486238ed0e3cd89602140363c0d92079246c7037583f5620aeb2588b0e0f6d07421a23a13600e208e2646c78365c0e280e3f08470bb80689a0fab6a0387968200211e15af02c2613f71655d0872043a0403023d809b0044c433b233b919de8cd603360336c1acc0d7f033d033ec1af6250612f0011c54bd022da0802847945ada31bd1534592a45870bd2416ae85ac56bb02cfc0b404bdc42472363c123c0b37037f038dc1c76064a4394236580d940e2b084715cb40c1c85fa42e702a3910ac082b420b01360b2580fa743ca2a1500882044c6bc84b0a82b40bebebb75647d162e58fb52db822ac0fa8847142b4033ed09b014145d050fb76c8a22efc211c8546120d15df509b005681600898d6c48562fc09b0590b42b4162006dbaac01131a8941ac4341005153407d443010b6615dc0d896071da3ca91b1e587d43800381c0834054c1b26082b85ada2a68162e0b5742d6357150b340e4e43942363c1b2c0e0f071b838ec1c1c0e2b02b704238689a060e42fd214b817362bba0800847847ff81020081204510229023f811fe0480072f81d580eb20760076321d901d94076803b4819a409b458b356130129009e008df53f7019f119fc8cd60338035981afe0d7e12f00b5e0b16c1d7a1b1c86ca43662363c1b2c0d9a071d81ca01c5ca482161c2d761af88eba83a73625ebd8c3ff81ffe24eb1353a2b583fa436e90dbc8dbf46c7836581b340e3b071581ca913fc3ff8b13e3fbe1ffe56801fcf06695109077242c40f8a82c40784826c12ebc980e150a0b101f92163c1d3a1316044196ad0946192a275244bf0752ab100588617412a21d19fe8d06466b019c01af406c14bd106764677a335819b60d7f06bda5e8851589781b0bcdb7608028479454d0bbfd68a28d96071da1c790e400d8f036481c001c0e0e4e0370837581cae054c1b2e8d93051f8082b42472d99046828bef059b81951133c892e44df0c3f92cd8d7f8200211e11acc86b446b52335819b606701783a19f01a0e0681066f8a161425ca120483c3ffcb02084a204a301290144c05141443a75245f5e0cff4340a1a0919ac0cdb066f0352c19b40d4a054b960881fd40e8a076381e240f9407e903eb23bb996e228d311a804164971e582745df81309130cb6e23a95380d454b21839088205285bbb58206ab08edbac0a581d875b15fb87c3c11e5b030891703b515f8c3ae55ec997d2241f43bd4b718200a11e50822091aaf830401423cb5f71afb4d80142090209810f4043e073da42390e808e2a4eb221b2438241005afec882a03a903c3c0f1c57f8076da253eab0c136013bd5e22afda8eb603e803e1d483ed7ee44ef013625ca556d477355fa94cc2b6e40e2157e844efd771826c0bebcafbcd7e243b512dc59534906884745d701af48a5636eb07d903ae57b6abd115f6409b156ceafa68fab5330a38991b2e0e3f5dc104d817d795f350e780eb6172a0f878200b5efd08220412040b810381cf6a32f11a815f0508dc29780e81073144a79c82abdca1d71654ccb7142760277a5b0d5e24af5a57b02bd9211babce4336c19f75a261dce894faabb04ec2ada0277c7db431bd4820241a060da7f6c0c00064a4395236681b7e27ee67a30fff074b81da81fbe0fea572a07d9abc415e611ececb718ed35789172a15e3c9ec43f7043ca2aeecae5a1f5219aca2fa4a0c1fbe03ca21f51525227eeae5b2e541e0f0bbf2bb815e051e0ea6284fdf0af6d20fc98a13f7c2bdb120f811e518de87d445e7017a4211cac260905838ad4fdc05ac57cb0b5785eb3f70959011da47b3c11e518de855918d60db750cec8cee4677a19e119ac066c066d8337819ec0cff034401a601afe067a034201a981aee0cfb06bd834dcae7e84f9027d027d813ee078007bf8243809120c87064515cec0f848bd603e12aeec0f6cd742427a0f3a9515214894d74ce6aae2c57252b3895cdd4a0c04c244c3335d2b78d3d8855dc573107e7b302d09e83cfeae5a4c136605a13d03c84d145acee8e3b471fa363c1b2e0e262a9a8b5783c715c7c1ff6abbb2605a13d07a541f99ad120fbf55770b2f55aec8d8f071321c5260b42d6918dc8bbf2b80a307c0c20078e0b9da2f58179c05e90715a3fed24160d960318a16040dbc07e647dfa9fb96bb559c470349fbe04c32dd8cade20bd603d323cd91ebc89ff16110b09809e2050913f7052285ad231b94bc0540528a401459adcc85ae05d78317d6e2218ca08008478425ca66b81094dc7616b68c6f42e0830780c220612061381918191c0ed603fc02dd80c8409de02b615b31635856ca45df8e0693f7d5b160fb4cb71483f31ac2b5d29418a80404c244c323d2d0f3484b61bb1812b813fe07ae4278814244a8413aa0ffcc0864633a391d0e488e4a4725a363c0d920d9606cb836e81bec0e1a06f781c481c7c0dff13f7016b116ae8c1b459d02fd8217284795b6eb3cf80cec8cd6067f95a51166c048e450b83d2d13fe04f40a450401423c22a680b38891e0483a22380ac485310547262742a541604508ca1520b05470616b68b86039e01ec81f3407d1a9ef056c51090cd606a58357984541c411c4c8d8f06cb81c52adbca4a44fdc100b42d62180417feb1da08028b5b44ab812b012b4073403a901e001e1e0f1703c703c78103e05bc02b624be820022d69148c0a470292029281cee075a03c101ec41f1c0f9607cb83e781f3e04040407016c016cc560e427801360ac5632a607c32c6b0ac8d58aa4fdc2d5e08f08c6e42208227d0cec8cee433c233580cd80cde067f8353c1afe06840353034dc5ea80aab42ab2b8845e740640564ca124013f44363465b3c6482c155d5ab0421604523ad5ee1609a227d5824868046832110019ac066c0338034381a5c069906bd01a240d8225e00259025fd097289ca0272018c10a2c8c2b13fd07d25a1d815b017ac4c0b427a0f3b863723ff81ffe55ee1609a2279113eac1243402223808800cd603360352c1abc06b8035401ac81aec55f1431c016780bf82afa1ffc0fff05f5ae4d823c23ff80cec8cee466b019b019fe0d4f035d01a980d7255df44470241d0880bc121ffc4f2358c22c3182b042b5c8dd6a410120d018008bdc306e08f08a7f469fa1a850d448cd6066d8337819d40cff0677819f85826089e423821260447c11e518de859a059b01929168c123a1534089606dd2be991b1e0606036881ba95d5438fda26c15b174dc253e5f4d0556605c3ffc1fd4f18e1ffc0ff703fe01d241d9e0f1a07bd81f381fb60fee07f783fe9a5acd59f03bcb568013bd53da1ffcceca129e09ea2a7b2136688a43ff8094404a4051301450ab2454f647fd227a83bcc100508f2d5582ab5a2b3caae2d55c2ab095600aaba88a7022a02458122e0766076b01db117ad0eca0802847944130123012340e8f03a60205c090c0e9b473db54b117ac09ea04db3c6b877b01dc40ef00ee603bb03b6dff2555781dec077103bc03b980e620776076d83a7867a43b9e0e68075225f48f0792759d01a5f4cee2874703b2c0f984bd71f5d055902b4155451d1c0ecb078b1541c777d54cc0ef40ef7477b01dc40ef00ee6039881dd81db60e9e27b102f580ad8076e44db0bbfd1b2c0e2b1a26a38ed1c7e8d8f06cb838980b588b57477522cfc0b412f72aa0c2e9e2a9721d301dad541eaa5404daaa450e9727b10e6a823ca2458122e076603b6303150ad80bd67ecb55204747d5078200a11e55d2e55074413010f010f4087b024603a5c081c0486024403a6d9ec4056c05eb039a956e88a2e19f3aa42d1b2c0bff07252ac582b64eea851d828bc146c09ea04f3813c81e3e076c074d81f080ffc07f207fb03e980ad9359e898a3e9a1ffc0fff07fb81ff00e920ecf078d03de81ef60f9b03e703f681fb60fee07f781fd1a9c9538e0b103f2e1ffd3dee1ffc0a9a29862315ca8e88a3a02900148419960cce27bd239391c9e87284394a1ca91b1e06c906cb0365c1b3406d9037501bf80e180710038201b281c560e0606df81530a97a89af028a01e61a38052a40fb10ffe2a4881f61a9328acf293d81de509480401423ca3ff81f968b3e0eb2229bc0b528449022402b29091c9d6c0415a1348123c092b07df279b40b022854026601e611ffc0441022623f2d111475921ffc2faf2a4aa1292941c3ff84a0c1fbe2952079882b40c6b05f5e547842520db750cec8cee4677a19e119ac066c066d8337819ec0cff034c01af00cf4068406bb833ec1af60d372a01516187ff01de521c09059a1d50ffe29ef95145094404a4028a0a21d0ef2d2a60340b3bbd0fb08cdb05678c6b00d68544a2a01094180984898666ba01e610f488f5b44ff814240a4486f646f7a363c1b2c0d8e087024166986c1360a7dcd445451f951250ad02faf12834dee87ff01f611ffc24eba7f30ffe054d150354fdc8dba46dda1b791b7c8d8f0364836581b2e06fe038201b281c560e0602a6150ad159e056803ec27c891f96840169f91d6487ff0bebca84a07d85953297ee9d0cc6b06dba86764677233bd0cf08cd603360336c19bc0cf6067f81a600d780d7f033d01a101aee0cfb06bd834dc4bc054021283538487ff029dca7fe07986a0081f610ad02fafa80504460447023399fec94198d543ff80ad54fe61ffc098b29f8a2b3c0ad007d848458880c20ac1f2247e5a1005a6b48a6f3f2f0ffe1953146f03ec43ff80ef2894f25f493bbd0fb08acf27bb8bebc4a0c4dee07ff14f8063541e62131746f21ffc0a9a05df94e050944051c051f8253c129c27ee43bca36e91b7686de46df2363c0d920d9606cb81b440dd407040715838180a9804d8020022d6d1ffc539d03ec34e85159e53ac03cc211041f968b3e0537875911594888a02ed01131170e8cef42e20336c3c92868c020125a287ff03f2d16b68b3e053787591159485da026902e1d172eae4e5f5e4baf19532160a5dcc15a0635836dd57d7819d919dc8cef433c233580cd80cdb066f033d819fe0698035e035fc0cf4068406bb833ec1af60d3712f007ef87034d1695bb1d18887ff01360a64a07d8527594a9944061056120d01290a6e28fcb459f029bca6b4899f3f8b4d7646cb0385c1c6c0e46a6cd0ffe03cc2110408988fcb4445535a8200a3ff8a6a4079842208e3041f96d35a4445011200898a2b610570a9a059f02d5d0e208d8f03800381c0a98759208028ffe299d020ad1f968b3e053792ec53cda041a05ada31bd16ae9fc5438821c450c080c0706c781b2417ae8e4e06eb02e5d3b8410051ffc05390224079341f96cbb1421482cf816ae9fc542bf21c411c4e8c0703152363c1b34050906dd01be563ac15640ad031ac17d783ff8635404c244c3337b80f48879866ba027fc1eb6850928df2148909480def43bcb3b891b2c0a8b0870211aa5e043ff864860ffa696b2262ca5b8077944a792fa40fb0856819e321118a5ba8946028a0a21d3a924f3e17d781a010cd806b2026c94ba51b2c06ca06db037ec1bfc0e2b07250438120b2512311df0ffe2973225ba887c2d691ffe04c244bfa2e380b70b4c605d30c645563413668e04129296bc31bd0c6c8c6b43282e7d826cd2d387ff12eed135e1e6209b04bbb67b114b281ffc0a77195301f61858d46fa08028ffe0567815a00fb0a41a120e87c70a55a27ee26bb241581b2c1f2246fb839280c6ca05d0200a2d6d10568539054722e7c170ea15c4603818604c0896de1ffc0dba46dfa363c1b340e470395324787ff12fa43bcc3ff81534051a051d0c90d19960cce033413de91c9c8e4f439421ca50e548d8f0364836581b2e0d9a036c81b800dd406fe038601c401bb407040365038ac1c0c0dbf02a6149a4a4f61de608028479423482358091c882b44954f348200a2d6d49d610590f91223bda4e0082b5b26214e4a41c906608f28a9a045b81178091c859c02d105a98200a13c0086851e6456781360a47084220415b49591ffc0d66466b019d81f968a6f059f075913cdb48f608028b5a45ada3ff84a0c07a444b314914098484b828e4a16e10834041e02e207c894bb02a3e1ffc068c466d833bc1f968a6f059f075911594888a02690113110fc133208028ffe290689418a4100f5b6915020ad082c10a84335233581a2c5229098504baa433040145ad212d8a432082b420b042a10cd48cd7466b019b01a1c0d160344826194c0a12e608028b5b5b26214e4089024194603875904b9684290f9121730547c10051ffc0d6a43380337e8ff43ff84a0c52030261347e43d2410051ffc0d16466b019a8215084160415a3f2d089075920802847945ad22d6d096c096f02dc21710170ea419029c026ad6c980aca4224820ad169e048e445fcf33826c135ac4a0c262b5c0d221f810fe044028ea842a15b14d1d343352231c19ac0679033e20b187ff147243d2442a10cd48cd7466b019b01a1c0d16034482619728612e608028b5a4211012e0105685b844b301710c2a497ee5dcc15640ad00a77026c03ff8a16631ac279f0bebc6dba86764677233bd0cf08cd603360336c19bc0cf6067f81a141a4e0d2b034c034ec0d780d7f06c3819e80d080d77067d835ec1a6e513403bcb458413bc0ffe28be2141414340a1e288b236581c560e4a28c38403d0a0c0f5b47ff01e91a1080ffa5283145204c343ff850b00fbe43d2345f41ff4a50604c3213099ae945223e38c8261ffc516907fd2ce51a21e896e0232026dc4e5c2d6d1bf60dfe07158392818d6863643130313814ec504c170f0400423c2978078c8a50604c3213099ae9455a0800847843310c90d09e0250604c3213099ae85148028b34544120e891f127da2128467411e116b48c6e423d083310c700c9a062fa2ebc6234100108f08a1a289f211e80932291d446f21604105c22da08f08b5a46372241d0a10a858031c0196418be85c9185d50d0288a1442d0a0a510307ff144591b2c06ca06db037ec1bfc0e2b07250438111ded0ea0200a2d6d1ffc0ffa59ca27c7018d684220415a20fc0a928af705dd8a7687ff037bd935c3ff8a21809df04ed03fe90f488f5b4284d08484efb243a8849440e87c421f8088030a70807a24bca09741ae1ffc324367bd294180e508986426121e911b2c4d74287290e087ff143c00a2ca5e007fd341611b2c326aa1c30ffe027e143851b2c10e06871a9418130c84c243d2335d09780846a1eb70ffe282c0ffa823ca3ff80dbc0def18c5a1489192c0a170284812391eb6891e0807a83309dfa88ca19ca0ffa87ff041651b1c86ca43662363c1b2c0d9a037b0391c0e500e2e27bd13a05151650b5285ba978013be2506028b22619098484fc26ba324687ff0c91c7fd43ff80a0ac9ae1ffc085e021a010c09ad624d843bca19a919ae8cda43372253c3e480b1e066b019b019b60cde033b0341c1a3e069906a581a180d2c069e035401b100d02068e0360034a8510e4f9f2840a1310143e09df04ed012f864860ffa43d223d6d0a12508416240798936a227fc333c7c7218dc8ffe02621405110fc044118538a3190f30892f2825941ad141e0506032023d6d192c504046cb0438108d44bc00f4904794637a3ff80a2c866212f003fe9a0b08d96036f01c480e5010b14247219045f02b1c6436cb38fe78142d6d1ffc0dfe07158392821c09f1c031b231ad1f968af7175e22e7c2a4c31b91ffc04fc028882868a07c0640464b01e91a0808d96a001072827bd10b1823ca2d6916b68a9a065502cec127484621c4e223b927ec10e045fb81b650db48db746cb016e11b1e06c906cb81b780dc4072802e201c180e144bdc06fb037fc091ccf7a05c3a24b9116e31c6429d022e80a600adb02a4a2ed857dc11e118dc8ffe022722228111c0907448f13ff513f404fe03cc21e910c808caa2800a36580e504f7a9fd50ffe087032f0111ac3f2e18dc8ffe27d081e619f8405164331097801ff4cfe40320232a819564fea46cb043819f5a04620fe30f5b8637a37bc0e502f7a03252c92972bc100508f28c6e4637a3258695c8598064b822ac0ab088ef526f014a00db28db7436e212391b1e0d9706cd0285c603006fc038a039381bfe07260f8e0192918d685496798a311c085c29da18dc8ffe028293edc0c80b4ae4455823bd1b6c8d9617bd0fcb8637a3ff819540a0e07adb3eb51b2c0def039413de973fc10051ffc06ca06db0438111de846a0455820ad0924845e05978fbe863723ffa7c9c11e118dc8ffe27c18ceb8089c888e0483a131009b2079844fd026395eac097b0320226dc9f188a0e9f0f0c6e47ff01459195604e607ada3f2d5ef488d7280f0ffe050f812f8675a0ffe026201364131c1e62161c3f2e18de8ccb0667064aa68c0136010d633c667b692f08975e2675191cb344197741448144c4bc225d78c6b09ec42e824677219b01a1e2675984d098b96d70400679f13d3519ac066a067f8a21c6dba8cee433601a989ea2056045330102910ff3d0608008446185393d04205419d81a962e8244a30251c510e8680433601ac89e80b0a71456a29582ab43ffc0b3c15861a9e86a8466b019b00cec06801443ae82a5e14ef084d781104227422dc088424ba08b823be08f288ee436ca363c1b740dc60247224bc168c04a154630222822742598117626fe157e8d4f4354233580cd8067603400a21c44f411e59e20123a9e2c052242800f4a8637a28b80cc0064a432a218647a5436e91b7686de46dfa363c0d920d9606cd0391c1c3c0e2b0395031ad5e493bd20db286dc46c7836680e28cf4e18dc894604470a3b59c3206764320233581676a2e618de8cbb0b4d0ffe02b60f1a92fdccefa77523c5c1e3c0f0742b424d587ff13b891dfc078103c301e280f188f1b9ba10b5b4637a3ff89d1285c1060f018440c240c26061381918191c076907bf03e7c1fbc07f805bb02dec0c8407fc43ed215a009b04d6b0e5a93ad910bc105958d6036391b1e06f10723831a80ffc89df12830261963540f4b425701e6913fe13829d260b5742d62136808028a9a274b236580dbc0def070d83d2d9d3417444b9b814899a2a859c44ff81b69117c06c906e501bc80e1004e24577210804b5411e5145c04a0080a1cd0823ca4381127c46520e2287124364836581bec0db606ff0438111decddf1e970ffe2740a15a01f5e0f8707d583d9c9ba01f6208f28c6f47ff139c909f204fa03d901ef01ef6ce730cba236581bde04da0a4509e71e754e652734339aa6bd4f9a114760a2f04f3813ca6b241ec00f9939821ffc0f7a07f74e6087ff01d640ec00eca26e80ece87ff137541fee0f9b03e703f681fb60fef03ec27c909c420ffa6722a41651b1c86ca43662363c1b2c0d9a03880391c0e500e2e05aba16b13e38f1ce9c820b5742d63383e71ec1c419c408d8f038a1f1c823ca31bd9c5e864105a3076449c268d8f06dd01c50091c9f1c04950fd94477c11e518de864a459b938953e388e2b49fb23658127c752e08f2bc735fb2937c24ebc277e703410050e2490dc46cb037f821c0842e0a950d7f4360a33580ce0067606833032836c81bf811dc916f11df0e4e439421ca91b1e0d9606cd01b640d940dbf49c304794637a13609ad6250626f4236580dbc07120394135d916ae85ac66f7221789bde064a66f5a2cdc1b1e048e436c824f847743ffa6f643ff863548076167e3f2e1ffc4bdc42d00fcb87ff01b281b6c0df706ff0438120b208ef43d22100516b68a9a25e0222ec117c042e0547a15290b9814c29b964db6452303e381f2e3e68451d828bc13ce04f29a9b07d007ef81fe47cd08a3b05178279c09e4130c05aba16b13a541d3646cb01b781bb60e1f0394134692e768bce9a81040145adb35e91496052607c781f201f34081b020803e1d09b04d6b026d1369913ce1e7a18de889615f7935d91f4c8d9604ef894181bfc0a8e4547a21786358098658d501309095c0f2743cf212d89ae809ff03d4214240a4486f646f721be51b1e06c906cd0369c0dd806d206eb0389c16ae85ac5258826790c0a065204d5a52d0225535c479f04b937cd14c229817047966090c6f9b712dd8d128e9ac614760a2f04f3813c851081b6a9a9b0d6a57d7a19c019be93629aca4d4e39cd085e098602d5d0b589d2a0e9b236580dbc0ddb070f81ca09a348bce084721c511c548d8f0364836a80db206fe06d7837ea699cc6b09c1c4c3016ae85ac4e95074d91b2c06de06ed8387c0e504d1a45e7042390e288e2a47172363c0d920d9a06d501b640dfc0daf06fd01b3020b20401423ca31bd5f3e4d2702472169912540cbe04752236d10b64c6a080284794637a1210168c093e0325223a90b340461440b020fc14ec2a3e18deabe121350bca026c021ae677c11e50908c77e96d63a9a0b400b3f2093040045ad23ffc128c094702880a21d4d620cff4340233580cd80671033b0347c1a960d5a06af01ae08ac88a66029e014c80814a8c602dc216111136bc53055b82aad5c4228f55c5f040045ad231b997844baf191cb2db498728cd603350339c19ec0cff03428353c0d6206bc06bf8361c510e25e01b6ea33b919de867843360336c19bc0672033d01a100d4c0d5f06b5835dc1b0c0d7b069b9324d14360a1f02770316c0c5c4cb042010111814cc045a02a0214a80b70ccb55861b30e81536054e064f0640823c2241d5e888440054d84928200211e116b48c6e42052119810fe0a5602a0214c85cc005b84483b327408328b96424802f9c992c2aae08008b5a4637220b80b9034ae02ab219010ab40ab60cb90400423c22d6918dc8fff26320241d08b2088e263c81029685a887f052b010650a6405b842e4017240ab08c5f42cca19380c70051642830c46823c22d6918dc8a6602a0214a80b70cc3a0320331a418be8c9a028b2126409382cda6863047845ad22eac175e46ae0ac5040045ad231b908804c57020521168088c2f901a57016e1185c381b0c81047845ad231b914ac05404299016e1988e041942480247c0ab0851645f382e3c245e19020800847845ad231b9105c05c802e48d2b80ab08c5f4320212440cb2145a17eebd6208008fff033b0352c1abc2e8244a30251c510ea6b10340219b00d5006b2190101029518c0a561846089b82002100814cc17564fbf04794637a17a00bcc45ee4905838ad16ae85ac46cb01b780e5130361c9c0d97071fa920a5b58f36836f01c480e500b5742d62b6dd0940b6e27d0a8d9607158392a601c2f281ff607f103e0cbf885ada18d918d6cbee25fb82d5d0b58bc7347272363c1c76a522978499d618de871047132363c1b2e0e4e071f81929193e183a18de8cbb065d02d5d2010306e08028b5b47ff0156497ae8526052701ec80f900f9a03e721f4409b52f6208f28c6f46dd03938824cbda07c5c2d6d18de8ffe25e4a1848184c07fc456b83f39167c228165b10b5784ef8c7be5b1c3ff897560f1a07bd83f6c1fde24eb97690d6a57d8afaf8200a1b281b6c082b445d88ef87ff12dac3cc42d690a82b22542a12299cb0b4880c21161056975b0b3e0537a1df869fac7c573e527c920b2878a08028b5b456b92e190958095a03c003c3c1e2e27ea451d828bc0c041cbe04d3a1bb11bb48d8f036481c4016ae85ac42d0a5cd97d7cb719330a6da90e248a3b37c70e3b471f2363c1b2c0d8e038a037f820b2108e3e4504795e7c0136826181b6a05aba16b167a29be64e21a243813ce1059447384d610d988d9606cd038f81c5c108e5dc12637443f81100088299e615fe98e21e56844195810ffe0767a2b5c3ae439e90e608e7f44a7af4984efa62b971c87108200a11e5114e045403ae23a791d7c8b3e04a7823ad3c962d5e15fc4b5047ff093ad95c8856c1d9d0400423c32b0495c84b39421d0120409040b17058f01cf90e6084a40278011310cec8cef466b0336c1acc0d7f06bd89781af8d2ba4958a3edc257112bb59588caff1783b2c2919ac0cff06a301aa41acc0d7f054b82b684a4e047845ad2241d50a8044c545f21260126e09360457814b095d084704597033e919fc866c0338019c80d4c06ac06af835f892420ae752f4216e10c580ba67e5f0400423c219d80cf8044c4238a11c1115e08ae042301260809c100108f0851112f02f8851afe86c04360a335819b60670033e033681a0c04714238221180930c822113e8cef466d833ee56542c383f1414b0115e04714fc98ae682b412b8109e12b12163c3bae958a089f433b233b919de8cd603360336c0cd40d4f0353033ec958c4ac2023c231b9163c4aca42c902c9c1dd6c7dc15574ac44238abc1d115ca152161c39fe09480b0e058f0eea96e5b2068587075e823c231b91ffc32432336213d809f80a1f028801444143409fa04fd9206190788acf02b4015a495404aa242280397c0ea0075603ac81d801d940ece43b492a860a95211a54f4163876bc3a690b1d1e0e51800478463723ff8945e4a7103a483b3c1e340f7b03e703f6c1fde0ffa43ec21e9148344a2d427a07c7093ce8cd7466d219b919ac066c066d833780cec0696034081b001a54044c4483a1901136e04980497832a893ae0c6b535b81880139c3d6e79f004794637afe5c94bc891b027d027dc0e720eaf03c00243809120c8703e123d9d1e748bd6027a3f86a52d21cd00ea40f0f7da54a5343f923ead4cc287a1427a0136957fc11e118dcbe6064e6a19a919ae8cda433722f5819ac066c066d833780cec0696034081b001a54044c4483a1901136e092f024c032a89272488716cc1275c1e7c84f4026d031ad4d6e062004e733cb87ff0fb303fe410011ffc49cd03a483b3c1fb607d843d229068483a04f40f8e1279d19ac0676033c819f01a2c0d1f034e0352c1adc044c4445127c093e40779446f211c1941a49f459e4c7ed85ada3ff8125e088b085422578115e098644bfa3ef9096c4222061b82f2d0c6c85c417932391d93ae8b8744c38363c0a180c06037604d68200325a823c4253c20ac93f60800847845ad22118093010a84483a25786736261a08f08b5b463723ff819fe0d7f0483a1901125e0caa24eb831ad0c6c8c3605c3a312c7e5c391d0e488e4a46c781b241b2c0dba12e681c484fdc16b208028a9a05eb1247093628e8703b103ead4cc287a1647721c410e228712427a0363c0d920d9606c701c501bec0dfe072507c890c6c841c061b830d82984100508f084794637324dc92ee044c433b233b919de8cd603360336c19fe06850693834ac1a8c0d6606bf81a9819f606ae0483a26dc152e06404497824e91954065804e7094a4930a887a021f039ed1cd6873643a029add3ac88e4746c78e0785ad23ffc911a846e046f211c1160c85700557a2f980be805b842e9124e5e4ed24e1910e494d466b019e40cf80d1606a58237908e08400423c3256c120e86804341219b019bc0ceb06a50223d152e04020423822d90ae00aaf42631dc38200224bc1116493902052b66082aa08af079f23e9d09e804da1748230dd274411e119fe0d2706958241d136e092f249c8b66082aa0f3e427a013685d20adb306cb0cf2d1c9409ce43100c6ba424075ca0343fd4a4438100108f0c88d64982211809306f0e08f0844c433b2335819fe090744978231c4a524849079f21d700f52c155026d2db387ff817d009620aaf4b180419823c214a00aa248df24771221c911ac9056486811310cec8cd6067f8baa9118c241e0800847845ad221180930040a4483a2968e85d223591e8c8b2452b8296891f4044c545f233580cf2067c71850cee4677a19b019b6067a067db8c28238219f119f68cd6066d92329ceec2d6d1f56a66143d0a1c410e2484f406c7836580e280dfe072502a390c6c85384a0f0b5a45ada17480b5c48d15330a1e850e208712427a0363c1b2c071407252508a4441221c916448c06465233580cf9230608008d1b145f210600988098f4348219b019f40470911b04784226219d919de8cd6066d833fc19f609074238024bc80d03c796424875c87ff9226519ac0d1b24528113119de8cdb067d81ab8160c8b0a42b888de820023ffc517c84180417814b00988098f4348219b019f40d5b9123040047ff819f00d380d5a2448220bc0a5808de16170a5b42b88237880d03fe460a4227a809b46f8a910a8e6b427a40348200211e11ffe4869643c8241d19fe8cd6033b035680898884690d70400423c23ffc125e04980226233bd19b606ae242481d7082aa3c79446302c190a58102a90ce8bd690b10400423c2241d19fe8680466b019b00cec067c067b81131108c040a4417811c4465c100108f0892f024c0113119de8cdb067d921240eb8415520a40ff9108e2882f68492d984755213d21dac3ff80b220e8603b083c381ede0f8f07eb03f691fbd0222113e86764677233bd19ac066c066d819a819ce0cf6067f81a141a360d270695834ec1a8c0d4f0354835981afe0d870339019e80d200d3a035301ab01abe0cfb034601a840d5c475523cdaa30240a43ffc0e880ec603f43c638200211e116b48c6e47ff11ebc136e47d542c881648164c0b2703a083a180ec20f0e07b783e3c1fac0fda47ef011f80fe287a061be22aad0ad80bd6027a02f980be8415502dc305200ba40eeb63ee31fac11bc857104178a5b85ad31f950a6805d805d70139846741001157c8abf45fb02118182c840a54c5014b03ee4100108e28470441781029108c084b86cf0400423c22d6918dc864063e3a10e810ec087723e4016e117ee34c60ac12f3f16b50400423c22d691ffe0907459d822381274b89c45fb816e1098805f417930263d081485c902e5023180ab08458056d02c2815ce16660800847847ff0114008a20452072f81d400eac075903b003b281d9c8769076ba23780ad80bd603a7305560a4431b91ffe475d032031e411cbe075603b003b191daec7561d6f0fff23c62a3000e88f18e08f08b5a63c182a5c120ec77502ab217d08ed416e21ffc0fff021c039781ccc0e6f073b01d080e88874603a423a581cf4a4eb5b3104784483b1da816b48fff02dc2baa90be80a57044581664b0f51da0fdf41ce5204c100108f08b5a42ea02e9817540ba717a6819710814a8be8d5d0fff02c883a181ede07e843f8a3ea90b1cca9a1ffc0fff234b11ced0b220e8603b083c381ede0f8f03f423f581fb48fde03f8a3ea90f40c37c633202b5c09e80be6120d090408bdc41558bdb0400423c231b91ffc0fff0320232a88e30845002288114811fc0e5f03a801d580eb20760076323b281d9c8769076ba3add11bc0ad703a731bac163e0eba520d090400a5245ee0ed2216592cd4100108f08b5a637511c14120e8a972383229580a5428be0205216e114ce054145d302ea8174f1abe8dde2d6a0800847845ad23ff81ffe0438043b839781ccc0e6f073b01d080e88874603a423a581d348e7a456b91bac0e7c852902ab229fd0a8485f4515d058c8da10b5a47ff03ffc15fc46c5452b014a80a52053e029e016e18d9c8438072f039981cde0e7603a101d110e8c0748474b03a691cf4873e456b890684a9d1a62080084784483aa2f80814c6c7129027e385ad21759c54c100108f08b5a47ff91ab4120e9da4454b816650ae0055642fa013180b70841919cb8a2f808148a6702a022e981754065c424d084f8200211e11ffc0fff021c021dc1cbc0e660737839d80e84074443a301d211d2c0e9a473d22aad15ae241a02cb090408bdc966a0800847845ad231b98d164326421d021dc09040640626933f28200211e11ffe0451022902298090008de233da9f8016b4a6750261226190a8085d849cb0b5a47ff919c80b70852a2338215090b328b8b15cf0532133a854185ad229fd0ab0853249c542de42b49183515fc464c63269198c8cc2c61b0fe30fff1a19874487ff919500fec87c1232b0227d19de8cdb03508bbe50a65191a0948322f1def0fff2321a2c3c163e32061a128b038775518fc76bd19141dae07f1074d01f045f5f127e515e29fe8c36463f8c8107b81e31a1291738518d6312c100108f08fff0228811481d8c8b1f03a7212904052237e0800847847ff810e80e88b19442c6019d919de873e466b0336c0a520d660350899d42a143ffc8c3e8b1f03dc0f18d5f5f127a8c1eb20605130bebe16fc11e118dc8fff02c902c9c0fd0858c058f81f711dd6852902521aeb99030bebd31bc11e11ffc0fff22a6a114011fc08ff02400397c0ea0075603ac81d801d8c8eca076721da41daec5e7075ba2b5c4834241022f7105548be484f40ea925d752fa82d5d167c1d7a4bfa2d6e18dea59a52eba30590ca00c36467345c1044fa19d919dc8cef433c233580cd80cdb066f0346c1a9e0d66035b035fc0d2006a1069b82d6918dca6751e33016e10a64054042620bd580990898e43202153817ee0abe432c032b8196e05d944bd051685ada31b9094404a4051581438144c074e44f51162d1acc8d67435a233580cd80cdb033b0347c0d88068e03600226d098804da17ab013210ebc864045f3032a80ea8c59d22b2a16e418962e3818d70b5b4637a2efc0bcc05e822b222e1d1576055e038a238ad0cb88d8f06cb018801c8e0728127f0c6a85ad23ffc4cea38c1026d016e10ea885d202990c7b016b68c6e4637a346c1afe04c422b2219b00d202f5602642190117cc0caa22b2a17a0170e87144715a363c1b2c0710072b01b780e50324557b0b10383254943e2b0c3ffc0d400d5b4fc50c6e4637abd580990864045f3032a80c9486190280818d90e488e4a571c21b241b2c3d0d472b8bd85169c195216b68c6f47ff03ffc8a2e861103090322c0c8c0c8e074b01d301dac0f7e07ef019080c8807fc47f5a1ff95f5e439a03ed22b5c85be8479425101290510e8ef6467fa1a0913d40cd6066f031a91a960d4a0723a3929152e0d8f06cb036e81c9c071205aba16b121700596024722aad166c05290fc10ffe07ff9142d0e8c0f7607eb03fbd1fceafaf21cd03ebd15aef3e21ffc44fd473303bfc1e1c0f1a478fabebc8734267521eda1288094840255ca30400423c22d6916b68c6e47ff03ffc89a08438021d021d810ee04810241039781cde0e7603a101d110e908e9a58ca219d919dc8cd603360353c1acc0d7f03480bd580990864045f3017d00b7085d22269039e915ae2b2205c3a17a1e7cc2fdc0a64158208028b5b6254a1498149e07b007c783e995f5e449f6261c2df82370aeed5fc42d69128e04a402870289882008ee6467fa1a010d0289ea066b019b019b60676034b01a501136a8ad5844abddd177e0baa04db8b6105f183e2e1ffc0fff2239a16441edc07e947eda1fc95f5e449d216fa289931bd0e5016b68c6e444fa19d919dc8678466b019b019bc066a067f8346c1a9e0d7f034201a401a6e04c4177cabd58131c84c842e9014c809b406405a1f02fdc6466af58038821c4987328d8f06cb013b00e280e4a05c3a17a0575618da08008c6e61f6a2efc887a3edc044fa19d919dc8cef466b019b019b6066a068d8353c1afe0690035301a84888eb2396228813105df2af560264214c80c80854045fb829580a9c26990ac10400423c231b90b240b270555a29580a78040a4223436785ada3ff81ffe43db474301d841ede07e847ed30fe83f8c1288128c09470513110d40fe207c11844a62b85ada31bd1ffc0fff22023103513d60738075701ee11ef4b20642f40179813d40b87619301c511c548e2b444da1e711b1e06c906cb022280e200e5606ed01b780dd0072804c501368618a324557b0a19290c120b4e5bbf3089423c231b90b240b26059390c9811368446861d0b5b47ff03ffc87ee262b474301d841ede07e847ed23ea90bd005e65cad0ffe07ff81ce01d5c07b847bd23d990bd005e6056b9063a1ed21ce01d0c2faf216fa2518128e0a261443a752419fe8cd6033b034fc1a96089b531bacc89456cacf1e1bc100508f28ffe07ff90e89114e0454048b03ab80ec20ec74767a1214121e076c57d790ec00eb88ad721d90227d0cec8cee466b019b01a8c069003530f8c50ba443b321db228fc7eca2b3c20628e9e957fab12826d0cfa976d413b1595412880948ff3e0ab242df425101290510e8e9e467fa27a811d68cd6033b0226d111404da67c30ffe21c901fc40f8207c207fd2bebc8726c39485bf040061b630d8d088c082e08152675611304da5ccb0b5a617630d6c7db8089f433b233b919de8cd603360336c1a9e0d66034801a844cea3c660fdf216e113bc09da21b9c378823c231b90b240b27155d0fff1e1ba3dbc0fd0bd731f55047842990f0dd08f8047e21b3a11196edc31b90a644367032022fddf12411e118dc8b2605938abf823c231b90c808907424922a7c157c8cae7c450478463723ffc0944094604a381290144c431f44f5813e00f70b20644f50100109b42eda07b330c9811368446219f235991ad48cd603380347c19be24e6131d0b5a533a81e7163dc895f04af016e1200c85d20299033581a2c0d1f069f813090990854044b782f980a520f4e43da214245f6ac65a0cec8cef466b0336c1acc06a1133aadea823c231b91ffe42ef42c902c98164e0f6f03f423bad13d404da176d03ea9861c8446053342f2991690c284cea38c18605040046b3235a919ac067006a58337c5bd82aae08008b5a533a816e10a640540452b01029200c8cd7466b019b01a2c06a802612175855f4c651157e973a0ced2faf133a8c69131bc3ff81ef40fda19e32bebc85be8a261443a33fd19ac0676044da111931bcacf1e2443ff81ffe41a103fe01d200e920ece076783c681ef40f7b03e703f681fb60fef03fa23fe9517042c9456790ae9275c3ff88578851e13f7236e90dbc8dbf46c7836581b340e47071581ca9952d0a910ad031ac17d78cf19088c303818ca219d919dc8678466b019b019bc0cff068d834ec1a9e06b606bf8361c0d200d371443be8385ad23ff80fb0a41d120d0ca9920ac1f1c0f91241640ef284a404ef0f885111441ef451b828ec3c9a4275468fa1a411a4c8cd60336019c00cd40cff06a3035981a2e0d4e054b909e00b7085f419e482abd0b2c05ac438821c491b1e0d9666730b5b42e9108d85c3c11e116b48b5b47ff0f19884aa866a466d2337d19ac0cdb0338019f00d1c0d6a0262016e1131c85d2025702e1d847007a447df230d851b48636424c01c9111bc86c90455c23f8200a2d6916b68ffe2108816e10ba40b8752dd108f884441dc344af01e9121508c360211018d910568724441b01b240de4271e1a2c8cd6068d81310131c895e40c725b74b833196820023ff884441dc3610f225780f488d074342242a1186c0cd60336021180c6ca8be467d023791c8e88ae8427040045ad22ea8108e5a361ffc1dc344af01e9121508c360445818d9201e8e47542c0363c53863efa0800840145ada3ff81acc86b4466b0336c1a0e0d1606b701a040d1c04c404c7225782150842204238222c105684c24807a10701796a8580547217481f7c8a6f05c3a96dd0c34254e4a9141c14200211e116b48b5b463723ffc1a3e86904348a1a4919ac066c066d833780cd40cea06b30345c0d340ce603581070c0b7085c402fa0257c67920b874ee1a9725180e0538025b0211c3c18888f42052141408f40419428b222bc0c98166616b68ffe83493c66020022d6d1ffc41a846b321ad11ad48cd6066d819c01a2c0d6e03470337c0988098e44af042a10f488847026122f2d0ba43d0d170f0b5a45ada3ff80b7085d205c3af4343d24100108f08b5a463723ffc82d44146421c010e810ec08770240812081cbc0e660737839d80e84074443a303a581d34856c02c702f5882aa4148039821290089886764677219e119ac066c066f0353c1acc0d7f0348034dc5eac04c84320217d00b70c17116cc0e7a8637215a017ee0561465b832b813bc145a0800847847ff8114008a20452072f81d400eac075903b003b191d940769076ba15b00b1c0bd620a59054982a8851e7d9b414820a8874e96cc0eb782b40227d19de8cdb067d8277846f412880948074e44f5013698ccc3ffc82420fe707f583a281d8e078903dc01f280fd007f65e31a2f580944094702520a21d1ddca4f6067fa1a0913d40cd6066f019d81a3e0d1e2093a2b3c15ac3ff44d4f197446cb038f8098804c8426d1d62a061234591a2e868c466b019b019b60cff068d81a4019de4108439a01d481dfe0780078703c3c1e2e0f1e078fafee0816236dd02b63faf94601030c8208856c79f140fe42510251c094902be0f600f8f510f3edc044fa1131159e05681fcb8222881dc8519028e01478147e094b04a70ba5c7ef2f98208f28c6f60280f98117ac40d24237101500802847960711010206cc100508f28817020701218091004da1a1d228bd495cb66009883f524264228ec09e80be65c9904794637a2f587fa884f9027d027dc0e720eaf04870321c1ecec0700ee304016035047982b63ecca018235990d688cd6066d819d80d02408e42510251c094824f6204e902c4815e8f7e07ef2887877f83c39443d02790ad0056c204c10264814289eb039c03ab8640c87c144f50136817acc666510e8f6f200087f19275c09b87bb03f59443d0260812ebfe30fe53ff11f4d40911443a27ac0e700eae19e88f66874301d841edefa76113e844c4567815a011144086810b0faa54602d98947b3ecc9e7c0a3007f2e3fb520319014008f28c6f6037a13e409f409f7039c83abc121c0c8703e123d9d0ee28bd604a7827a9fc2cfdc10802847945eb101a1fe94229c08a823ae0a3c0a3f04a78ff101d3cad0608dc4058428c814700a3c0a3f04a582538687c2bbb1a233f70823ca31bd80a04046427d027dc1ece84da521904794637a2ca81656266147d5a1c411b1e0e0703010ace8200a11e57ee08bd6201d900cd0818048503ae2fd511476f8ee08028479443d839ed80688a3b0517a90c826d3fc496cc0fd4909e83cfa0ad83fbf42510251c09480a26127b0fb3080488f1f53f5227a876dcf3e0802c0fa603b601fc80f840e9b1f36a3bdd14760a2f051b0279c09e44e0e17ac400e44f581ce01d5c07b007b70fff59034ffa50ad03ff11ff1900050e720eaf03b8a27a832e88d9606f781368866cfff11d0c07610775a27a9ff2ca21d19fe8682466b033780cec0d1f068f0226d515a84c466c1040145ada292c0a4c0eb603d901f2009b4ba827fcc8eb603d9253f9ff1bfdb826d2daf874f3fca823ca31bd0c920e8703b1012280eec89ea27d73fd4439c83abc1ece877144f501368df34100508f2bfcc4453811501d3c89ea1fb288eb9fe4227a80e6233d11dcf04da1fe20cf445b5e3b9e08028479440b8121878d639ee7db83f3f044fa11310ad0088a14603fb782c70f1f9f660fead0e68075203c003c3c1e2e0f1f4783a2f587d9c8a3b5ca90b5b4637afe7917be05f002f883fd91f5e8bd6060b238ed1b1e0e0750ab3f97023cafe6512363f2b7f293f2b1f963f78875b01ec857be3e9a08f28c6f5fbc213e409f409f7039c83abc121c0489064381f091ece8bd61fbc8136815340522557f837b90df085ac43648365c1c340e3f14ea059c851fb3e69fb7a14640a380a3f04a78252c129c2baf03b63df39fb601db01d36fc5e0802847945eb0fd69081804851faa075c836ca36d90db88d8f06cb036681c9c07120393016b178e62d5e080284795fa9a205c090c0e7b426d3c6b99e8813687d0a8d9606ff038ac1c940c6b431b2fd21186c3cfa08028b5b45c3a177017760c1b4547215290838a9be0cec8cee433c233580cd80cde0335033fc1a360d3b06a781ad81afe0d87034201a41f6f431b91afe0d875cc504da5d2f04ec051d81478145e3f255f1907f28200a2d6d7e3c8a4b029303ad80f64ba4a7e2c07f103b601f081d363f0c1b6e8cf447db413d00f400eaa079d0fbe97de886904336033b86dbaa4ae0cec8cee433c233580cd80cde0335033fc1a360d3b06a781ad81afe0d87034201a401a6e06c67d753ef44348219b019dc36dd19e88f3e85ad2f1980b70be3f42b40ba095e9a06764677219e14d420cd60336033780cd40d1b069d8353c0d6c0d7f06c381a101a6e06c67db5047844832e1e94600fb307d74873403a901e001e1e0f17078fa2f587d9c84f41df51725451fab4185ada31bd1534061103090322c16ec064203ff22f5818ce8724472521b241b2c071c071f017e8ac9cf3e07d628eb603d903e3c1f4cabdf05eb0fa0d29fc31b91ffc0fff1f43a16441d0c076107b7831d818f607f1433202f587d4484f40f410b5a5e33016e10ba404da7d3933d11f550b5b4637aa4d87d0aadaf06cb03bad1c560e4a04ef02e1d0c6c8516559d830bc1736050502d622d5d2e5e34570c953e6642b43e83823ca1c496d54100116b48c6e5e33016e17c608a27050d813105eac098e43202257812fc097a05fb81029088c3431429a0e2710cb017660ed807c2074d83bdd129e04da16e2b19985ad2f1980b7085d21f1a8f97c0ed8f7d208f28c6f45eb013687c763e50427c813e813ec09f7039c83d9d47b2bdd74445290c86372f8fc7c860e7b149489fb85b5e04c417ab013210c808be606553c9d823cab66155fe04865625051e027a03cf91cd6cf4608028479448b01030090a3caf0eb907f2426d0ba5d09e81e86763c2d6a08008b5a463727ef95e9a34c605d3013100814af560223019010ac4b4e1065b85168226219d919dc8cef433c233580cd80cdb066f019a819fe0d1b06b3035fc0d0806900346035ec1a6e3dd745df8f7641ffc3e0643fe22f587bb01ffa7bdc8bd605e7017a47bf83cf81ef883e980ed828c07bf73dd81e3f0b5b45c3a1c511b1e071013308f7c40f840fb6474dad988262013210be8f43a1ffc0749076783c681ef607ce07ed83fbc0fb0bde1120d07c7078ccf43e1ffc0afe1e8b22c5c51708a1b050f097a07df4c90d78ccf43a0800847845ad231b91ffc3d4542828286c09882f560264226390c808be602fa02a98095c0caa0507828380b70890742e902478764404924205222ac08443db61ed0a3fbd0cd2f3e208f28c6f47ff01918191c074c076b01ff10fb48669026d0bb817aa20e3b471fa363c1b2e0dba0713012394fdc7ed67b3ea59d64873d480200a2d6d1ffc3d511ec281d241d9e0f1a07bd83f6c0fb08f5b5e8aa9068170e8a3f051d841584b3a082b43d223fe914be0c36133c26b79ea50100508f2bd78441382458122e040c03ae21db11d5684da04f33c6b9eb921cd00f000f0f0783a136972a4f5c109b4a4ae09b4040145ada2a68112c060e471da1c791c7e8d8f03648365c1b1c0714036701b481c5e0e260415a2e1d08882661052f810850ba290591ea983bdd186c3b7a793aa8584a6f0afe058f01638162e3d4a077baa3283f0c13210be896761d6c07b21780253f87ff0f4e11d6c07b207cd01f390fa20669129fa2c780b1c0ee65e320fa685ad231b909882f560264226390c808be602fa012b8195405b842e90f4a10cc43c7a64870ffe1e8101ff00e920ecf078d03dec1fb60fef03ec2f458483a241a1e8aa28fc12bc105610319f2287ff3c7685ada3ff848340b8743d22f4341ff489df4b3b04f4061b0943c0c6c8e4747252363c1b2c0dba038909fb9922cf3e079ea873403a901e001e1e0f1e0783af1bc09b4af6216b68b7e026d288485ada31bd79a68611030901918191c074c076b02dd80c8407da485c813685dc08e3b471f2363c1b2c0d8e06d7036e81c9427ee1e6d22c7879a8a3da18ce1cbe0fd22402d0ffc9d601e320ef68200a11e579043cc1443d021ec081c0e7b426d018085dc0a92b4ddf013511c76850906c78372c25e4f1ec08f28c6f5e5c216501f5684da03010d0f8805c100508f2bcad448b01030090a075c43b62136878d684f41d553ca7026d0a4a44fdc3c7942373c9d823ca31bd09f409f704870321c1ece84da14a222b7929bc31bd5b300fb6426d0183957760e3b438f238f91c7e8d8f0364836581b2e07210727039281c4c064a42d622d5d0ca025cd5e39a319d0b4009e618ad0afe058f0163878f60ef75475a27794654978013be145a28180ee743b8ad98945c22c7878c81de618de8c6b431b232ed75ec2c780b1c0edb5e320f1f85adaabfc5600ab1242dcaa6f82fa0257c264c13c1a2943ff81ffe0fe703fa23fac1d140ec703c481ee40f9407e91e0fa13b07844f1460b143f1e701e31be0be804b109930fff04ef0276813be07a2477723d5d64863c470fed2675786f0479527b09add1c8e872646c7836681b1c0dba036e0416468ac08ee4477a11a008b8123a08008fff02b48227d5cf82ef9433b233b919de8cd603360336c0cd40d1b034801ab80988098e44af0102914ce9f8a1ffe09df05eb07f687ff8ec711acc8d67435a235a95f5e8cd603360336c0ce00acf02b4015a40cec0d0e068b0347c1adc0ceb0344835d80d880681034701b0019be07d65daa83cb9136c04004200a2a680c043b830261212d877c4908e4715238ad1c5c86c906cb036681bb40704038101b300a98364c0415a10580814896e04238997508988449043f3bcd8637adb810a340cca0333019291c9c8e4f46c781b241c760dda03062269d135689970445011240898bba6043f90478200a11e518de8fff054d012d8774c908e438a238a91c568e2e44c3225b81b1e06c906cb03668095c0f5746cd81ba81b5e06f403820396c0dbc0702039401b300a12048e42a6020ad0a04099e430402fbc71a0192a16b68c6f47ff82a686dc08a3a0665019980c94898644b7039391c9e87284394a12b81eae8d8f0364836581b2e06ea0382038780e340e2b0703026790a980bee05c3a14e015948bbe43140b4b82002100516b68c6f47ff82a68177e36e0591b233280ccc0bc70325239391c9e87284394a363c0d920d9606cb838ec0e080e1e038d01b281c560e0603062153017dc364c05c3a20ad532e8538020b011241594840a45a5acf29096c096e05df218a07abc100108f08479463721104089884c4026d018085eac06405d93a2efc70423b3504bfa25780814888b0483a247813f404c845f3018311c768d8f06dd0373c0dd8048e450bb9408200211e116b48ffe042382ea80972888f45fd02f2d0a0c0622049b8978032e4100109848986442382578823c10010990898e4553341182dc269312724100508f28b5a45ada31bd1ffe0a9a026d0e2c1159e056802b481f590c043ab54331014680a4232364665019980c948e4e4727a1ca10e52872a52830363c0d920d9606cb836680dfc0e3b06ed01c101c3c071a0365038ac0dd20e0606df842380a98060c5b2602f98105684161d5b83cb917dc0b8742e90a65d0a7005b84445011241594848e45a5a247875aa84b605df215e03e44841c151d0400423c213091a2c8d1743462346919ac066c066d833780cd40ce7067f834ec1afe0d2f06b5833bc1a6c06be02052241d14d4044c58658213d0aa408c60cc68b969ca02e304f24c2a68584428d3161306ef8727839ba1d0b0e9387516ba9d060da38ed1b1e04c25c608372c0e000e0703462bb790a980cdb02e93a8f854d04239179c0e2a4715a13090d920d96034621b980e080702066d8153019de364c1ca0271d1d0dc100108028478423ca31b918de8fff054d03cb9701a8bd6084721fd90e288e2a4715a13091b1e06c906cb034591a2e8d1a471d81c101cb607020394033580cd80cde060d215300cd40cff06bf819e80cfc06be05f78d9306cba370152f0019291056b662028c8d15819540416024723bb90c80840a5c80a247818560907445b0231927dc100508f28c6f47ff82a68096c38fd4335233580cec0d1604c3212b874360f2e5c06a42390e288e2a4715a1c591b1e06c906cb0365c1b3606f1071d836bc0de80704072d81c080e5006f0060d2153017de364c1b2e8dc050c94882b5b3101464091c844204930e33c137609bf0f45098b0220826280898888a09a9040145ad22d6d1ffe0a9a05df8e0351836898b0220838ed1c7c898a06c7836584a0c0dcb03800381c0e1c07140390839381c9407f642a60d930105684161cf9a12d81754365502dc217105c3ce7985dbc85d21cee0411d0cd48cd6033b0e501089885090445012f026a42d6d0b88095f05c3a25fd532e868c44450336c19de113216b48b5b4637a17480ba80b875ce7214240a18064a4617818d90c68858918ad0478423ca3ffc728089a744d5219d90978888a022483358091c8ce7067f82478109e8907446301e8949ec9ade08008401423c211e516b48fff0517828d8731a8bbf1c06a262c0882394044c5019d919dc89a744d5233580cd804b60445011240890066a0673833fc1a3606900247220ad0988091e020b0e084120e840a576f21750109e88c6046503bb909e43d5e08028478423ca2d6918dc8c6f47ff8e509096c38fd44d3a26ad0cd48cd7466d22629111404490224033580cd80cdb04c58db81091c882b433b034381a2c0d7a036101a180d0206c005eb04239123c0442020b01131130c890743fb21c511c548e2b42aa02a9c095c25e006c781b241b2c06ea072d81ca0133c8bef0325232a80c80b94302dc230a818be8c9e43d121880143404f10330a3d5d167409ca1275260516b5393d1c99a262c0882098a507117cd19df0dcf437421ba51b1e0d9606cb838ec1c56072944ff04014637231bd1ffe0a9a07972e03517ac108e43fb21c511c548e2b438b213091b1e06c906cb0365c1a2c8d1a4378838ec0e080e5b038101ca00de00cd6066f030690a980d7f035f02fbc6c9825e00325220ad195406405c80a185018560fba43d12118012cc04f104dd89c687ff8317d0c40343f0cc304004200a11e516b48c6f47ff82a68096c38b602dc2e3041e5cb80d484721c511c548e2b46c781b241b2c0d9b071d836bc0de80704072d81c080e500c1a42a602fbc6c98064a4415a143029ea841604d5a265c0994040a4224825b8091c8f5753a7011e518de90b15a2b02498718a8cbb056521510150c108613ae866145a388da845b08de82208257c0be80986468b2345d19ac066c068d81a400988263e0802896f025c09975208e84484bed0fff1c0f0c90c0fecb8960fdf02f59c06c11e116b48fff02ec02ebc0a808541432e229580a52049a045b023782c24100116b4865c42b122eb8109614da0800847845ad231b91ffe0bbf1c06a1104113e86764677233bd0cf08cd603360336c19bc066a067f8346c1a9e0d7f06c381a100d20068c069b813105eac064046550e0845dbc85d205d501750174c0ba717a6825fd081487a242570108870aa38671c1907d68200a2d6d18de8602056b0a34c1836882b471da1c791b1e06c9038a039381c5e0b874325217d9c1e4100516b68c6e4637a3ffc0a220cae02642e0e817cc07d6430102b58182ea8d3071da1c7910568d8f036481c501c9c0e2f05c3a192914be0c3a0ba30400423c2d385157c888e022302a7c7046241e70602fb40a2d0400423c231b914340a0f065b81321131c8907455f21589153e04460249220b8823c2d6917140b8e131f25061c08381a82c0a5e883108c5f823c213091a2c9d4958d609c7d19ac047a1314221fd45f412d9c05c33280ccc192a1ffe36e01e5d040045ad22d6d18de8fff0fdf03cb96f748662028d028f80a420cca0333019291c9c8e4f43942363c0d920d96036c838ec0da80dda038d01b281c56108e1bed01f596eba8602056b0211c0970060c444f29c7c0b708bee0677a26190b920b87466d814e0177c8d7b6df90fff02ac8ba0963583763033b233b919de867844c3233580cd80cdb066f019a819ec0d4f06bf8343c0d4c0cfb06bd834dc6f7a0eee5afb065d163b00c0f13570400423c2de29b9bc100108f08fff054d0db81211c87144715238ad1b1e06c906cb01bd81c760dda038201b780e04072802a60dd946ef2ae8258d60dd8c0cec8cee4677a19e1130c8f57466b019b019b60cde03d1219a819ec0d4f068781a9819f60d3702788dc3d68ac0eee5baa2de14208e882e046f212644674100108f0840202130211c097027df53ae2cf2408f404401a77adf7820022d6918de8fff03eb2dd750c040ad604b70211c09700c1a444f29c7c0b708bef033b233bd130cb73f0c950a2f028cb70f97412c6b00cec8986466b019a9b7143ffc0faca6284301021fc13569047444509c1033542d6918de8fff1b9b81f594c508602056b0997510fe0c1a444502fbc113ca71f0325219d919de9e494db20261919540cd6066d817240d780d7f06bd83119a9c4100108f0ae8258d6019d919dc8cef433c2261919ac066c066d833780cd4068806bf835dc19f60d7b069b897800a2cb71b420102128108e275c448fa4fb820022d6918dc9047425ca12c0105c0baf0238a317d0b020c9a185d0fff1b8081f595d04b1ac033b2261919ac07a24335027fc6dc4052242848f57830102b586cba0c1a45f7b18b83100c5f87ff81288094828874777233fd0d028cd6066d8345819b406b407ff81309130c87a244ff8279c6dc40f574284814890dec8d8f038a108e8200249445ad4da3d09d80a366db905685d0536d5420023ffc159e0ad617d78daec3eb410051ffe0a9a177faa4a41b2c06ca06ff038ac689a8e3b438f2363c0d920700070381c381bac054c1b5fabebd0ad0da7208008fff1b4f215a0635836a71741219d919dc8cd60336019a80d4c36a35b5429418130c87a2427883d5d12dc096f0cd7040a87ffb6a087ff812901ddc89e70f450fff0261294180fec84f40f45040147ff81f590c04364c0415ad13d0802847945ada1124091c84421b320d9a85c3c100508f28b5b47ff82a686c948acf02b40bbfd525207d646cb0180846a028d31611038ac18368e3b438f2363c0d920700070381c381c9c0dd602a60d9301056b65d1b31012390884366405c3aa65d0a7036554268013313f5604200a910bee025a099e823ca285c08920522449d8ace823ca31bd0a040a0602472192908920b4a159d0c6f54cba14e033fe84490fd222b2919760578169705390224056685ad231b91ffe2faf053b8d1906be084a204a30251c09480a2b02870a21d3a920eee467fa1a010d028d06466b019b019b60670033b0352c1af40696036201a500d8235f617bc22b580facb5f8044da2228515ab5ff5b018bb79335c05c419e4826194a0c346d45c501fd91574055c02ac2d8300c808c96059703ee91f8eb39a580c03658858c3ffc0cb886200635a3f1d1c94ae38580c036596fac2d691ffe0baa18188fc785ad2130912fea5060cd729b1d174ec82a10fc087f4fd10fff057f02c6c49ec8fba528325e8823c211e516b48b5b454d0d63910fc087f022009fa05dfea9291611036581c56344d5a22838ed1b1e06ec03800381c0a9835b542e202e1d17fe35b9138f822790cec8cd60335033fc208e89074211024bc091c85021a9323ffc112c04b604b703d5d0a1209ab42912112968ac0538077727e9115fcd0921ffe088a18538a65c3eb42d691ffe05b85acf81f596b5484b605d5025bc3c9232484cbb35a5545f233581a1c0d166795271f044f225fd19dc866c068784b2823c22d69635826b117412c29c4d4234c60823a19d93c928907425c03358174c0d4f191d34318200211e116b48c6e47ff03ffc113e86764677233bd0cf08cd603360336c19bc066a067f81a140d100d2b069d835181a9e06b106bf819c80d080d0f069781a980d720d77067d81a301af60d371a4aad4ad111c04460483a10296a6605b842e90d5400984897f5283012b8105c041803fb21e89695c064045f5832a80ab08b2f02488d4dc7dd4100108f08b5a463723ff81ffe0baa05d782619095c082e020c01e89695c064045f5832a80ab08b2f024883ee9185c353703fb2978062fc31bd1634250f128f864a823c22d69679204b004c321065171404900ab10b5a5a6f216b867923524026122e384bfc100108f08c6e5a8a218e017ce055842cc019380c980907428b212700a0c1741421304b98200211e118dc86405a838241d16760a0f049d221280a6c34e104ff05168200211e116b48fff1a77826194a0c0b8a03fb21561165e049007dd210641634104743d12212812dc0c37127d89b1d0c6cb4591ddd0400423c22d6918dc85c8025801561208e849102130d3840a2c8cb6065b8562863721958195c158a0800847845ad231b91ffc05b85a618190117d60bf71a630158916760cb706570241d0a2c849102ac2d31d17541b64420c09869a4b897f85ad217500bb0130a0800847845ad231b91ffe0638064b0d2b036c884c244c3220b80bb02cda459d0d2b8120e849a1a51893ec61481fda0b3004fe09250b5a47ff89418174c05d403fb215891674059e423c23ffc0934049c19e783f1d1eae8c4e02c48142418d6a52a67e10400420c04b28200a2d6916b68c6e4637a3ffc0faca62b454b8180815ac28d312830bbfd183687f646cb038ed1c56071806c78393868da05b842e902ea8170e897f45f7012b836b610474211020ad14be05d14617819291954346b0c810b5a59e4a88885ad2b885679205b845d5025fd36b612ca1ffe09de04ed0277c0f448eee47aba1fd949ec26b75363a391d22fed15a68a6393a08f2894a0253048e8b17860e92f00516977fa8cc9a26c159914de3f1e16b68c1b5a24860e98d0064a85f702ffc5c3cbc05330caebc3e14369d0da88d8f0364838ec1c9ea482168e3f1e1ffe07e943f92253d5ddc16385db4ab8a68200400423c210e40874226a1d348b0f1cff0b5a4673835984e8e213e0800866a06b3010294bf6b7fa18de8bff0623af9182520eea8200219d919de8cd6066d819a819f6275d0815339a46cb01cb05d20b3e542d002d3821628a0605f78186032a420b8249419d919dc8cef466b019b019b60d4f035881a980d42340417a2b1f885ad214a80aacae2105c50b2650b00150a08008478433b233bd19ac0cdb0335033fc19f6040a5730890782dc214a91ee431bd0e50072e19f1064a95780b8785f70b87828c81470129ccf9a5da031be129eaebe0e5c2f61428601891352c31bd0db28db6436e2363c1b2c0d9a038a039380e240e3e18e681c985e48c71e0e4cbc9215ae24100c2523f785ad225bc09848ba7139f2e540f5304b212ff0b5a42e3017284c343ff81ffe0ff703fe01d200e920ece076783c681ef40f7b07cd81f381fb40fdb07f703fbc0fe88ffa59d8a13d03d24ce51135c33ac47ff0110500eccea464a804d964d3040045ad23ff8635804d903cc2c9a5128e0a261443ac6914d62040a44af0bd297bbc2d6d5d7885b9632d0b5a45d702e9c2a0413605f5e28b819c329fb91b7486de46dfa363c1b2c0d9a0723838ac0e54ca8a08008ffe199022518128e04a40515814380a200a261443ac951518c1d4903bca33fd0d0086824683215644d620cd60336033780ce0040a433b0347c1a9606b80362034780d82041618ca2131066be079844af098e87ff0ccdd177e333e1935a10050a120a1702860cd1d1b2c324a4858aca5c0c6c8e4743932363c1b340d8e036e020ad20b208d611dd04014365036d81c560e4a08702ca85105688d6639306f646f7a363c1b2c0714072703929950c2d6918dc8ffe0261226193dce99ae43d2215701574096f05d7827fc0cb80f5b4320214244da88c960f8e28cc98c5c99d414acb78a5cf83269594aa36581c560e4a1951239391c9e872a46c781b241b3406d1037501bd80e180710070f036fc3e38cc2a0a12a3f60800847945ad23ff80c6c8c6b5974a99d465da32ee1314221fc518c840a4497819a919ae848e466b019b00a040d16034f0148909848509132c8ca8c7adcb7a974143ff813b40f5b535b87a48200211e51ffc32a603ec2c6b05d0486764677233580cd8066a067f81a140d4c040a420b021fc652e32af1936014890a0a0509050b83d6d091c89da048f0403d111c32c402d52caf40984898644b799ae87ff02ce80b4c893a457b0231c21c01de616b48ffe02cb092c4166c0fbe42960156117cc0b8a04cf216e1095c096f12ff0c6f454d0143019760c470291216a9632c05020b39055965491f1c648f24eb4709096f0b711f1c05ada31bd1ffc06364635aca5c0c948c4705c3a30d83d243ff80c321e9208f28ffe036f037bc0e2407281922a15a849d6ae82433b2335819fe06851936014890a0a0509050b8143064948f5b42472bd85123c0b3a0807a223812748462046381de527ec1f1c17922391d0e4c8d8f06cd036380db8433a1ffcc9aa0a4489ff0f49040047ff01e615e728441044fa19d919dc8cef466b019b019b6066a068d81a400d18040a4262025785e9a8a1f131d09461443aa31819fe8680466b019b00cec0ceb0447b194850b814318e34222844f4bc907e5ca3dc7adc11e5647e31be1ffc0fff127d0c8d83fa416b116aeadb7450b81430824c12682b1415090a8285325d490fff03348333c3fb411e518de8594059505aa87ff8b9c43fb434fd0d408cd60336040190d4c087f052b0aab82002c8650bc025fb46b52bebd0ce009af066f8bc7408148a5614ff040045ad215090a828a56177c21029175c066a466d2335819b60d7a036009780319426dc273430dc31b4241d08ac102a08f0890603b82129170f4111814cc30dd63290b5b42b60306d0c1c8a9645ff9d2b821a07728200211e116b48439021d01d2849f8c65219ac0cff510f044157b7098e4b228986866b034fc1ab49f8a08008d1606a581ae0098489864f73825b812de1d7e336f0479454d02d5d0b58893e02ce222f8475c100508f2889618e8811291056849e639d040142140215c4774beb0200c1ba01bb60def071f31a08727245d58e24c7143254387d8cdcc6e031b411e51c9e872a4364836681b5e0e1e06df8c6a10b4c048e449505aa85ada31bd185e0650064f816a9182e85a645ff83879170e86c91c551d494447271f8fdf2251d8d24100511d688ef421488db82208bf6d111c1fee4d17060102860c315182e97300a4505a65ec32b7616b7056c0cba2365974842d6d1c56a612113685141135318a63050caa05fb8938d7b0c377c1bcc09bb137f0def5bf30fff17d3874498c221a980a782e2159330d4f0358af448200a11e516b48b5b4637ac29510fc087f022001104614e30ea18760c43809b009df188f22178112e24d84218019a919b4866e466faa31919ac0cdb066f019c0125e0d2e034c8355c1ab40d7a0360035581ad425e0056d0c4d95d168d960365036d81c5607180390023b911de88d60415a1178107e083e045b822ec091c8dba46c781ba8627805b842e902e1d17dc05d144cf2194461f43ffc0b8830cb063322c1d14aec4d21ffe2fa71e5d0401423ca2d6d18dcae8b46cb01b281b6c0e2b0477223bd170e88d6045582ffc10568574445b82cb8091c864046552fa6820022d6909b009df138f8bebc4d62098642612102910940426025c025b80b70b10c4ea90fff17d38fea85ad231b9128c0a2b1443a33fd0d008681466b019b019b6067906ab835681af406a8035901aa85e888550054f0c3d1183e061018bf0b5a47ff816e115b405c9022c031990ae82c1e1ffe2fa71fcd30db44a30a21d112e28c6467fa1a0114cc0cd60336034fc0d5006b202a022a797a24100116b48c6e586622f6c0bdc04d80435822794d62067642052335814cc0d4f0ac1086b618f0c6e46150190113fc82f609b0c2fa167617f20c02050c1355047845ad22afd0ac0849a5bf50400423c22d691ffc26a1044f2b9f04d620907433b2102919ac0a6606738353c0d740540454f02afd0ac0849a059d89b54427c1118111ca31a5f4ec1ca08008b5a47ff03ffc6070044e57ed893600cec8cee4677abebc4e3e0cd603360336c130c84c246bf81a980d7206ae06bd89781827c1501156e2e21592d040044a381440510e8cff4340a1a0919ac0cdb066f019d81a3e0d3f066d034785f5404c4044daa2b5131caf77420c014c82a043ffc1fcc0fea026c0100116b48ffe07ff8277c5ff80f2e58188c0e049b02faf044da9c7c0cec8cee4677a261909848cd603360336c19fe0d7f035301ae40d4206ae06bd8a21c4bc02dea1822a66b90960041805d7818c918be8b07461582b7d6314100116b48fff02052792512dc05c902e4017284eb88c6642ac22cbc583c19a919b48cd6066d819d80d022887089d04004200a11e108f28fff044501118111c300d02052336919b606810483a24786030048e436f293791b2c06ca087022358105688bb0f450c6f450b811a421c08d9606e3837bc0e5004a142912169173f42d691ffe086617d787524130c84c24258016e10f44896f04ff83d5d0a1208d702912501c6f7cbf6d088c088e17fba2198ff74100108f08c6e47ff810290cd48cda57e72335819b606de468f81a640d02068e036003658510e090742620978021c089fa17ab0235c0a2c864045070f5797e92a21d19fe8681466b0336c0cec0cda126c089b822727ef90cec972649b10400423c211e51ffe04460447010290cd48cda466b0336c1a3e068103470241d0988091e04fd01321091c8be6050b811a40f4490e046cb2ec484fd019711676241e0ce00cdf5f552635443f81101344423b9106c23ae080084310433840a97c42f508637a36e91b7e8d8f06cd038ec0e54be4608f28c6f42b60423926182c2605aba16b11c568b3f02d003658091c87283a7725f7182f04310533014a84bf6b7f209b807a8571f8235d71e415b05dfe930c06cb02d5d0b589d2a3a6d04794477223bd08c4092a049d22ce82d541b781b8ebdb25e0a65d216b48cff4340a1a0919ac0cdb066f0347c0d680d1e179385b8823c211e51114088e5ec90b3e030102b5c37d2b99e120eaf3d048f048e823ca31bd0dbc07120394016a90c948b370b23122a844702cec2b1427ec17d4132208f0af3a0555a2cbc483c15b026182d2727d70b5a4fdf22578175425fe15ae0b3e1208061292efc14c818dc8fff055fa15810cb4167a0be81a48131f0a17023481680250c2238850c100116b48ffe07fb81e61135e044116cb0227d0b7086764677233580cd8066a068d81a40081484c402fa012c44c7c2d6d18de8c6b431b2312c0c482b9d170f040047ff0bbe1178c0a7a12fda35990d688d6a466b0336c0ce0067606a581ae00d480cdf0205221fc1134af0214432f04858b82c387dbc365977fcb88417d6155a156eba22161c3f1a161c3e2e18de8e3e03940306d0c1c86014bef2eb716b5040045ad2b7d00b70852a02a1234fd0d4086a143512b9f119ac066c066d833781454066a0353033bc0d7c0c66420522e3c10febb1a0c040ad718370b5a47ff83f981fd416e218de8602056b8abfc0b588c1b471f276ed1b2c065049cf0dd706ed837bc0e502ec9451701431461431bd1354adff0a45089a571305568637a37bc1c7c072802912305d0a02ae720ca0192a16b68e2b072502e1d189631ae135e0441131a8227d0b7086764677217d019ac066c068d81a400988b77208008b5a43350359808148a5a0b710b5a4295014f014ccba7e0e78afbe5be816e21ffe078942b6172595440ab15552c9b6b1c950fff03e401fa50fe4856c52ad073c15f78fa6838902d5d0b58909a450badb7843f0a319125eb92216b485b846b3233581a962e215cdb2c13444fa21fd350c1489140c192a0c48192a1a7e86a1466b0336c19fe0cef16098227d113c9bcb022028be82c40fcf87ff83f1d162c3bba1ffc067606a581ae011348beb5bd70602056b8aca87ff81fd95ca83eda0cb8190208ac237a16b48c6e4447024e91676055a17108155917b41902140c148a170e8ad748350ad703010904060dc3ffc0f129725456b8f0782cc8aaa87ff81e891cd62bd81e7d0dd706f7838f821628bef050301339182e84d10a4506200627013983d4431ad15f68e4746c7870a85ada391d1c948d8f06cb01c501c7c0b8745ff8c178200211e11ffe090742cca1a050ae00cdb020c9f94855b82a5d14dc8d474336069e86372155919362aae08f08c6e47ff03ffc13d604f604f7027bc09f00738075701df81dfe0f5f03d803db80f7087ba07bb03de90f7c0f7e047b823ec18ee063e03348b6740ee0894f02b62dcd85032b9c843f82958113490b30a8105d6109f0522450b90b187ff81ac5630c2fbc858c10011acc8d6a466b019c01a7e0cdf02a12295820542adc2ab433b919dea65743360336c14ac06a6034601501130c8532335d0501030c865485f30556822084c883440b05d200c8cee4677a29580cd80cdb02a021a980d1805320cd7012e4260c13685b9485881ed72dc844f3879c823cab7145b5865d208f28c6f4cba24c30211c93f646cb016b116ae893e036f01ca02e8886602093122a45a31744852b02f982ac4b6954d6e850a0db60e4a823ca65d117ac130c06cb016b116ae909a425002d18915431bd4d6e8e4a46cb01c481c7c05ac4b990b5782370b6241ecc8ad7026d2d8e920d090411fbc10011acc8d6a466b019c00cec0cdf2ed30bae14dd060216138906848206ee2357610020ad02d1c457f0136809b0b60616b48baa05d384e696b9213b00a3c2d2642c083dad0f68856c16bb21c415840389a16ae85ac42d002cfceb6410011ffc0fff04ef0b4990b020f6b43da215b0584c27ee16a9221fc113e8cee4677a19e10cd80cdb066f01a981abe06b90346034dc0b320516462f026193f7c041802582c628200211e55a6c8cd6033b01a64113c889f428b22228088c0441062d010290f22ac2216130b25519ae85020517019b0091cac75434b0118808d809ce1e9d0fff03588b05d200c859e033c2111819bc0d37028b2317836c8175c2e830712084d216805abc3ff81ffe28b4466b0b05d0cf08cde069b81b180cc8145a58c007b444ef013680800acce03e0aa3a457762d0142010b43d09e81e720ad80bd61634011c55902079c43c8a30dc13fe2cf0031b22d5d0b58859a57a72cd7166da11e50ad80bd61675a3358516889af03c8ab098592a850202472b3c016ae85a01ed70e26559d8482d1b2e0e3f5695040047ff8353c0d62100642230119010960f4e47b5a1678189c05624635a2fd85178392a58d011c216b4856242eb174184f303d3909b028b4466b034ac200c846404b709cb9634011c108e2acb3565aa100110fe082e026c0227d0cec8cef466b0336c1acc068c128309868637a1c401c760b5742d62306d197c05a03ad9079c5623ac8483ce2b2a00ad82ca7561327ee833b233bd19ac0cdb06b301a85636c16187b5cb274593e08b6433d219b019dc089e44d7ac9b82002100964e411185902079144ffac9587ff81a981abe059915570c6f561101489142e050c0eb6016b10e208e2646c78365c0e280e4e071f842380c948bef0c1d08b648032335833cc1001135e0441044fa19d919dc8cd60336040190d20082e131d1d0a24170479429121408091c85a00250a2d5d22ea371a16b4a5fb02a0a15090a64585a0cf88cfb466b0336c19de04d8582f0beb0ab1059e2e8304d81622a19d919de8cd6066d8353c0d620cfb04ef0100116b48fff0238211c5115e10064425811180b3c05624ba0a16b8174c79260882263a09e204641e9d040045ad2227d113c887f022081118200c840a466b0335d19be867c0687034581af4066c0338033dc1ad409de02382a2d1119ca50604c321309096489ca02e4863185870f6b836f2a4a51b2c0e2b211d06f6437c2363c1b2e07140727038fc211ca48219ac0cdb06778227d113c887f0223100694898478844fa22790880088e200d04005447a14a45156887f022009ac457ac840a4677a299819b606a1572b0400423c221fc088026a113588241d081488c6523d040145ada292c0a4c0eb603e40a3e857b884f40f3d0c6f536482f58151c86fe46ff2363c1b2c0e4e0389038f821348b5742d621839168c6e8a159e056805eb253f85eb2bcc843f811004d109a6215ae24100c1d089f444f221fd456c31bd1c8e8e4a46c7836581c9c0def25850c6f536482a390dfc8dfe46ffa363c1b2c0d97072701c4821348e4b02d622d5d0c6c86502da50519028e014781296094e15d7a1cf01d6c07b203e40a3e84d92a4da0ad8abb6096c26ae170e8bee57530c360f430886133d0c6f46dd236fd1b1e0d9a071d8391c0e540c17431b231ad19740c2f0c9506010c950cee542a219b008800b2f0353055882c0014a453fc1005153408960267226691076221a16b68dba46dda36fd1b1e06c906cd038ec1c8e0e5b0395031ad56fe05dc182f0c6f430302fbc0c948c470cc3040144bb826ad10b42efa17fe05de13570b5b4637aad6456c62663060da1839170e8bef038a238ad1b1e0d96072381ca018d68cba0c950b5b471da1c791b1e06c9038a03758170e84cc45cf04ce8637aad291c76871e471f2363c0d920d960727037581c9404ce4635a2fbc188e192a16b68c6f460da18390bfc05dc05f7831ad5318192a4fdc8dba46c7838ec1c8ea4c213bcacaa16b687124713236581b2e0e4a071faaf2959382a68112c266345f701c790d9206d206eb02218267411043f7ca6354ceb266345f7012d00e3c99c413350438072f241a84f5839bc0eac0efe03d883ddc1efe04d804ef07ef84c50887f022009a2133cc2d6d18de8a9a1580238ed0e3c8e3e54c50363c0d920d96038a039381c340e4a05c3a18d9185e8c9e533a31be16b687104389238991b1e0d9606cb81c501c940e3f157802e1d0bd0063645cd860e82f302ff860dca4a53f74100508f2a8c014ab02f585568848c040b8103855c4855953c70b5b444b0ab590b722a6f060da177054188c6b4725a365c0da021be16b688961562a391d1c948e4b46c7836581b2e0714071f01b401bfe0b874307217390b3c16782b142d6d18de86364635aaaf81836aa8f0c1d0b5b471da38f953140d8f06cb01bf00e280dfe154d8b878200a11e516b6a9e342ac8a96d08a808aa048b01030103c2a88154b238ed1c7ca98a06c7836580df8071406ff03928170e86364635a2e7c185e0a8e54fda189053b42d6d18de8c1b43072aa300c6c8c6b45cd8327c19748cd61c8e8d8f038a0393948142d6d0b722a6f060da18390bfc0bba02ee031ad1c8e872447252363c0d920d96038501c380e280e4e038e01c4815f6290a02d3092d02d442d6d18de8a9a071da1c791c7c8d8f0364836581c9c0df606ff039280c6c8c6b462382eec0c948a8e430c0530823ca2d6d18dea93644fb027dc190e0c8a15152a8e5547e8e3b471f238fd1b1e0d9606cb81c381bfc0e4a0713018d918d68bbb062582a390b4c0aea0b510b5b460da18390bb82a0d54c58c6b85ada2a6853140c1b43072a8351b1e06d1037201ba80dfc0e370723818d91736a71a08028b5b454d0a7ec1836860e5506a363c0dd406fa037f038dc1c8e2965431b231ad173605dc02fd22e1d3f600e2a429801b24152c8a8e46fd021580af229da0e28a81616b68bba02ee0152918d68dff46cb8e4b85ff82d6d170e8b9b05cf018d90e4886c903790138079d42d6d15340e3b438f238f91c7e8d8f0364836581b2e070e038a038681bfc0e4a0713016700c6c8c6b42d4216991896057911a10b8794bb8a6a417ac04794637aa6c913ee0eaf064383da91ecea9d454c522ff80a707e9215340c1b430722ff853868d8f036881b900dd406fe071b8391c0c6c861a061b817e93f6074ea08028b5b46c701c180e280b874297018680c6c87244725a1b241b2e070806ff82a594b682a3a08028896149b21030103c075c475da8d40465ea67a08028479444b01230102e040e073f239ed46a0232f05eb021bd4c0c1839532a9fdb464f81c51531618da17fc05380acd0b5b4637a306d0c1c8600119ca2e6c0c94863647272363c723c2d6d1c768e3e46c7836580e280e4a05c3a186831b42d6d152c854a4297014e0469c0b87519c8579038a422594ac4100508f28896056f0a5b509180817020701d0152b639ee08f28c6f54b1227dc1d5e0c8707b3a2f594a242a680e180710526f0401444b0a4d90818081e03ae23af917ac23501197829bc10de152a16b6a66145eb01c410e248e2646c7836581b2e07140725038fc0c6c8c6b460da1839173605dc170f0a9a03010306d377c09aa438f238fd3f48856403648365c1c340e2602ce05a893f7236e91b1e0e3b072382f5818de8c1b431b231ad1974963a0802a90f08f30dba436f236fd1b1e0d9606cd038ec1c56072a060daa408307415a008f084d804ef011c10cf88cfb466b0336c19fe0cef044fa22790880088e120f087a043d839ed0c041bbe13550b5b4637a998c170e8bd6060da18390bfc97de16b68c6f430082ffc3fae192a13fe148a0b440449159d0fa645878f8b87ff28b68284852282c707fe85ad231b91ffc0aab42ab22cb817b405c817d705680447089a82c702c5c3f0c1f050b181ed208008478546d01029086408af0238a19f119f48cd60336033fc0d08a2ea08f0866a466d2335819b60d070340a8ba86c721b290d988d8f06cb036681c7607280717227f86772a1510cd8068450b10400423c221fc0880404e0c948bef099d058e05870fcf820027ed023c436581c7c306e50b0241e0d0a24ea1ffc058e1ff50ffa45878fcb87ff03ffc0d320d8a03321a478294a88f82ea05b8820029ac534cc100116b4889f531a819d919dc8cef466b019b019b6066a06a3019c80d4c06a102a1229fd0ba8288a02dc22e28171c0556454ba29980814841944578a2300fc285861f9f058c05878fb787fda2c3c3f342e282ab498b423c42d694b7631ba16b68c6f45bf817000bd80bdf02f8017c8191e064803a303a3c1d94076607bb03e5c1fac05ba05bd032182330920b071da1c791c7c8e3f46c781b241b2c0d9706d3836b81b740dcb037601b481b940dd606f5838681b6c06f813f70a11542241100165e08ae09251d641f950400423c219d919de8cd6066d819a819fe0cfb0483a11c108e288c60457840a8457047185870fca82d622d5d0b2c0b3a13f903d69506e8a2f0200a269d1354842c09791fcb0899047953fc0a0480ef084a404ed89fd0091c974c448f024ac092c0b360282813380fbc8f2f44d781104504485684fe70478444fa19d919de8cd6066d833fc0d0a0cfb0483a231c12748470446f222380ae2769208f28a9a1402212100940093e02ce2148911d688be022f014114962096b13370401423ca2258091c892a0477a23ad085208db459f012f00894135208f2885e021a058543bc416807e54896c7d7c14241354a7ed42788f4793650479823ca5d31127e2d5e1db6894f2e4b0ad64fbd0b5a42dc212c80bb013061ffe054042a0a14a42c249a905ad431bd1ffe270313e2219a414740cca03330333c0c140feb03dc81fa41e5c87d643fb2192913be2506072729a2c1b1e271f037502619095c267a08008fff1353a9b244d62040a4211011184e3e27b942b60feb8200211e116b48c6e47ff03ffc0ad80e8a076381e240f7207e9079729d4c4edc84a204a30129014560a260483a3bb919fe8680466b019b01a1c0d7a033a01aa00d640d7613c583d5d4ec4a50604c321309084c04b803d1212c913fe271b42e482ce9399c2d6916b68c6f47ff825b82eaa897f528302e38095c24f602dc21748174c05d402b12213d08c410e049fb016791b2c0b8746550375c0e500bee0325228184cf411e14d42089e4483a33bd19b60cfb13b2a27693a6c9d8513be09de127b270193ae09c0515fc24f644630470820022d694a0c098642612792536c8084a02e4a73087ff813b04e8c274d07aba13c43d142d6912dc04c2539ca25fd171c05340b71047847ff82518094809074777233fd13d404f2066b01fd91eaea5062eab0478535082279120e867644652028862fa1589195e17f208f0a6a1044f2241d0cec8cef466b0336c0d0a06bc06bf835ec4bc00c5f46232283c167624ea0d189d49466d82518fe4c100516b68c6f4284814890dec8dee46c781b241b1c07140727039681bac082b44b3026790c0c0bee05f782e1d0c948c4f0cc3259b113d0fff02b60fe7820023ffc4d4ea6b10205210884d92056c074503b1c0f1207b903f483cb90fec8f5745eb027980a120401423c23ffc112c07a25363a27fc4d6e84a20723a1c914d420d8f03648241d1b1c0da706eb024bc1056844a04b3026790c0c0bee2ff905d60bf9047944ff89add1c8e8e4a46c7836581b740def02912252d33243ffc0ad81f2a1ffe07e9079721fd91eae87a245eb094a40a1209ff135ba14891c948d961bdf0b8745ff89ab8637a31ad0c6c8c4a03130943d27f411e10cd48cda466b0336c0cec06810483a2518111c227a1ffe24eb0fad06010cc305b84259012e0260c100119fe8681466b0336c0cec0cda044f211182054100108f08b5a533ca995c4d16089e44a307524120e84c2467fa98f0836c11e1088c088e20f70400423c235990d688d6a466b0336c0ce0067603408337c120e840a44a30222c44f499d533a417450e4886c91c5f162e16b504005322225184cae089e4445810290cd48cd7466b019b01a1c0d16069f81a784c94261a129c123a17dc05e80c1d04794637a1650165416a21ffe0f574301014244d5c2d690b5c991a080086764677a792519ac0cdb0295019a80d1806a102a021029084c130a16b4a60505ad216e10a540a6e0a810400423c22d693a9209074261233fd36888cd60213012e01a7e5d5e0a52150a16b4962e4c57047846b321ad119ac0cdb033b01a04113e894604a38907931422518128e987e113e86764677233580cd80d4606b301a98152e9856080084784ea48241d09848cff4da223358108e067611370b5a444fa7ef80cec8cee4677a33580cd80cdb06a30343c0d72068c04c3269313dce05ae096511753e570c1b43072180017fc0be611ed25af82f3017a05c3c2d690bc00bc60b71096e09850bef0c95041610570c6f52a9a9669136c06500637a1c410e228d8f0364839380e3825050c950b5a4637231990c6486160615816e10c421902484831ba16b684da03010306918369fc545cb82edc5c3c96690c6c8724472521b241b2c071205aba16840b4404794ece8c6f837a01c88b9ec100108f08b5a4637213251a3e8d26466b019c01a8c0d4e0557a2928164e05ee152f040145ada20dd14c416b116ae85a14a9d08560537820ad0adc083615dd047945ada31bd3fb60b874325274280e5485ac46cd0252c129c0dbf091d0400466d01ad00814a5062d1925060b461e49866b06768637a95fc4ae4a58652c705c950b588a3b0388218391b1e0c9f43e504794637a28fc1296094e030721239193e759e08f2a56f4389236581c940636451da3f5830001684183685a8451d826d80e2287124364836580e380e4a12828636823ca95784ad005ac428f0252c129c06364247245fc723c31bd0e20871246c7836581c9c0e4a0325218d914767f6e16b68c6f52a9a28fc0b58871046c7839380c948c9f06179d8585ada306d0c1c9fdb05cda33982cd031bd3ad8864a44a581688ed741c410e228d8f036481c180e1055ae09c08de746c786f18200a2d6d14960526039e01f201f0ea41d151d04794637a13e413ec0f3a43e123da909e80c370270218d90de486c90e490d961c9509e6027a0f3784fd022b8165e04714249233e90cd81a12118c213e16b686190280818d91c8e872446c781b240e2806f2072b82e1d138e85f60455893c024942d6d1c9c872846c7836581c8e0e2b031b230d85c3c4be05ad42d6d18de8a9a032081800182c8b9b0bf506190c9510593e451fb60b71043411bd0ffe0334819a07fd432a832043ffc49e40eee42c807f6858f0163877bc3ffc0b2c0b2f032a218607dd43ff80ad8056a0fb10d960725063684af040a84af85b882fa04c9859d056282fa05b8823ca438120b258521b7486de46c7836580db206ca279f04004433010c02054100516b68ffe02540255c0958095a073301d400ea40eff03c001e081e1c0f0f078b03c690f1c081f02de092f9147e0a3b2e4b04d8123922efc17ac0f1f44ef891cc2e4a8a2f051b24ad8637a2a680ca417ea08f28a9a044b024ac443411e518de8a9a124c8269d0dd88dda46c781b240dd40710071b838ec48fa8dbb02d622d5d1834864105a32456823ca22580c0a0601123ea363c1b4e06ec04d3222280894893f05aba1c450d920dd604cd01df10882247f0fdf2113910cc0430033b25c988524129039523b6e0e2005ac45aba54c808f28c6f4ecf022580da80dda4841247008f304795234a252c129c048e46dda1b240da80dda484717254517828d808f28a9a12142180448a68d8f037501c401c6e0e3b1096016b116ae860e4ad685b680bf4848e449584cc823c211e518de889606d381bb01c9c09a64325222280894892f049f82d5d0e228e2643648365c1bac0e3f0a35018390ef88be60220890cc1136844e4433010c0128e1da521490478433b233b919ac066c067f8346c0d2009074262027e82644306d134e8e3b46c786ec86631d4c844b014641296044a134d0559026c2409823ca1bf9481a880e482a11e616b68c6f43020301d19ac38ad30948d9604a582538ea5c11e51c769d4446c78252c129c0dba091d04794637a3ff847e88594059503c3c0f9007ec07eda1fc00b50871047132363c1b2e0714071f8423809b40602183704794637a3ff8470884f9027d027d813ee0e6f03ab03abc1dfc078003d881ec81eee07bc07bda3dfc0f80048906438322809b48f6e0be8155a475c8f660b2c2aba0c04040145ad22d6d18369fa4471da1c791c7c8539029c0363c0d920d9606c701c501bac06f206ff020ad170e9f224fd80171010bc1059041b01e490ee28441025202778113e9fbe433b233581acc05b842f081f091e748c36027a04e18200a2a68211c8bd602f482f380e288e2a47172482c1b1e06c906cd01ba80dfc0e37071d836bc0dcc0dda037a01c880d98060204d523069089005fa4415a7eac471a0a8f4f369fac8537815900c520b57428f0253c11b409a74fe404bc8200a31bd1ffc0a9a113d212880a380a3f04a58253c129c232444138105008a00e5e03a881d681d9607660767a1da81dac040c040f03a79465e23501198a2efc211c87144715238ad086809de06c781b241b2c1fbe071d81c100e0407280753a15300c040c1a45f7819290b422031159506fe51968dfe85ada31bd0a700b87490581c511b1e0e3b060da1839158e06520b510b9f151d0b5b519c8306d1c768d8f038a07cad0a702e1e16b68c6f430002ff80c948b87439423658715c225810de8ca21b3c8d9f46c7836580e280e4e071f227f9018854a8325216700b4216a20802847945ada3ff8153408960247236e91b7686de46df236fd1b1e06c906cb0365c1b340d9e036881ba80df406fe038601c401c760704070b01b281c560e06039508b9445ba84a804ab825681ccc075003c103c581e2e0f1a43c703c781034081f02de03b6d110c04cc03be221bc086809de0fdf22efc152c854a460da56e80a608ac70eb605a88200a2d6d112c0a4b02930206c0820086f151f040145ada31bd1ffc0a9a114403fdc0ff80748076701e301ef40f9b07ed03fb81fde077942a6010d013bc22b045df87c703f7c0ffa515aa32580c9485a1030208a2815948ace45c3a14e4111405c40415a2279082c792641dc887f0220082f04198227a16b68ffe0f91280700f30a295464b0816d10fc087f1031a33580cec089e444508a74170e8538060385668200a2d6d0bf0099e425a0174010568539151d0b5b4637a2a680c9485a102d42167145140b87429707760547414e0180c2b2a16b68c6f48cc089fd0c240c2607e722cf814de15f218de908e060da7f6c0c00192a16b68c6f47ff0887916fc0b7f02e0017b017be05f002f901d181d94076603c503e5c1fde87f902dd02de8190c226146ff236580e24897244b40c16471fa365c1c4c0b57459f0fca85df82f581fec89df111a8894908681d010ef10401423ca13682330920b071da1c790b588b5746c781b24167c05a206c7036b81b740dd606fb01239092c092b059b013383b268f2f440b07ef93aa604a40ef10479442f013682330920b071da1c790b588b5746c781b240b440d8e06dd0375820b2048e43bc21258125604a4026707ef8797c100516b68ffe10f82291814960526052702e181cec0759075b01e040f9807ce43e801f44103604100ea20880c151e8a8e45df82f581f4c89df44051fed3b850c6f444b0217809b406020ea38306943e2846e0252021bd3f7c0d9e4793a363c17de0e4e0c951cf61dcd0c6f47ff07f590c840c9610dea217843b20ecf078d0612820ac1fed0f9123ff843b41dd705ada2a3d3f8a85cc02ed0b8787ff1dfd90e50872043a021d40ff690438200a11e5114e0454437f0db646dba36581b2e102c06ff854a90e38423908687d3608028479438a261291b1e08a7022a01b6411d404341d3d040045ad23ff83fc621964523829280eb4078207cda612820ac1d440ff6842383fb69f22451b826d820b20f2643b9211040948089f4677219b00d4c05564555a2f980b2c1d8742d621c450d920e57032a230e879dc10051ffc20391020085990ea00752078703c581e34878e040d0207c2e4a9f4d4ea207fb409d8046e0252085f5177e1fbe03be22fbd08ec31bd112c060e45f30194817de05ac43be21c4908820d96044fa367c0cec8cee466b019b01a8c06a6054b815590a50086f152d0401423ca3ff842388761076583b3d0818081e0242a15785ada2a680a600b87429c0a8e85ada31bd153408961093855a842588d8f038a07f6d0e3c8e3e471fa1b241b2c0d970369037581bec0d9f06db037f81c4c088602d6216580ca4059a1098214a00a6085d004cf03a9d08821da4044fa129039dc3a7a112c0a964ed626f4c437c31bd0e200e3b02d621948307431bd211c85e905e701c5124160d8f02d6238ec0ca4060218350401423ca2d6d1ffc184a082b075103fda20ae45df842383e380ff7076703de81fb40fee07fd2277c41ea1fbe107721e6110fc20db4503014e40a70082b45c3a12d00bf0099e4375237591b1e06c906dd01c44ff34100108f0894604a387ac5120e8402368904784fdf0227d0cec8cee4677a833119ac066c066d811e81a8c0d66035301a303a9484c244c3225bcd2642d6d1ffc087f0220011043d6220cc044f282f00ef290590547a1730170e85da40ef0c6e433b233b90cf08cd603360337819fe0d7f0697834dc201e864044ff03318141e145a3c780400423c219e40cf80d1602612211c20da100f424c011c111bc8581116d0ffe0f9127f6c20b20ff7076703f681fdc077942520100508f08b5b47ff027784038079845030816d10fc087f1031a33580cec067c06a581ae0113ca0760547214a00838082b4211042a119ae8cda43360336c19d606a40447a2a5c09300470446f281e4170e85c4029702fac1f7c857015550ffe0603877f4fe2c100516b68c6f429c814e0150e082b45c3a20dc0bf0099e46eb2375d0d920d96038881c600b5886500ba3040147ff019a8215084220415a10703bae2a3a08028b5a47ff07760113e8a8e433b233b919de8528020e033580cd80cdb0415a19a81a8c06a6035c81a30084410a8454b815593dce0beb45c5098687ff012a00ea2078c4c2507510211c7f6e1ffc0a3b0b92880d109b41e321ffc2030426d0ecf85378ebe8c25041583fda1ffe0f912416409b4809a2d06227e19ac0ce7109f0ffe07fb83b381fb40fee03bca129013bc201c026c879882002100516b484410fdf27760113e8a8e433b233b919de8528020e033580cd80cdb0415a19a81a8c0d66035301a3008440a9702ab210290be8095e02dc22ea8ee1c3ff8177e1f1c084703fe91fee0ece07bd03f681fdc09df026c81e613f7c89460f58a7524b46411e50dfc8dfe46c7836581b74071202d622d5d166e7e461ffc0e5e073301d2130941d4408470136816b68c1b430722ff80bec2e1e1ffc1fcf473301d211d2c1dbb0ee91dd687ff07e410ff886023f95088a13551cad3f8f0cef113d050913ad1cb13f8b09b7139d0a9a05aba1c411b1e070007038153056541104113e8cef466d81a30130c895f04af1e498f1e867682d10b578335033fc0814888b120f04014fd582a590840041e09990401441b8106826641c401c760b5745638c1b8200a2a681c768e3e46c7836581b1c07000703837f80a98056642a522a390850041c10570cda08150cfa433606ac82d1048e8200a2d6d1ffc1dbb0ee1077483e98895704ad01d400f040f0e078b03c691034081f0b92a13b014760a360fa6a11b809480c6f444b010d02af21f6f02a52306d10de86000eea0d9e85df87db00c047d660cec8cee4677a33580cd80cdb077d219a81a8c06a6035c81a3009e20a9704c3213091df69ee704b710a48637a2279113e888a043f01104397e877c42d0813310c949dd30dd51d011db70b5b4f8da21783e82908e054b215290a701db205c3a173860b42d6d1ffc0a9a0767841583e44843403bca7760151e85cc05c3a17683e481f2b46c781b640e1807100ecd823bd2b8616b218de8a9a03800381c1c9c054c0ee58aca87ff0279c3d24100516b68a9642a5214e40a7040e63e102d6e16b68ffe0eeb03fdc1d9c0ecf03c603de81f360fda07f7041583c8c8bbf0eec07aec3e0c89df07fd22f3c0bd42e1e16b48ffe0f70219d919dc8cef466b019b019b6066a06a301a980d72068c054b82619098487a44f73842a13c92896e04af817280b900f5b43cc22aa909b2050904ff987d8200231b91ffc087f020c012c012bc6a4e37960ffe0f588227d113c887e0220822280f30847945ada31bd15341e4d026c819291c9c8e4f4394a1ca91b1e06c906cb836680e2007040703036fc16ae854c02d101599091c8c07028102e1d1734797a09d80a3b0517828d808029e830de587aa810569e7244a30251c3a921d4a4807a130912dc41b608f28b5b4637a1088089010a84f26819a90c948cd607272393d0e52872a468b0363c0d920d9706cd02619098486ea0388037680dd20dbf0257012d80b588b5744d3278310b44098a460381239170e892b05cb899e87ff019d919dc8cef4f35233580cd80cdb06b301a980d180986426121e91335c84f104b78f5b820b079a8113e887e0f2f2100508400837151f0ffe033b233bd19ac0cdb033501a30215084c243d2225b809e23d6e16b68c6f47ff02a68113e889e4220822280f309e4d0325239391b1e06ea071b82679172e17e60b420604397f071246cb0db685ad219d936c878fa1ffc1df5443f021fc0880044103cc2775cf1bc16e119ac359a19ac066a067f842a11116403e0802847845ada31bd1ffc054a454724164083807794415a12900844042a0214042a10cd48cda44ef0335819b60676033e01a04113c900f44978126008e084d90f03228bc146c1e0c460381810170e864a42e7017401c9c899e46c786ea854d06de51356854c46ed21b24380c2d6d1ffc10b146cb039283bf80b874603872fd167c3f2e16b68ffe029702e7c1f7c863602c08ffa8637231bd1ffc1dd802a522a3920b2052803bca1290113e867646772769119ac066c02cb035181afe06a602d622a5c0aac8710464d8363c0c808e4e0655064a87ff029bc7e5c423809b4772a0c948d8f1c9d0c6f438a238ad1b1e0d96038801ca0eda41684325431bd18368bfe0300019293a2c8d960e5109de12ff0c6f437f237f91b1e0d96072701c48eda431bd1c768e3f46c78365c1c9c0e260325216845abc31bd0c000ac7032522d5d22ea393a08028479444b0229c08a8040c0475886f88088907833b233b919ac066c06a301a98e8641b241b760e4f209304794477a23b91254117442d621c450d9237da08028a9a3961047946c721b291b1e0d96036c81c400dbc08ef480a05ac85ada4238170e8bfe182d0b5b429702a1c170e8bfe0acd0d6a4205219c066fc31bd15340c1b484d218001b2c064a46fb837f81c9c853005472363c158e071016af04794637a2cd80b34048e4325236fd1b341caa167c0a6f15970be60c1d083f10570a6f029c8754c18368ac705aba1c450e2490dc43648365809e40e1a398f071e471f21b241b2c0e1a08ca213c8e63c331c32041b7824745f88dad434592e786e360b4206000df48aca823ca31bd1c768e3f46c78365c1b740e4e0713104d859b864a854d02258110c096b09990b5b4365037f81c561059084701529152c8c1b430722ee80b9c2e1e08f28e3b471f2363c1b2c0d8e06dd065d120b204f204f38746d0908092a099b9319823ca4d61127c123a16ae8b3e1d7d0b5b46ff038ac211c0b874307274280b9c0b5745638a8e854b8aab8de686818637a1c411c4c8d8f06cb839381c7e064a42fb060e8200a11e509b41cf30e77073d9104c048c048d03a3c0e9871f239e28a4607c79ce083c103c38e70473b839d89ce436d5075a03b09ce08e710739039cc9b8c47cb83f58e7043ea81f0c73821f3e0fde39c107b107b78136016b68c6f4e56217040b840c8b032301d301dac0b7605bd81f6921721cbe0e5a1cc884f3813850de286f246c781b241b1c06da279f1cb523290401423ca2a68105688db0987a24a808bc1672153472ee153405a2022482d5d0e208d8f03800381c0a982b3a13ce3d2e1b2c071205aba2cf87e7414c010568539151f0a6f1f9d1c2a0e5425c9513ce3bea08028b5b4637a724d0be005f2074781d9816f4119847d7a70251c7684f205178363c37148dcb0376020580978269e080284794e43a1050114e0454072f01d7138508602042f06f644754720908700e6f073b06e3073d411e53850885e0e398717509180e7b4200a11e53718887a043d810f8081c70720a1212f208028b5b4637a292c0a4c0a4e03d903e1d151e8602037f237f937d20d8f06cb02b291c9c0712071f016840b589ba2183504794986016b116ae9c4307b38711032e88d96036f0432d0bd2108e438a238b927ec8d8f06cd04fc00db206fa037f01b30091c917411df09e71e7d04794637a6f990b4404f205178279c371889f7048701808377c09aa44d3a112038568d96071f0306d179c108e425e238a90d921b9a266e4d620ec40f0f36d50401423ca703508240826043d021ec087c048c0747810381cf686020ddf06fa4135484d442b3214240a7004bc4373237390d920d9607150423881646f4c2e4a1be20e01a2d6d18de8b7f0324032182812466208f29bf307b383e1c261805ac45aba65d11b2c06de0865a423927ec93f009f5a4120858c100516b69be64293029380f6406020df482b29167c3e2e18de8e074dd587048bc9a43351bde8d9632e90401423ca1050114e045403b301d7111d68602036ca36d91b1e0d96038a038f8ddc413b009e40a2f051b0279c1d546efe19b606b40b710400423c2100810fe089b444fa2518128e088f4483a33ad0cd81a021e746ede0dd88dda46c781b241c760e2a08470c1b8200a2d6d18de9ba14256025681e2e0f0743010269d0dd88dda46c781b240e200e3b0727816b116ae8c1a42d0819483254100136fa0faf07b303e1c1e0c0eb709c1a34590d188cd6066d819a819fe0cef0dc6a2518113c889f4445977a8bf40478882b06128db9c100516b68c6f45bf817c00be41198471da363c1b1c06ec0415a11204d543d1c20ac184a03cf1b7384d5a15991bbc8d9a0e0b0cd60335040a898604164211c0b574821a16881bfc8d9621350d961c7d04794637a16501d0e07c8098605ac8200219d919de8cd6066d819a80d18040a425c04c2843f9b48823c22d692fe41a9042d8816b8363a1b2f0d9a86cec130c84c2425c06d10120e8947022006acd113e895e067726ba0d50433fd0d00906d466b019b010fe067606758223c44dc3459354e8cd602510251c19fe69721ffc0fff03dc23de90ee0894f2f230ffe07ff816441d0c0761078703dbc1f1e07e847eb03f691fbc07aa47d523bad0cd2056c04a797f38200211e118dc8ffe025206b9d0b240b27023e031d835f20986468b2345d0d188d1a466b019b019b60cde069d01a980d720cef033f02279113e887f02208401917d608460555211c111bc857114b71aee0d5e813091a2e868c43360336c1a1e0cef044fa11042594100110fe0418044fa2aad19dc866c0d4d1adc443f8227d19dc8cef43360336c0d4c068c04c322578d504100108f08c6e47ff03ffc356688f7063b818f8357a04c2468b21a311a348cd6066d833780d6c06ba0803233bc1a6c0d8b033f02279348e8846033222fec08e08c5a0bb30400425c01029200c8cd7466b019b00cec0ceb0447889e8200211e1354e04c2425c0102920da066a4483a335808800676113f0478468b21a3119ac0cdb067f833bcb9cc100118dc8ffe043f81060113e86764677233580cd80d46035c82a5c0aac8aab464d8beb8200268490cec8cee4677a19e119ac066c066d833780cd40cff06a3035980cf40d0f034801a9819f6068c069b81b18130c84c24cd7066dc081488470425068e034b21a6f42521a4587ff03ffc34b889470220069311d1c0ecb078b01f301fdc8fe64777a1eb109b4066902b6013c8163c489a08f0900f4bc88907823c23ffc09441a450d27869310880090743dc2253c3b843ffc1fcc894f1ddf0b5a42dc22a5c0b9005ca0aad04784d1f0c6e823c231b911bc84704d15868f0120e84f604f70516823c2110009201a1e0965047845ad231b90882095f02dc22f680bdc0bde063f82ab909908491120f047845ad231b90a221a1b0483a110009201a1e02dc212c917b40bde09910b5a45af01720b0f411e118dc8ffe07ff823dc18ee063e045b216043324100130868cd6068b0352c1af409864261212b8096c19fa044fa227910fe084702052335d0cd80ceb111f0bfe029c02ef91836962f0e33040042510251c09480a2b0c3da5fdd0d028682466d833780d680d4a0cd7041b5108e089b443f0110409b419b70cf1a19a4cefc3ffc1fce0feb03dc99a585ada31bd338619cf43090309c0f5c8ef643cd2142409e40f4b4275227fc1bce94ad0a450b5b4637a6501334a8ad605ef817c823308f2f44cda1c790d92375a08f28c6f427c827dc0ee2879247a7a133109e40dd64866a1b246f7411e116b48c6e42c902c9c0fd405b842e4017285554100116b48c6e443f812c0083005b845ed017b82ab4100108440847044da21f8088204da333905224a56871487ff8663432809973056b01ea01dbe8f57477d83aac1eac07360c4e22c783094423a16b48c6f47ff819a4147c0cca03330333c1fcc0e8a076381e240f9407e9077721f590c9487f642dc22b580e5085c906cb0319915fc139921c10b5b4c990650115ac196c4787816f0c7442d691ffe196007f301fa40b70860202e20306d31b08e3b46c7871485ad22d6d32aa194a45bb817100b708e8e076583bbd09e4624e08f28c6f42ca02ca81d0e076203e401dd916ac84f2058f10dc8c6c264510e288e2b42c70363c1b2c06ea038801ca0c7e42d691ffe07d643ae03eb81e0e0f87073d83b9d0ad80b1e02dc22a5c2618648e16b48fff02f482f58179c192003eb23eb81e0e0f8702b6063ec0b708a970905817200b9418c30b590ad60c8ea3c3cc74411e518de8fff0c8a21650165407c803f4a482c5ab43ffc31b087144715238ad1b1e06c906cb01ba80dec0710071d837680e5018fd077723cb909e4060202848269d183489960a4518fb028498f285ad22bf8163c0b17077ba3bbc0ee88c66430b05b88637a16b116ae85a10325248a90ca40ca70279026783b74100516b68fff04150256812b6073403a901e25103405be076da3bed15ae0b1e027916128c69a6351211c85090f510509313918900c4e22d691ffe0ad60c6121f290f980ee6458f016e1152e06020805a17200b94059615550b5b4637a3ffc170e8bfe029c0306d1c76871e471f2363c0d920d96038c839381bac0df606ff02ef90c400626062781929314e0f2e450302fbc4cf4628d15fc0b1e03190ef78200a2a682016854a454721668083814c21ffe07a8079ba3b7d1eae8eab039b0279c15ae0b1e081ba415882cc62380f50423a16b48fff056b042390f9487cc077323c9d0b708a97027902c780f3c85c802e5027fc1554852242cb162185ad23ff81ffe07fc07bd83f681fb60fee07f781fd10ef2900f43ec23d6d09e40b1e0340a1a090ad40cdb066f01ad01a9405b8454b81e910b88095f02e4017280f308aaa42ab227fc0b2c087e0284813642c448c6f454d0332c199c064a47272363c0dd40e3702fc899e8637a38ad21168d960665833380e50192a19fe0d660c1e8227d128e17f7201f047845ad231bd1ffe0a9a022001104201e97f7044f222283048090744f581ce01dfe07b007b701ee10f740f7607bf03d991e9c98140f230b5a4637a3ffc15340591074303c381ede0f8f03f421fa81fac0fde03d523ea91e56866902dc22b5c136c06020284817102ff88d8f071d8306918368bef0847238a91c5686c906cb01c100e04072802a6019290b422b3a16b686ec038a026ad12ec2e1e08f08fff025101290bd1413c8bca4100108f08b5a425501df81e16080702030261920da068c4483a336c128e04400677889f820022d692ef217b90be105f5d0954040604c3229ad2f74345a080097cc466b019a819fe0d3b0bd4a29ad19de8426066d96318200219d81a2c04c24213029ad0d3c866c066b81a00bd4c100108f08439021d0101411368a6b433b2335869dc100108f08b5a45b38176009848d1643462335819b6066a067f833bc2f528439021d089b823c23ffc2ef884a204a381290201e97910483a16441d0c0761078703dbc1f1e07e847eb03f780f548faa4bc20eeb858f0415821165dfa1ffe09eb039c03ab81dfe07b007b701ee11eec0f7e03b823d991e9c8669058f015b020ac108b027904164211c40de0800975c2ed3087f08150400423c22d6911f409460bae05d9d16ce05d80261234590d188cd6066d819a819de040a443f889f8200229ad1a768d3e466b019c01a2c068a04c321309095212e6080084260212013092958227a0b70852a0a810478433b03458113c889b42612251c10fe096e20f70479471da38fd1b1e0d9706dd01be01c4c5b9208f286de0b9b848e87ff0353c0d7405fc0ac5062913af0cd619ff07d0211d0cd61a9f089f42200907823ca37bc0e240522424b05ac8915232f860dc26584c5411e518de864405a3032f82b5a048e460da1258b81433583354100516b68ffe07ff820a812ae04ac04ad0256c1ccc073403a801d481dfe0780078703c3c0f128f16078b83c690f1c0f1e040d0207c0b7805be0b0903b6d094816b92e0b0d960e2516d1026d05bfcb70c38fd0a448d970df104794637a5bc00c948e4e43952363c1b3406f60388036fc0a4485ac424b05b68247411e518de8b46065f0269d0dd88dda46c781b240dec071006dd814890b588496091d0c6f45aba1c411b1e06ec0727053d4325411e518de8b46049f81929134c8e4f43648dda85a3064a8517014602bc404794637a5afd0cc0064a472721ca91b1e0d9a037881c401b7e05ac4247224a8a2b431bd16ae871046c7839380a18192a08f08c6e454d02258192c04da0b21a1414145c04340b3222efc2ccc87104388a363c0d9206ec03800381c0da406e106eb015302b24077c4443826bc088209de0b2aa2478166e092e4455859f919ac0cff06bf8241d0c8096810b4105a2c783c102912bc261a0a120602077da2b39118e088a046f21131282833ee16765a02167405090b380efb823c219d80cf80d16044fa113111bc89864261215a00930084e04af04224783c11e119fe06850483a231c1274888a0447013510c043c1e0b588b372cab04794b2c031bd1bcc1655459b816b11c4c8d97071f81839193e519a1b2c07120ab6909a823ca31bd2c940b5742d6258b00ca0048e46dd2363c0de2519a08f2871046c7836e8142e123a1a2e866c0d2104794b19858d91b1e0dba0247258b016ae8e2746cd01be40a4485011df50c6f437b01c40b11c281c166e588a0d18130a115e16661b1e38ee0bc405e40b710479449f812802c4c8d97037709a68637a1be01c4c15580a45052242d621be51b34389e113686764677233580cd80d46035302a5c557414a82dc423b911de893e202915650ad18577809b404794637a56b42bc4109a4247236580db00db606f5037dc1bf60dfe0afa21c411c4c8e2746c78365c1b340e4e071f81be40c948c1b465f8522823ca31bd15340b5742d622cd8125405300475a2a3928aa057a0325229d91c9c8ac706c7838ec60dc11e5090814b40a638b57823ca31bd15340a370517056b42b72048e4ae102d5d0b58893e05a3016880b40122a4325236581c9c8db606fd837f81b1e08eb453b01c30151c8aeb0b390c6f4388238991b1e0d970727038fc0c94860118370479454d012580a0405ac4388a38990d920d97038e038fc0bf4183a18de8dba46dfa363c1b340710071d81ca816ae908f18370c6f4320855e82b3c8a372ad50a9a044b05645166e05ac4388a1b240da406e106eb05648a36c1368307426d8a35411e518de8a9a0247236e91b768d8f036481be80dfc0710071d854c51c3c0b5742d6216680ca40530060b22a39158e057a0b4d04da2af10a6f1e1504794637a55a82ad886520307238fd1b2e06f807130148909402d5e2a6a16b20adc15da18de8ca70653016b12010183a08f28c6f45eb052582a3686410a93a121009b4155746c781c402a628ca70b590c6f43760379c0e0c070a0390854e9145c0ca702808194409d205ac431501c450e2486c906cb036ac0e100db60475a23b908c28a8a02a2015d90adc85a00afd04794a9a82d5d127e04a0134d0e2746cd01be4916c1680785431bd1b5406d9037881c4011d685ac43280166809c0118609b404794a8e2363c1b74048e459b816b10e2286c90379147d8378947d823ca31bd295694f4451b828b8092815060247236e91b768dbf46c781b241b34071006ed01ca816ae864a465f09a7823ca31bd29f4064a47272393d1b1e06c903880376816ae893f134d0b4605aba1c411b1e06ec030089a7823ca31bd29b605ac438821c451c4c8e2746c781b241b2e0d9a06dd039381bac071c071f81be40c9494de424201368a63c11e5091c8927282b04794637a2a68112c092a026d0531c16ae94b40247236e91b7e8d8f06cd01b440dd406f6071b838ec0e5452da18de8a9a044b01c410e228e264713a363c0d920d9706cd039380da40dd6038e038fc0df2064a44431413823ca31bd168c04a00325214891c9c8d8f0ded14140d1904794637a23ad0db286da46db2363c0d920d9606dd039381bac071c06f781c481c7c064a45aba16b1168c1417091d04794637a52211b2c06de038901ca016ae85ac449f01239166e064a459f8f0a836c036d81bcc0dea070701c241c2e07200a068519509b40479454d0225828d205ac438821c451b1e06c906dd01b480dc20dd602472281c28d4088704972117077d42fbc4cd431bd0ca00ca702700efa823ca31bd28a094550325239390e548d8f06cd01c401b7e05ac4247224a8092c09bf1df50c6f433002cfc197604ea11b704794637a2d5d0e20871147132389d1b1e06c906cb836681b740e4e036901b841bac071c071f81be4091c864a4a0c050dd124e0494282b0c6f454d023bd151405440a13228dc145c05000281018780bf40aef060d22b6c197404ea28330c6f454d02258137e092e430f0221d15de09b6056d81489142c065e02be08db823ca1258125604da28270cdb19df0c6f454d0148909980cbf02fd0c1a82348f0a826d13928483a27e8249438f9280c0d9621c10479471da38f91c7e8d8f06cb0365c1b1c0db606ff0389820b208ef45aba16b1127c45be0e288e2e46c7836680db206cc219d047949cca24f81b2c071216af04794637a4ee527328d96036f01c481c740e3e039402d5d0b588b2a0247224a8166e064a42d082cfc197c13ce484721c511c5c8d8f06cd01b640d98105911df040145ada2a68182c85fa42dc81738277a90594214836390d908d8f036481bf81bf40a76151d08ef454b236dd1b2e37fe08f28b5b4637a2a6821c08d96036f01c481c740e3e039402d5d0b588b2a0247224a8166e08eb432521b651b6e8cbe06c78365c1b1c071406ff84164211c0a96460b217382fd410050d940db606ff038ac20b2108e22b512f64276013c813ce0a2f051b01e7809b0044c4677a336c0d180f47079d03d2c080284794637a2a68112c130c05aba16b1165413514242024f8127e0b4609ac236581b4c06e806eb8376c1c7c07280325219480c1c8bbf084722619098487144717212b8096c0d8f06cd026990db206cc04c524164133c88ea441d08868200a1b280dac0dfe071584c3d20b24d0e08028479499f84c65125404740247236e90dbc8d8f06cb036a80dfc0e2b084702a5915d6083f08c3047944730239c266e8d96036f01239166e4cda2662100608029319447384ca91b2c06d806ff038ac211c054a4217015e846dc100518de8ddb0394042690c948bbf084722cfc197c04c24715212d80d920daf046da215c4d5c4c3d1b2c109a484721c511c5c8d8f06cd01b640d984c360d940db6082c88ea85ada1c410e248e2646c7836581b2e0d8e038a037f81c7e105908cc042381836860e454b21529177405ce241705e105e385b88200a11e516b68c6f491322918149605260527839d80eb207b003d903e3c0f9007cc07cd01f400fa2081b05bb81360089886764677233bd0cf08cd603360336c19bc066a067f835981afe0d87034201a301af60d37093204b011b2c06de06f781c480e50048e45aba16b1166e0496032521980291411e516b48c6e4637a2a68112c0db606ef837981bfc07200547a2a39177e0bd607d32277c130c84ae03cf24a3011d6845c045f012391b748d8f036881ba80dec070c0388038ec110c0b5742d622ce80b388c960653819480c808522460d22678198c050505fb03c9d0cb8895f031085b8823ca31bd15340472093882d5d0b5892750247236e91b7e8d8f06cd01bd81c6e0e3b0395049a113fe050102fd01929197c306a24ca0b37059b030ec4e3c11e50e208e2746c7836681b7406f90247249940a4489bf427409bb8280079e8200211e108f28b5a44978241d249a893e023402d5d0f50871244ed036581bfc0a8e45df826190984896f04b7016e10960102a18dc922c4388a1c491c4e86c906cb036680e100db606ff01be411d68a8e445582efc17ac0fa644ef848b8092485960597816600f88864042bb233180c280516432c8c5f827e0285c29142d5d0b403e2e18de8def039404830291411e518de916345df82f58179c05e908e6a12240914092f02420480c24160b5742d6224f809400b460870236581bde0e3e03940148923300ca70c950b5b4388238991b1e0d97038a038fc23302e1e08008401423c231bd1d2c076907bf03e7c1fbc064203ff2136013be044c433b233b919de8cd603360336c0cd40cff033d01a100d18090744c32130923ba8d9603650438108d008cf03d7220ad12dc041608150400423ca2a681bde0e1b038902d5d0b5884a002cb016710a448ade027e01249105c116a08f0847945ada31bd23288d96036f037bc0e240e3e03940433416ae85ac459502ce8091c891e059b824a8092c05224282819802330064a43088309c1d2c076907bf03f780ffc84d804ef811310cec8cef466b0336c19fe068503460241d127489864231012b811d686da436483d2d0de4271a16b68c6f45ef817c060d411e516b68c6f4365036d81bee0dfe07158438120b208ef48ba045f8170e8bdf02f80323c0c900c1a4247238ed1b1e36ea08f28c6f4323032380c84116f0247216b11b748d8f0e210401454d022e8116e053022c90401423ca2a681254048e46dd2363c0e18059c45758117822ac2a3e0802912008aaa36580d940db606ff0438120b20a9642a5223bd107e042e10570478423ca2d6d18de86de06f781c481c7c10cd05aba16b11836860e459502ce80b2c05f005fb02f982134848e474b01da41efc0fde048f01258125404d80291211310a0a06764677233580cd80cff03428353c0d4c0907449d21188219688eb42b4036dd0ac4855846cb814c40a500dff151d0400423c211e516b68c6f424481228125e10f505aba16b1127c04a005a3043811b2c0def071f01ca00a448c1b4653817c02170864a42b403a580ed20f7e07cf83f78113486764677233580cd8066a067f81a100d4c0907486f843c420541c4921b88d96046790e08200211e5127c04a00870236581bde0712071f014890b58860e427e0165817cc049244178558836510cf82110437021a02d5e0802871043892363c1b2c0d8e06db037f820b2082b4477a20fc54b416807e7436d820b223ba08f290bb18df047945ada31bd1bde0712071f01ca00b588c1b4307219480be00cbe085c042e4213484f9027d0522830107da823ca31bd091205a203ed064a8677a336c350c11e518de86de06f781ca0091c864a428101430291410011ffc078c07cd840a8200212a00f04102a18dc85680555a1559157e8c9b059d8640823ca31bd0dbc0712071f01ca0091c8b5742d62306d166e0cbe0c950b5b45e7017a45c3c11e520b631be08f08bce02f4841f82102107a477f81e0883dc11e10e700e7720f70478475701d6820da241e08f0847945ada31bd20dc09074836a29180f620f8e07cb83e7c82e41ec0831c100119fe8681466b0336c1a2c0cda04c3213090952102a08f28b5b4637a27ac1edc0f7607bf02e1d0e2890521c570401421b021b8415c11e518de8d8e43652363c1b2c0710036f01ca016ae85ac42d0816880c948b37091d040047ff81e200f92102a08028b5b42a522a590a7005390816236580d940e2b0415a297c5c3c10052044054a454b214e420588d960365036d81056883f11df0c6f4389038f80e500b5742d621684158e064a43290c16823ca1bf91bfc8dff46c7836581b2e0dba0389036dc16ae85ac4477a16881254123a120e840a4340a336c66d411e11ffc0f7a07ed090783348306d0b588e3f46cb8e268200211e10cd40cff020523d7c0f8c241e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21515 25610 == neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21515 25610 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 1 [23, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 4 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100)) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = false) (b26 : f 26 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b87 : f 87 = true) (b96 : f 96 = true) (b100 : f 100 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 46, 52, 65, 77, 86, 168, 175, 193, 201] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| pos 23 ||| pos 26 ||| neg 32 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 87 ||| neg 96 ||| neg 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 52/2=26 by decide, show 52%2=0 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u2.mpr trivial
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b26 : CertH5.Sinz.extAssign p w 26 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (26 : Nat) = CertH5.slot 25 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, true, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b23 b26 b32 b38 b43 b84 b87 b96 b100

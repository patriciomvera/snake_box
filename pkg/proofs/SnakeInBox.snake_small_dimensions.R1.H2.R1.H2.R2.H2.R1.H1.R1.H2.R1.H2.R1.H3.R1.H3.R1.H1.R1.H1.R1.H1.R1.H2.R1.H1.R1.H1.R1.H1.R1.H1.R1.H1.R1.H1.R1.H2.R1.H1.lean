import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 738254851)))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 40134926016521) (.fork (leaf 79791760605869319544422404) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 25840603750407))) (.fork (leaf 43433863667727) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 18143082831881))) (.fork (leaf 18143082815497) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 46731190542357)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 47830836387863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (leaf 119307280507017) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987))) (.fork (leaf 2080595979) (.fork (leaf 1812094987) (leaf 3959644179))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 10671579275)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))))) (.fork (.fork (.fork (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845)))) (.fork (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 52228882915343)) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 1351717) (.fork (leaf 24741763391493) (leaf 55528357437477))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 56627600613383) (leaf 30239724199943))) (.fork (leaf 56628540203047) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127550160291368085226799238)))) (.fork (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 89464347826477860678582280))) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128104984289445)))))) (.fork (.fork (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 59926403964941) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770743823))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 65425170161715)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (leaf 93696104730988573316399126) (.fork (leaf 1515577) (leaf 35737953558581))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))))) (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929)))) (.fork (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))))) (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 1679437)))) (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625468997))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 112713566560397)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 61028197556239) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 131405666967751) (leaf 114912858267791)))) (.fork (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 131406606491851))))) (.fork (.fork (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 62127843385361))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 48933972287513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699579599) (leaf 144476007398866557538582686)) (.fork (leaf 141302345490653) (.fork (leaf 141302345490649) (leaf 141302345474265)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267))) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703))))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341))) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 139104127590573) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 70926084202605)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913489) (leaf 62129722695761)))) (.fork (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))) (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455))) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 140204310323415))) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 66528440295481) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064))))) (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731))) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8255332459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))))) (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293))) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))) (.fork (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243663455))))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4210959) (leaf 4260111)))))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))) (.fork (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4358443) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4309295) (.fork (leaf 4358447) (leaf 4210995)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4260159))) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4342091)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4342095))) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4292957)))) (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4424125) (leaf 4489661))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299))) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))) (.fork (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4407775)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))))) (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4407783) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4407791))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4489727) (leaf 1204235))) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307))))) (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195)))))) (.fork (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 98967723868206) (leaf 100067235512366)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 117659824472116) (leaf 123157382692916))) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308928564) (leaf 136351522422836)) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166)))) (.fork (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 117659958689846))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))) (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37716295688) (leaf 37850546188))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37984780302) (leaf 38521847846)) (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195))))) (.fork (.fork (.fork (leaf 42283655735) (leaf 5227125)) (.fork (leaf 5243511) (.fork (leaf 5309055) (leaf 5325441)))) (.fork (.fork (leaf 5390985) (.fork (leaf 5407371) (leaf 5472915))) (.fork (leaf 44968337983) (.fork (leaf 5489301) (leaf 5554845)))))) (.fork (.fork (.fork (.fork (leaf 45639508545) (leaf 45773742657)) (.fork (leaf 46310679107) (.fork (leaf 46444913219) (leaf 5669547)))) (.fork (.fork (leaf 5735091) (.fork (leaf 5751477) (leaf 5817021))) (.fork (leaf 5833407) (.fork (leaf 48458424905) (leaf 48592659017))))) (.fork (.fork (.fork (leaf 49263829579) (leaf 5939787)) (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443)))) (.fork (.fork (leaf 6341373) (.fork (leaf 6423303) (leaf 6505233))) (.fork (leaf 6431319) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16b898e4c5cec3e761d7a9f64c32ec114d2ec98e8a85a026d931663049e49b2614420cb89d64c231419112ac98fff87c6c2d3617ad0f864b3263d661db30b8649326198a0a329c64c2de414660a63057c48326197608ba9fa4cd80413c92f498662829926e930c090b128229419121e490fd948d262c860a329ea4c7b4c3a16088b05858322c13b62649061d8bfc27c930a33060982bca6c9317c9053249926193a1d5b04ed8748c2f7a0b529e24c28cc13b63449858587f6a48931ed30ead85d6c16160c8b0fed8776c14660c1305a94ee263da61d0b044582c2c19161d5b04ed830ec3a46298985a98c62616e60a3290c4c28cc3d160a3a9744c209416f20af89344c78942d860c9d055c826ac2b560b0b0f858756c13b60b9b0e91882262ea63f09841e859725e131e250b6189c2614260af29d84c284c74112b098f61877d43e452309864e87b4c11960acb0f6582c2c19161e8b0ead8276c2f360a3b16f8498262cc6165c9d04c318c14652a09860482aa411520c889e04c7b4c11961ecb058587a2c3ab609db051d8748c5fe30b530ba98304c77e31eb305194afc63c620af099f8c20043b4208610b404b7c62ea6165d041e8218c3a4616c30519487c610c60a329f78c322c2f352ef185858322c3b361fdb0bad8f38265e30a9d045e8b9c279e308010f5082e842d0124f18ba582a2c3bd528f1858f85f5c3bbe1d8f06778277c3eee159f15d88233a66e30c9d0be6877543dd61deb058582a2c3b360bdb0b2e8f9c62cc617529738c2af42ae536718ffe8aec24ce30b1f0beb8777c3b1e0cef04ef87ddc6b6208ce9238c58442d01387185d68318c3f6530718b7e8206412b13fb18f458792a5f630a9d04ac82df410b13bb186458776a57631ff51ad84cec613a60a6d0f39856d25b631d9b0b2e4d6c6554233a114308a6c610961e4b058587a2c3b361fdb046d8f38275630b0b0ecd4aac614ca1e25051948ac645a21dda9e58c784c2cb92cb1863185d4a696315150b2e492c63d520c610ffa82b4261630c8b0525482c64e6215da9f98c2c2c13b52f3184ed8dcc616161e6a9398c7c2c3e353b31854e87df42efa0cf49198c750c2ae53d31864a825542fa93531865d827ec18913931844e829b459a13131865d823ea426309d30e9d822ec16760cbb04d387f9c5f223b909118c2a742afa097d05f94d0c613a616fb0efd82cec137608c704d38305c13ca089d0f8e829b464a133d1850482ca444a209e5053685b1c113a09bb0bd34c7462baa21d18bad8322c2bd52ed18bf685ca26da3165d04218228a75a30b990451874ac45a30c8b0bad4f34664820c489668c2fb4156534d185048274c13f60ac70ed387f9c77220c490f8e82ca43fda09e519a8c25cc15652351865d8f546158e09e496a8c27946aa30b2505594954647220cbb1dc84a5463be609e498a8c3004153a1fe5060a859b4113a31110b5a4a9463e760c269928c77cc1565225185048274c3fda0b2905598279417ce0b3b04634814619760ac69fc8c32ec3b4d2f918f8e829b44f231fed05594ee463b4e1fe71b008227247230a9d06338279c13ba08d30abe85b4a53230c01054e825a4192e16370ffb8743c2af21f611ac08216419761f069648c20041812168106448588419520ad09048c20042a4209210b024dc4610020c090f708278411a13311851987fcc7a231e250b6182bca6a231ed316a08b1841145291196a0828ca622329610613484462a220c889f08c28e4197a1fd89b08cb50411460b2304058d18476823c118bcd8322c187534118f728d8043a3a0be71808c2cec134d201185f68570c13e92fe18b5982aca6fc30c9d0f698742c6bc233a099f0c32743da608cb15508d78616160c8305418f20253c30a9d0a9e87cf42da53ee18f12832e25dc30aeb0b7582c2c3e161d5b05cd820ec79c32d4118b04b386193a165d0b2a89504173528e18eb885c942e5120e184008d00418112f6185b4823026ec308010ad08e90276c33bc105694ad86126a0a3499b0c2094190a16049eb0c20042e0209d718b0495863ac20a409cb0c78643b3129618f9d8569a62c30c9d0f698e9841506346111a0828ca74c30c9d0f6982c8c3e460c831630c202c14653461864e87b4c15062b209430c200418122ea10b4082a442b420ad1161085aa4191133a1864e87b4c3a16088b0b4582c2c19161e8b0ead830ec10b63f209750c30243f42242116108322255430c9d0f698232c15961ecb05858322c3d161d5b0bcd828ec7e432d4105198202c46821f231590c330c2cb93321860487ffc14de0c889690c5fb41891352184f687c724a431f1d044e8a4862fda166d062448486141215a905d4831226c4316fb04fd82cec197616e706338f086778216d29610c32a43d220ad09210c5aa4142216d09410c5dec11f60b3b065d82f9c3b4e27c19b0087c7277830a9d0e818780c13b923c1840083024193a1ed3166085a04152215a10568832a42d520c65045187c8c11060cc30b2e820cc19112cc1840083024193a1ee104f08335c13ae0cd10b2e8319419861f229da0c30243da61f09051948d0610161f8304514b5063fe616c30f91495063e1616ea9ca0c7fc410120b7110a0c5ac414813e418fd683034113936418fd082c543ba93a418fd085a0254831f0b05ad4c906167616fa9120c5974788316811620c216c3d16168a9220c3004153a0a9905be829047f0316c104ac4be0610860b349bc0c23241139278184818796277030b3b065d874ec11f63d81852082dc43fe135818ff38d80473030c7b04fd8769c13a21ed1050487c74113a1d290564831226503177b059d874ea79031d5b05914b2063e8a1f0505324920615620a409c40c21e4117128818f1285b0c2d7120818b21833142fb12f01854e87c1c188e094706338216412b20b7d04ee874f42ef20bf89c80c32742d720cc30b2e8f806188617d89700c31e413b1360192008274a4c030c01045d8311c128e0a410bbc82ac43bf13401940085a024803160b048582aca5003088b064582b2c1911) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc0b0a898df9616a609db058587eac3cd61d790f024f79618020a0918a28290415622b85040485dec3ef60b3b0f9d85bec108e1e470bb3831242ef217f90636879b43bf228e5860c8778a61cb1ffd1ad848396141208bb065d827ec3fce354506244ad96100209a10bd085a027acb28051e024b5962ef608fb057d82cec197609bb0fd382f9c3b4e1de716424999610020c090e858232c44cb22d90b404f19657b235b09632c3274780a0b991e6c87c8c3b320a3d043e859725f4b0a2505194de962b8e0bc70be382cec197616bb0fd382f9c3b4e15e716424e6963fea16ee94d2c232c15960b0b0645854ac2f363c0505cc4ea961002168110708ea143a153ca595928212c18961e4b058587c2c3d163b8505558236c2c223df90ed282f62564b16d104888c4e2464b0c3b1acc4f4962c1e17031c924d49613760a671de04e49618020a9d04b4855a42c1e16590b96898962e0e1f07044382cec197616bb05f38769c772215e716224a096193a1ed30eee85f742e4616c30f61828cc2c6a17b317c048f16193a0bbd0b8c4b7161096164b058582a2c3fb608eb10e2cd66414c93ec586218b6c25d8b1d0b044585a2c16160c8b0f458756c1876085b1acc8db42498b0c9d04258f3641616084316d84fd16153a1ebb1a22826ec2a061603053382772468b2f4905194f5163a160b0b0ec54d51613a624a91ca2cb66477212945853883222628b0a090e9d822ec16760cbb0bbd827ec772208091122c232418913c459b9887812588b28990f8e4d1163a7608bb125482cec197616e70ff38a26477213785859d8571a4f0b1d790b024ee166e0a080095c2c28247722089d065d8269c2b4e0c47059d87cec2ef216fb0bfd8a464189209b10f644ea161616091110ac4ca16122225590af54f21612220c889642c2a742e5a089d0f8e8a264610b16030a81827727e0b08ad0558820226e0b1d0b14f485a02760b08cb056582c2c1916152b04458766410020c9d048c8e5842cba24e90b404b8163e1a0c8d04d985eb2740b0cf1057885ec45d312205862185972780b0c9d0afe8c162680b1e8b1202c216c2cb9380596208af62500b1e8b042d4c0163da61d9b0bcd82c2c19161d5b061d8b50467f323491a8848fe62ed216809efcc32743da60c83054185c8a73f30c9d15ec8d6643baa15d50451830f477b126f98f3c8593a75f33ab115ec4abe610021fff0f0887d04168217ad0b46493e619ae15571b888212c14960b0b06458766c2bd62bd91fec4ade610021dd50aea8ff643a2a1f951e20495e610020c09064e87aa47b720b0b04258752c3dd61d5b125885b443baa15d50b1087d042d0220e10b4582f2413221e8b06788216c3f4a3fd90a8a87c8c3f7a2ce09edcc3024193a1d0b04658766c3fb60c891acc8a2e414961e4b1e6c8322c3d1615eb046d877542baa1f23125cc30f43f7a165c945cc2004181224b10b6883244179216810fa082d043baa24f104784f4e667c237e105918a8a450c139399ad88a4e66eb22bd8989cc2b442da22c2105488584441c12639860487b4c67c20c8916108212c3c963cd9058587a2c2c861fdb046d8a4427fb30c9d0eea857542a2a3bd98bca8597257b30c9d05fe827f42cb93dd984008766c10b60b0b0f458212c2d160ad10b6882a4448e136d98f21874442da21dd914ac8312a45b30c9106444f36610961e4b058587a2c3fb608db1fcc4c36618020a9d04b4855a410b137598ecd85e6c10b60b0b064587a2c10960acb0b458a1824ab330b10b684e56659a20b1c94acc7c2c15553159858588566109616d09f2ccff2411952e59866882c2c10952659865d8319a74b309d30e9d822ec16760cbb050b87f9c775124598a8687d3270b309ed058e4a1667ad215c6982cc5ff42cb92059865d8ae627f33359904514be6619761fe69bccc2f9c156527998ff382acc57331da711b44ce6613561fdb1440828ca5b331e6d16684d6663da61ff316304e6663cb20b3b0b834c66616761627057a4fa6646921d22974cc7ec4126220e0934cc2e542d013a998f69828cc2c860c6317344f26619760bc6964cc57b41565349984d38305c713339310f8e4a26613a616d30569831cc5e331ef305594dc6616920c88938cc590c11453b198eed82d4a56331d5b05ad82c2c3e160beb0b0d858d46fd1391984dd8299a52330c010b9d8791c14820ac10660877e24c3315e304a1855ca54330a0904fd8281c5da20c48960cc274c2d660c63066282acc3f660bed04d685c725fd31e6d05594dfa62c2a173493f4c2cec2c4d3be98f218228a57d30c090b54832a419113de98bf687c725bd31d8514c84d7a650420bf092f4c29b4156539e9941087fc253d30801064e87b4c13561d9b0b2e8d1843d0626c9055c4cba6193a1ed3064182a0c3a4534e98b318323249d30ae905cc4e3a65f6209dc9474c2834175d30e986338277241d331d104514fda612b22fb11bb4c2c0c13b927698b5d82e9a76d31fad1a344ada6120609dc99b4c77b41891236985f687c727ad30b3b05f34b5a63e1615aa9ab4c7b4c4ad31fdb11a44e5a62fb21d2318b4ca90415552169861085a027cd3162519144b9a63da6175304ed8576c16161f0b0fed878ec3f660a329a34c74b43e2a23289c34c591c3c8e0b3b0f9d85bec17ce0cc710908fd227753157305594aea67412175299d4c756c3a4523a98462829927b5308011bf085a026b530a0d0b77496a6193a1ed30eea8f0a43dd615eb0ef58320c16160c8b054587f6c2eb60bdb16a08efc42ea524a98e9d822ec16760cbb04d387f9c4f812f2985a2833e26e531ed3051985a4c107633298f8587b6a4653292910908ee4419761d270453898a2525316fb04fd82cec197617270e93898a63a1a1d8c9d14c7a2c11b52a299fd88236a64530c0911848322278531dd510e88228a68531f0b0b0d490a63eaa16cc9c14c7b4c2d8634611014cf04414653fc985858756a5f9309db0bed82c2c3d1608cb0fa588f2654120af09ee4c32742c7a0c3d12e4c5d4c739322b104514a7261842) (ReplayFast.packedGroup 6 0x17f30485855942eca0ce50b728582c3c3a161d1d6e859e45886169f0f778267c2c1e23bc9621c200418020c9d04e987fd46d0615e50ef282f942fca0cb706078307c123e0d01058f827bc15661ffd0bf387f9c5caa1f3b065d8bf74189d368386008327413a62c030b7e87ff413fa0bfd0b8f85f5c3bbe1d8f05c787ddc19de09df0aef82f7c2cba0ab30ecd85e6c10b60be70ff382c2c19161e8b059d832ec10960acb0b4585c1c117628610f2c82904113208ce9601c300413a63bfd0b8f82e3c2bbe0bdf133882acc2fce203d0ff34eff6180209d312fe821a4101e088f0f4788ef24bfb080104e98b5f41402160115be8abf4131e151f0f6f8c2f255fb3f7d05f382cec2e0e38fd06478287c5a7938fd931e8cf74190a30d91e9e4fdf613a60ab30f818ad743f3d3b7d8642822ba56fb0ca30b6f8923418bd3d7d864282aba5afb0c0104e987fd45cfa1f17062b82b5c2bae23bc973ec200418020c9d0f698274c5f7a3dbd065182a8c2d46098f0a8f87b7c3ca60ab3135e8276a5f7b0c0104e9830dc156e16770ebb88ef66a7a0ab29edec2004180209d31a5e87c0c191e0a1f0b6f8cba415661d5b135ec7f9c16160cbb0e85822ec2d021dc105204d2f64c7a33dd064282abc417930bd969e82aca417b09d3045782acc17ce0b3b0b838c36413a60ab31e9ec24bc5a7b0c011a9ec5f9c3fce1f3b065d8301c11760a410ab8821442e51263d86008274c18be1f9f0af787ebc121e0ab3187285f9c3fce1e4f101ec7cec19762fdd8603822ec148215710fc885ca267bb0c9d101a82d4c2ea61e130b318597453bb1d9b042d82c2c3d161eeb0b4589b766ec22b789d6ec30043d0209810ac08590446ba1f03056b859dc111e0c1f0f6f8577c3f3e169f0ffe87fd456bb2035141a822ba46bb09d31446878e4673a16fd162e87ff43dfa099f05598e1a417ce1fe7059d832ec16ce0c47129a8ffd258bb0a9d04e982f7c15660be70ff382cec1976170706338796460e20c9904ee4ce7613a6301d1c0e85f5c3bbe1d8f0fbb833bc13be0bdf0acf8297c156638690b3c87fd417ce1fe7059d832ec16ce0c47129a830bc2d5e1f050f698d87416160b6b0f758756c56f208a30ad08dd8441c2088b0ba285aa419160a65061d828944691361d8400830243a1608cb0b408dd8419122be90fca8ca142ba9381d98f6831e469d9301d84008327413a61de505f28247c2dde0ab31c3487fd417ce1fe71dca82cec19763ced0f674c7b613a617170f478b6d41566386905f387f9c16760cbb1e76c2d9c188e25349a76c2004193a1ed310b682a8c2d4609d70abb87a7c10be1e530ffa8276c17b60b0b05458742c3bd616811bb087e542ba9216d84e98aa341566386905f385f9c3fce0b3b0f9d832ec16ce0c070bc38311c4a6a3bad197485e7c3e5e175b1dd88a0d2775b080106048ecb46b9a1ee104f087a5c2aae1e5704cb82a143fea1513141a8276c3bb60b0b0645879ac1496175b066887c8c154a17431056829442e5120ad8504876c43c521d050b0c82ee2765b08010604832743ba20bd10be887c24120215370edb826dc3a6e0a8504b187fd42a26283504ed8576c3bb60bdb058587c2c19160a8b0b15879ac3b361fdb0b3585d6c3bd615050b7c87c8c73f21599043e85c626b9b0c09064e87b4c429a0baf04e787c7c2a5e0a8504b18a0d413b615db0eed82c2c3e160c8b046587f6c2cd60ceb0f8d878ec3ed60c8915f4874c42e8a0a650f7c8289414660bad0fd985a34147a0a430b8a485363fea3a4d0ae78333c406a28349d26c2a145f192a4d84ed8776c17b60b0b064582a2c3a161d9b0fed85d6c3bd63f8d9bb08e7e25f1b080104b185d4c13b61ddb05ed880d416160c8b054587ebc731b1d0b04658292c3bd63e8d8b408dd8457d215d50b1082b42551b15d70ebb85b7c18be099f0ffa89236406a283505574a2362cf22d0d06518575c3aee1e8f0bb78247c2dbe0bdf04cf8d9c43e9d2d0d86008274c3f860ab31c3482f9c3fce0b3b065d85c1c104e1e6705b38311c4a6a3ef50b7e82564158209c10ef482064401b0b430ada4ffd6193a1ffd0efe87a7c153e0a0f0b778273c3e3e152f0b2e82a1412c615130ecd8fcc42aa53ef584008327451e22cf50ef282f942dde1ecf0ffa8ee5259eb0c0912ba822243d2e0a970f2b82a1412c61ff50ba98276c3bb60b0b06458766c3fb6175b16a08f5824aeb2db51f3a829dc2aee38b50f1b4f9d63da632751eda830cc179e35350ea74c9d6193a1ed3055185a8c133a174f0f4f8794c3fea09db0eed82c2c19161d0b04658766c1496175b11e04f6d6466a323496dac200418120c9d0634879a4106e1df70b7b82a1412c6175304ed8576c16161f0b0465859ac19121d310b7c4e2d6181223350f84854dc136e0a8504b187fd42ea62b3584ed8bbc43bb52335909a82ebc139e353585428eb524a6b0ab10bbc8980451ca17f8909acaec4159e1faf05428258c3fea20350ba94c8d619ee1e370b278793c3fea20350fc78a0d6190a151305a9480d613b60bdb058582a2c3a161d9b0ef58dd847fb123d58ff188e427bab0a091a68832ec11f61ff10a94824a443ab1f1d04f285e9c137616c6936ac24a413c93ad586048258c2ea609db0aed8776c16161f0b06458232c3f56166b0fb58322457d217450e988ba2414c933558e8c859c43a093d55854e830d45f2a153d04ee4e5561412177b04d3877c47cab15290f8e4b9563ffe1ed50f75857ac16160c8b0aa58226c1336175b15848b5043dda0a4d06268544c3ce12f95854e85f543afa0c349dcac7b34115a1ed5058f877ac150a0963054582f6c2ea529958ae687c7a632b0a090e9d822ec16760cbb0bbd8269c13f60809112282272792b080918988ee42692b177b047d8a08416760cbb05f38e5127e2b0c350bea875f46ed12715860087cb410121ff10f8e87b042ee21d4d0bea4945613a616fb0f7d82cec3e7608c704d385d1c13ca1f1d0ef987c92642b0a0904e9822ec49520cbb0af6827ec3fce3b9117f4831227fcb))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x283b86008f36c6c020be70ff382cec1976177b045d8bb6c63b63ddb840487cc411620a410b7b82a146dd531db8f1687cb4165a32da976dc57c43fe20cb10f1687cb465b71e0f19a58283a79b7215b0b7b82a146ab524db8b64879b45aa128db86008274c3c5a3215052087cc410123c950bbd8a0843cda0b3b0af68de626ab709630ba98576c3e16166b17944856e11621ec518f188c6c55361db11f4d82794118e0cc7056382cec3e760cbb0e9d82a1c170e17fb0ac38271c184e08fb0404878b43e5a0b2d0f0788d8c3e4608a30ba185e0c2cda3e8a9f4dc7f1413ee3de50b02878b440552a9b84e98906c2be20cbb0bbd87dec3ff60ac70ff382cec3e7609e5042382c94156617790f368a4643d91231b854e8dbac2be2177b0fbd82cec3e761dbb042387e9c3c8e17790efc85fe42d7a09dd046a85a6418a20aa09a0dc9fac43d5241b8600822ec11f60a410558857c27fd734d1065d823ec415527eb85048d80417ce0c17059d826ec2ef61dfb0624827246b261ecd15c9487ae68d6356b13758a3aa6dd70b71127549bae61d634d1065d823ec3fe23ceb84fb82dc4190a24eb8f07876c4412528eb9bb58c3ae3c5a30130f074fdae13ca09c505594ddae180234d1065d822ec11f60a41040482ac45b69356b860082a743d9a34d1065d822ec11f60bc7063387fc410122aab052087b042f9a3f1505074d1ae141209c9062485bec3df609fb0afd877ec16761f3b065d85aec1376177b0ae38269c142e1d7b0bc3822ec18ce1e87060b8d2ac3d9a1ff119558aaae16e223929955c3004148217cd138a8283a6957262b0b7b82a147c562f2b1055c202414623d8a9795c7b4c3c5a1e0f04b188d8c2ea61f2304ed82c2c3cd61fdb0519823cc16e61e0504fb4f8ae14c62fb312c585d4a4c5731e31be5830043fe208090ed882ac413ee0a41061282dc42c0a202b8f07879ac7e6228349be5c30043c5a1e0f11b187c8c2e8629530eac8c72c3d020ab10bb8857c263970c01052083144153a09d30edc856e42cca0b250b4c82acc13ba0a6d130c4932e3da615950f6a87bac2bd60b0b064587f6c2eb60a33056187c8a66970a090ab285d946c021e1d05f385f9c3fce0817060b82cec3e760cbb0b5d826ec2ef60bfb04c387b1c104e1787045d87a1c3bf61ff51bc583124139226929bc5cc78c46c61f23045185d0c2f063e8a9ec5c258c2ea616f912c5c576c3e16166a94c5c30043e420b2105dc4fa2e1802348b0f64857c4162217110520875643e420b210f5c4d22e18020a09054e85d243e6215b5052087a543d7a0c510b1c875643b71330b8f6985d4c47861ddb04518322c17661f6b05324c42e19ee20d30afa8e3cc6c020be7060b82cec1376177b0efd88ecc3fe2080905188d7cc119630b31e7982c2c11620a6b17d985bda57e70c010f688274416420cc105204d7ce18123cf30524822c4191216f70b1287a44150a0963045c85be413560b0b05354f3ce14120c4904e48ce4c6b2538f385048274c676609c90b1288ecc77660b0b05358fecc72e62373862485bec3bf60b3b04dd8d26272e70a090f6987a441172166d0ad582274792a1f0b04d385e9c3e92083b059d826ec14660b470b63875cc3e4a09e49fd9cb4cc5f670a85053187d1419f13bb384d587a44710133b396d988ece3e5a3db38ffa8283a5b670c090f698cccc61660c8905248d344197608fb0ff8876c469660a331ca9876ac1916156b14594d2ce10761f0b04b58a2ce66c209f69859c7b4c19961ecb0f8587a2c2b560a3b1599ce54c146533338f698574c67a62d338b7b8a4cc1162166d1e4a4a4ce141234d1065d822ec11f622930ff8827dc18921db10642820942df625150b0282cec3a8a0c630f358269c1616089d0b21858ec135a1fb299e9c3024150a0a630fa2833e414d6166b058587c2c11961e6b0b6d8576c1912175304a98292469a20cbb047d87fc43b6230d304128581261a715cd0b494834e18121ed31b298cc4c3ab60b0b0465826ac3fb60c891ca9828cc158a2a129ca9c5b0c7dc129538b62857a45e012153860687c727ca70a7b13b4822726ca716251329c7b4c3d2208b904d5856ac16161f0b0ead820ec4f2538538f698232c3d960b0b0f458756c1476279384518b50446912b938ff88ce4e3ae223938ae68783a7b2717cd05074b64e11220cd09ac9cd80417ce1fe7059d832ec2ef608bb134988a4c5b6926938f1687cb4165a091d11a148a4e18021ff10404855c4490124938ea28a84a71271db11449c75c43c1e209384fb8a0d42a262f310a8249c4e506a15131e228276a662708a31189cb5047a270c090f698590c14661fdb051d82c2c3d160cab0f658322412223a1384628276254270c090ead82d6c16161f0b046582aac1912091117004c04e7fc631e311b14ff8e3e4608a318f18af8c506a09f695f1c7b4c13b60b0b0f3587f6c13ee15130f02823cc469131e38642827da43c71ed306198335c14ee32e90bad89e8c19161fa10e8a857ac3ba934e391b187c8c11462d411d318276c16161d9b0fed8c5824ec70c9d050987d0c7e121e5291b1c5d6c47860c8b05098ec624ac70c9d0f698a77463860a33063188d043ca626638bde8597274c70c9d0f6982d4c2ea60b730bde8318c107a2bc29c31c200413b61ddb05ed82c2c19160a8b1cc649e8e10021d5b0bad8236c16160c8b0f458742c119615eb0f258fa3263470c9d0f6987ffc3e4608a312118574c3e8608f305b982d4c13b615db0eed82f6c16161f0b064582a2c2c561fab0f358766c1296166b0f8d85a6c14961deb0b8c8597419a21515041e828f4108615a50f6a85eb42d1a170d0b988213419f21d0505bc4908e193a1ed31ab482c2c13b60b530ba98784c18c6166315e1c28cc7822165c91e1c7b4c3ab6175b05858322c3fb61ddb15d44c70e3fb60c3b05858322c3dd6088b136e4eb0e3ab6175b05858322c3a1615eb136e4d30e57d20ad09261c32743a16168b058587a2c3dd61d5b042d87b5411460c3d0b2e4cd0e190a152e91a1c300413a6) (ReplayFast.packedGroup 6 0x15df0a85822b473020cbb045d823ec3fe2080915f98e53c10f60a7b059d85aec2df60ba71f2a831227a9f086d04c682acc3de608d29ca7c28242e92390e98a7c97a42e39214f85218228a7c9f368f0f914b93e181623c304514993e3e76173a9d27c274c164a16f30f79826e43e3a301105c34913e193a3f8f0ba982d4c3cc63cb09fc7c9e3c19392f8f864e88ddc4f1f1dfd0f7e85972571f08010604827842bc20ab896c7c2cec2e0e30d892c7c556417b1398f8f8a87eb41569318f84d382272431f0bed05e187bd25d1f0bc51b3b4da3e193a1ed31447828cc3fb60c3b05858322c13b6179b133182d4a511f0c9d0f6987d0c16e6165d1f0782d4a4e1f1ed304d587f6c146616c30f1282ae25a1f0be904ee4d43e2ea6258b057c4e43e11923e5304e84c43e18e216289087cce643da53e0f9f988766a5c1f0c090f698291416f13a0f860487ffc3dda1dc9051482992581f0c6306464d03e181215c91b244e03e129a090d04464c03e1682168c9007c7f042d013ff785a2829925fef0c430eec4dfde193a1ed30ecd87f6c66ed33f78400830243ba217d1047c4d7de130a153692fbc2bb415e539f78bd68223253ef0c9d0fed830ec16160c8b04ed85e6c2ea63e7705a94cbde3e3a30110b7d4f3de193a1ed30f598218c4cc61d22947bc274c17ce0917119b4fdde642a1ded12544ddde3bb60c8b0bad859e465d1337790f88597246ef0c9d0ba982d4c3cc60c130b2e4e5de193a0c0f0f7b857dc7cef1e630489859726cef1e6d0ab9499de3da61d5b04ed85d4c16a61fa305b9855cc2f061d229c3bcf344118d28778f698232c3d960b0b0f458756c13b60a3b14c487c8a676f33570f6948ede3da60bb30ad9897226b6f0c4904e483222736f0a091a18831243a4a33d110ea4bade3da609ab0fed8acca756f1fdb155bcff243e4532b78abe82772456f08a318b485762596f0a9d0f838319c7ed138b78f698270c7d3130b78f698232c3d960b0b0f458276c147617531d8482d4a466f0bf305594f4de2df61dfb059d826ec134e0c17109b4c4de14260a32909bce26413a53e378fb88915c73ae27eb063c880dc2bea0a0904e987fd4141e1f2d11b98e24c2fda39e8901bc9f5c3cf22bd71b29833da4faf310b18758efea57af0c090f3c833dc6eae0c8904628a84c662539d78504859e44aae3d97045d832ec13f61fe706248d804139238931aab878b43c1e236304518fd5c46260cf6906bc303469a13f578e9282944543137578f698232c61660b0b19abc756c13b608a30f5985d4a6aaf0c0d10984955e18020a090afa8c09c5a4e0a410e9d822ec16760cbb04d3827ec3fce0c491b0088ecc7bd12457850482a24149221970b728d80417ce1fe7059d832ec2ef608bb12cb8f65e18021d610f30829024b2f3ebb048e831e44776310a90cbc30246a2e1fb9164b8bc5c2bea23b304e98c514692a3eba964bc30047e2e15f518138b49c148223b310724fc5e18122f178f3c833dc6ca60c8904658c2cc462f0b0b1e8bc590c5a2f1d5b04514d45e18020a0912b3833dc10f2310b0b508f79c3c5a1f2d0f078283c46c61ff512d48228c142a17830eb087984181a166d0520874ec167608c70413856d41992236704f24f79e180209d31973857d4604e2d270520822ec6a4e24a9065d877cc75cf1fe71573cbfa4772132e786008282413a61d610f30829043a7608bb059d832ec118e09a70ff388d9c13ca16c905e28e56246cf0c090fe28994c70a60c8892b3c949c40ce3e671fa3831e46d0d3e678f168783c40f627bb0af8823ec19760ac704f287b142dee3e2b063c8bcac2bea23ba9033c59e45d4e1e2d0f968783c141e207b0ffa830043ac21e610520874ec167608c717dd827943d8a16f69753c30045e4e1d610f30829043a7608bb059d832ec2ef608c704d38285c3fce0bf1045889c1a5e4f0c010afa8c09c5a4e0a41190a8d49c40f61e0e9693c25847b6535279113828224a4f0c010504876c479d62cc704f8859e44f8e15f510138c09c148222278e9d822ec16760cbb04638ee44504f16c904f24c09e16c23db29013c300440f61e0f190a895824f8f0c0104e98758414821d3b0b9d822ec16761f3b065d8231c134e1d7b0ff38eb1c164a2fe11e234eb1e5c8e09e49563c228c2ea60b5305b98efc2598f30c71c63831e461d538c78afa831e4477530c79b238bd1c7e8f15f51add4bd1e18f20a0915c385bdc7c563c4704f287d241012177b047d82cec1976157b05f38769c5c8f20070bb84d91e118e0ac7059d832ec3a7608fb1f5d4f11e3da61fc504fb8f01c2c0a0b0b04b58756c13b61f0b0f9182d4c1076318895c3c274c11621ec5040485dec3ef608fb059d87cec19760be70b0b82b1c7e0d368784e987fc42ef61f7b047d82cec3e760cbb05f38585c158e1da7138387b147e0f09e5168382c945fc127078b7b8f8ac5a0e20070f07887ec13ed2d0784e9827943f8a0b250559827dc3cda3c0705858756c13b608a30ba985e0c3f4615729e03c7b4c3cd61fdb0f028e01e2c260a329403c2aac548208a29003c282413a616c905e28b26416393bfb85048c78c61f616f7117d87fc42ef60b3b0b7d8312413922db490fdc7b4c2a26283504ed82c2c3cd61fdb17d28781245f70a090ed88a24c189216fb059d85dec415530fb86008282472f61db11e758a24c189216fb04fd82cec1976177b045d892041011397b85048274c3fe2177b047d82cec197616fb05f382b1c189209c90e9282794138a0ab30eb98924c7a2608a2903dc7f144e2609f697ddcf8ac5e5537bb858887b224f770a31045885bdc150a3d8a91ddcf4ec617623b31addce6ec4fd636ba9cddc282415123145159d8faee18023ddb0ff84daee180234d1065d822ec11f61ff104048f3ac14820ab10b7b82a147fd530bb8f668bcec4fd6356a979dc2824151231451e1d8acee11f60cbb0b368ee427a770a0904e98d06c1512283b0f668c5147876177b047d82cec19760be705638ee446c0224da9e1dc30043fe208090f988aaac1481)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac32e308dd82f8c32ddf101f571863da61d0b04459840416160c8b3fa09e18618760a32ac30dce84158640610aca93e84b7426100a030c327441d215d51e9f8eb7a9f43080105ca856542d025ba10e8a8f0a2b74332df26e083214407d73a18400832746c7e2aff0f91877542baa1d5b05ca82c2c2d021d9b058a85972b3430c9d0f6990a8419060a8330d0c2c8c3ab6175b046d82c2c19161e8b0e858232c2bd61e4b04008dd843baa2be913d187d042da142a1af408302cce8267c11adf9ff04a8426d21040087b4c6fc20cc31b1f87c8c3ab60b0b04cd8296c1276164305198304c3c4a0af3259087b543cfa1d41100752c8618120c9d0fff859f42f2a210f061482bb2da431ed32a9087d0c469155219b1f8abfc3e461d5b05ad85d6c16161f0b064582cac14b60aab0eed85564a4420801064e8208418fa168105a9879042a821ea504ec5488610021ed30f6a875042d021fc10f3e8304c469154218400876541186363f0f9187b543ab61d4105858897c17d62b60bfe0c310c193a165d042d87a2c2d163760b3e0cf4fc8f834dc124e05ef06193a1ed30fde85ef43e8615d50519877ac3d660a8b05ed8794a9b831fdb061d82c2c19161eeb0ead85e6cd383205f0f9152706193a1ed32360857543dd61deb1b1f82c2c15161d9b05ed971042cb946c1840083274858208550fde8d8fc55fe2ec90eea50b0610020c9d0b2e8766c10b60b0b0f458212c3dd61d5b04ed85a2c3baa1f230e8a85a042c427740bfa0c7b4c2ba633b706428cb7aee833a630bd282b42ce830c9d30808228c3ab60b5b0bad82c2c3e160c8b046582f2c17d60b1b04cd8766c14b61fdb049d8586c3e36169b062d878ec2bd61ddb372087754767e34b0b720c2004193a1ed333c087b542c2a1d150a8a828d42d02165d05e085f043f8254412e20c7d0c2f7a0a333a20c318c3ca55441860487b4c3ffe1e7d112f8304c3c260a331727833b418c617a5065287a943f66162905d683222cf0308010604832743da61fff0b6a820842d021e4104a0855046d92165d0fde876542f2a0c7d0b1a8243416a617350f868b03c194a17ad0519858244bed5e81840083274c802169d0a8a928043baa1ed504108310cc20216810f20825042a8244810fed82c2c19561d5b0451876942fb144818f698d66411461d5b05ad82c2c3e1608cb05e582cac15d60b1b0b6d824ec15560c5b049e8558c14660c0917fb85f642ab215a50452823142d860c891b6f82bcca2022ac9158c8565417220a930b1482814421d51018fc682432c2031d0b044582c2c19161d5b3d00538066ec21fa1044589e8c19167a0191928228ab4030ab30bf188cc294031eeb0af582c2c19161fdb0bad8d664687e08a2a600c30242a9216490b4659006193a29bf12ff859743b36179b042d82c2c19161e8b042587bac1596168b125f820046ec21dd50e8a85a042c4234c292ffc2004193a22ff0fde821546c7e2aff0b4089bfe3a2a37610eea4abfe3a16313f044548bfe10020c9d0f69881fc2baa1eeb04f5857ac6c7e0b0b0f858322c3e8617bd04618742c11960b1b044d8266c3fb61f1b0525828cc3d661db315f482b442da2327f0e8a8c03a64ff0801060487ffc4cca16810b048592418421eed1c07481fe3da62dbf0fd08dd844f46088b0f918322c3e860c3b11a44b6fe6b3235bf861d8322c1116376094dfc3274717e35990fed830ec16160c8b0f758756c1116179b0591859743f7a24bf9bb085752717f0c9d04518756c16161d0b0ecd859746ec23b3f8400883a47852085517644f4fe193a1f83061e820f43baa2b5f1b1f4c4fe16160c8b0ead830ec787d363f8f75857ac16160c8b0fed85d6c787f35990f914b0fe3c8216809a1fcfb141939243f92248f93a707f165d1b478aadc3b35203f864e87b4c146633b705858766c6fee165d0ba988ac446812ddf864e87f6c18760b0b06458756c13b6179b10448228a6dbf1f6d04768595275bf165d1d5887baa65bf0c9d0f698bd7c2cba0b9b0bcd87c2c19161edb061d85a4c62bd2f5f864e87e0c107a37290f294ad7e3da61eeb0ef582c2c15161fdb05ed828cc16e61e5298afcefc43ca5215f864e87b4c2d3a1f83041e8595414660a130f294897e10021f230ead82c2c3a16091b0b4082f0418e9205f864e87754497215d49bcfc20043baa2d9f0fa08c5643b35239f8b2e87d0c14652d9f8400832743baa15d51b2087d042cba16d10fde8da7e3c963a290f914ea7e703e1fa11a4f82c2c11962be9184f4d27e3dd61d5b19db8d9047c9d309f864e87b4c3b36311f0eea857ac3bd60c8b054585d6c17b61f2305a985d4c16e617bd1bfb4c47e10020c9d1ee487d042cba16d105258792c19161e8b0af58236c2baa1fbd0f914e07e193a1ed31c3189e8c2ea608a30f9187acc107a368e95f7c276c3bb60b0b06458766c3fb6175b1cf7ca1bc3e4529ef864e87b4c61de0a330b898b3bc2cba0b9b0f85878ac12d63cef8b8c8741259df08430f0a8228c78521fa113d14c3be193a1fdb061d82c2c19161d5b0bcd8db4256df0c01147882bdc18160a410fc782dc43c9e2a4d141a4c5be153a09d30ac182e0c169e0a510edc4e9be2fda0b1c9537c277414322fb09137c59743e861f229637c30042cf617071fc0856c250df0c9d0f6982b0c11860a3311a0859724f5f0a091e57831242df61dfb059d826ec134e0c17044e886bc3e3931af98cc8269a435f3d4f04e94fabe19761f07186c4dabe114216f49357c2a74615e09d29557c28242dce3f2f1e684f2be180208bb047d87fc41012157110a04c2be2b461da304694fcbe141209e70ef3832ec13761da7057d87c742a521ff09697c300469a20cbb04bd823ec3e0e0c670404856c42d82222e9317c234c15a61d3d0ff14c8be429e0a329117cef0412b13c2f85048261c2b0e0b3b0f9d85bec3ef60cc7062489b543fe137cf8504857144b9e0a390ac387cec3ef615a71ae7cde04101125cf850485d2415920809044e8fe4411f52ecf8f6085ad26d9f0a09054e8337415ba) (ReplayFast.packedGroup 6 0x1604b3a4c30243e8a2c810eb183014184a0af90e9883222c6931691063a50d26193a165d04498cca417354d49848996622ea930a090e9d822ec16760cbb0bbd827ec929308090ff8832c43ae20c48a0a4c2d14fc93161104ec5792610021fa10aea877542f6a1f4104685192610020c090fff8774417a217d10fe885c24186e17b7043b859dc3aee1e090e84923c4136e1f2d37c485c142f0a1f770e9b9662412264c311ce482d4adf131ed30fff9c6242a1636010fbb8305c13761dfb2de896624487e47d10ae98cedc16a60b0b15f78226c13361eed050685934d5e15989b21887b4ad3131e1305099f182e3130c9d2c0487c8c3ab6175b05858322c3cd6089b04cd8766c3fb61ddb0b2e826f4a2120a0d2a44947c4193a1ed30f26859342cfa0cf32298552263da61fff05199d1043eee3f451bd29fc243dda62090b26876dafe134f090f2698c243b6d4f0984ca831543b6e0c011bd28b5942faa1ff1040487b04a6130b71052058c26e8821f771bd28b594ca121ff10ba6954262e060834b284c2824f4122d65065d9a42610123b9104648d342a2130c9d0409831f4141a51f10f09829343eee0b6d3d048fe443e397a09854e8319c13ce4a0984ee9c82615a61d3d046958826153a1e5504f685f54106a1f1d059e8269c13ba0b3b0fd35e0262aaa0a40ac04c32749fe208a30ead82c2c11361d9b0b2e87ef42f7a43f0a7f8c3274f9e24df12ef8820ec18761f0b06458326c2f36165d0fde90fc63c9a0a0d28f8577c63da641f10519537c6193a1ed30fa187dcc2cba0b9b050687c2c1936164d28f8c76dcc3e309ed25d8507c63c1a5171064e85c6c1616089b0ecd859743f7a1e4d1e9b9abc6d3621db6a578c30043e2a16b10bea90bc611420a40be78c32743da617bd05b9859743b36179b05858322c2e360c3b3b18523c6193a1ed3231887ddc2a1641710b2e8766c1736179b058587c2c1916171b0ead8326c187608a30f9182e14cae261710f699d8c43da61f730b2690ec2cae31ed30b16876dca2e20a3305b987dcc2c995171ab1887b4ac2e30b733b18505c6170a0c9d3a588228c3ab60b5b0bad82c2c3e160c8b0f3582fac1236089b04cd87c6c2d360adb0af59e1c43f7a17bd0f26876dc2c5a7db0bc38c22b4e7626fb12658521c6120a1d36b838c7b8c3d6208d304048779c13760afab7d8c32742cfa0c7d3a9855ec6160a0ca50a8251ec62d9a1ff12dd8c329cd7630b3b0bbd52ec665ee69b0b9d8c28d4db62179521d8c76dcfb630c0d1e9b9a6c2db631fff3f58830347a6e69b10edb82934b6621eecb4d8c282413da39e905b8875c451b60c48bf58c7b4c3ffe1fb50e9b9cac42dda15d30589833ccf66209050f8285d8ae5631f130f2654ac6153a222f1de085af42da55cb1863087aa411e14cb18b0a87b52e9631ed30b2192cc43e461d5b05858226c13361fdb049d828ccb6626f30bf98c221c2d7615e6b798c7ffc3a6e0a25058982bcc3b6a0aecbd98c7ffc73ed5b318bca8744c3c994b31864e87b4c3e86087d0bde828cc10761f0b04b59d4c6ca6215050e9b594c6194a45318582874daf2631ed304ed8576c3bb60b0b0f858322c3fb61f1b0bad87c8c3e8676318519958c63b661eb30446518c63da65fd1391896f44c5a2243eb918c32742cba1d9b05858756c3e465bd13f08530c63da617053c18990c6f8c215d33a685e0c63da6243f11db87acc2ea615db0f85859ac15f235f6afe8c327411461d5b05858766cf7a2165ca3e8c244c3a6d7bd1bd6896f46190a1d36b5e8c310c11460b5b0f8587c6c2a2a34e8bee8c7b4cf5a27c610ae99d3447b923e7122e8c7b4c13b61ddb05ed8afbc16160c8b054582bac1136175b0ef587c8c3daa56d18fb982dcc2c9a1654bd68c32743da6169d121f8574c5c9e62d18f59876cc2ea615db0f8587c6c111974d19c1f83272a9a30c850b175934610020c09064e966843dc209e10af08778419ae0a010f0082424161217d706059a1442d3a6d51045182d6c2eb61f0b064582aac3bb65d510f5282f62baa32cb1121f5b546caa24dc13de08da7c11a16551853083184c2a217a50f5282a1419a24451062558546193a1ed3121f8574c3d6633b70ba982c2c3bb6154b0f358766c3fb60c8b052585d6c19a21f2318b082a9410fa17bd18d1825c43a0a0996a228c7c2c14560aab3dc85a146193a4b912dc8859743b360b0b0615832ac3ab61f233f0887a942d0a0a853dc8c27a413b15b919e9f8545478514b91864e9da4479b208a30ead85d6c16160c8b05758246c3b3615eb0eed85974932217a50668526463da63dc93e3082d4c3daa0b73050985dcc14ea1654bb48c327414c20c613e48859743b360b0b04258756c19a21f230bd29f842f9230c9d061e87e0c107a43113388833442f4a7c610ba989a2413b61ddb05ed82c2c19160a8b057585d6c3bd61ed518d185952ce23084b052582c2c19160aeb0fed857ac3bb6215f0f6a50c463da62bef12658794c2ea617a50642833445ebe084b056185dcc1616091b053a54446afc26011310891782fc2333b71b475784610020c9d0e8585c2c1116168b126182c2c3e160c8b0f458208413b66810b108c32746ec215a10fd085c2c1116168b12618e18c3e160c8b0f459a0462dd60c3b042d8857c2cb96011b3e08327411463c290ead82c2c3b3634b0abf0c32742d3a6be123e098404767d6be1a2f08dd84e7c30c9d0f698742c11162aff05858322c2f7a1f4304ed830ec62bd45e1b0808228c3ab60b5b0bad82c2c3e160c8b046582f2c17d60b1b04cd8766c14b61fdb049d8586c3e36169b062d878ec2bd61ddb372050b8657de6b610461876546c7e2aff0f91857543ab60b5b2a1082c2c3e1608cb05e582fac1636099b0ecd8296c3fb6093b0b0d87c6c2d360c5b0f1d9b902d6c3586129b08930c6ec153618400832742daa0b950aca989846c7e2aff0f9185a043ab60b5b04a082c2c3e1608cb05e582fac1636099b0ecd8296c3fb6093b0b0d87c6c2d360c5b0f1d824342cba6e41041e83232c4c3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f0529845e7e683f21ff10bbd82cec2a4e0ca70a86982e283f30c01050482dc43ae20c490458820242ef61f7b059d87cec3a7608470f23829042ef217e90efc5f3e657d22c80ae7cd0ae4e5721fff34349c3e42cbe150b05af93164165d68f98ff896ec4199970f98fff9bde42e1e150b05c7931642bed6f79864e87b4ca8f261790a858d80417ce1fe7060b82cec197609bb0bbd822ec3bf608090ff894ea492f20a5f0b5796f243e2675d8acbcc8a4c11620c48a4bcd3164f7b21e130e97585e63ffe6e5904e987ffc10a61e0b050582acc17ce1fe7060b82cec197609bb0bbd822ec3bf608090ff894ea4173e4b390f8985cbaa8f30c9d0f6987ffcbf7248790fab9a4e290f30c9d0f698542c3e5a17d7289c8567abf730c9d0f699ef642f7a0c7d0f098304c3e46363f05198756c16b6175b058587c2c191608cb05e582fac1636099b0ecd8296c1276161b0f8d85a6c18b61e3b0eed95ae43e5a1e2d0f8f8555c2c866740ab5cc7ffc3eae0b9f04968327c2baa356937205cae63ffe0cdf0a859c2e285730c9d054e87b4c13a61fff369c87b742e660cdf219c91964817226af385cc2f7c98b20aaeb05cc27b4199940b98b738779c167609bb0e9d85bec15f608090ff894ea418be1f13055752ce6193a61390f6954ce62bd216c505fc50ce63e5a08ad32688267ada7355d9064e87b4c3ffe686935ec87d5cec726939856f832b4193e5139b1ac984e62cba42690ecd96f2416163d1705195d8e6193a1ed30fff9ef642f7a0c7d0f098304c3e46363f05cf828cc3ab60b5b0bad824b416161f0b06458327c11960bcb05f582c6c13361d9b052d824ec2c361f1b0b4d8316c3c761ddb0aea8590cdc817bd9864e919643da56bd9864e87b4c3e5a1e2d045698964c9a21f1f05098784cebb37769051955766141209d30fff9db64155a16ad0e878597c163a1da7065d8279c165e4c5927b482d7aedb30c010f6987ffc82b21f170b87876042bee4c592de482e3c146616b3326c87fc419f616bb04438c362c9b30a09064e8274cdab2160f31ac85974a1921d9b0bc682c2c3ab61f230ba18c3642e0e0b3b0abd82f9c122e17710559824a42a520bf2b1acc32742f7a6ee913d187c8adab30cd50f068f492eab31d5b0fad82c2c151608cb04758afa419120c2516405456615662d8f05f3505663ffe6fe93b2c9b96615be4c590b975d966193a1ed33a2c919662cba1d9b05858756c11461f2305b99b162c4b364d10acf50966c9a2152ebe2cc79b4141a3b90b62cc8d243da54c59864293522e8b30c01050483274153a1ed304e9826f42f7a1f230ead82d6c16161f0b0fd5859acc9a25b19058987c4c12260a330acf8297c2d6666990eb882dc4b1325dc9040482acc2ef61f7b047d857b416761f3b065d874ec2df61fa70add8769c14820c4904ee82c7410321695056485702cd330c01054e8274c3fe2177b067d82cec2d761d3b065387e9c17ce088704ee82acc1606481904ac9e26610320a40ac4cc3004141209d30eb882dc4e6325dc9052082acc3a7608bb0af682cec197609a704fd97062b6330b79326898c642d5d731986009a46414116319854e87b4c3c260c13051985acc2a5e6c193c8c9d0643fe17919bb0c944643a5d69198b6087cc46a622cb6a88cc3004a7520b7104fd8290419764e198b608b2daec330a0904e9874ec11760b3b065d8269c13f61fe70559874bc2bda1d712e0cc891416396c19854e82024e833177b067d82cec2d761fa704439406413b948198af682d542d99501985818256416d21fe917d98333adfd30853203487b4cd0d269692de4828cc2d6660e93db496ba4b9d27de926b487fc2fbd30c01050487c842ae20c49046487d24e3d20cbb0f838319c93d33bc10f2c5c7a613a60ac70ed387f9c13ca3251058e5bba610020c9d0bde831f46c7e1ed50ea085752b5d31fff3e74826f43e267a692f3491da4173d7ce9bbb483272b9d30c01054e98b2415a608d30e9e8780c77827a690fd38290416760b6735b4583a62df609fb059d832ec2dce4f69adb49e822eed3165d118b8766aced3080923b4d4ea43fe17b69a6b482022b6d31e0305695ada62d620ab10ff15cda618020a09062485dc43e621d7b1327829029ad3177b057d82cec13761fa70ef38ed82b2d337611bcf5a5a6193a42690bde831f46c7e152f04cb892fabcd30a9d0bbd82bec167609bb0fd38779c94117a69854e874ec3d760b3b04dd85b9c14ce4a08a134c32743da6165d0ecd82e6c16161f0b0ead87b6c3e460b7306495a1a6193a168b157f87a2c2f7a2404a034c7ffca7925fc9065d827ec158e1da70ff38545cb45208090ff894ca43eae7da8a9d4c300414120b7130e45f6a6c65275a90fff94ca42e5d75a984008300414120c9d0f698274c3ffe5bc9051985acc156662a90b2e85ef43e262aff0b40859041482157105b883124173e08c90fa48a544163962a984008300418120a0904e987ffc3b36179b042d82c2c19161e8b05b582b2c2d162be90b408590414821571062482924116208c90fa48322413ca0c250ef98b204163a1dcea994c2834805163298600828243b820a410f98831243ae209290a94832749c521f230ead82c2c3b36165d04de9b8a4b7921d130e975b8a697921ed2a714c7b4c13a6174305b982fcc5fc20a32ad14c2becc45209bb0b018779c15a56229854e85dec15f60b3b04dd87e9c3bce09dd0a8182b4a88530c9d0fed830ec16160c8b0ead85e6c4cc61f22a014c28245aca6908afe4c2a743a761ebb059d826ec2dce0a67184282b4ab793171305899432297930a330b5997b22a79309e73d048580c15a57dc9841285ae2bb930c01050482f9c3fce0c17059d832ec1376177b045d877ec10121ff130e4c29043ae21f31062457b26153a09d30b8198b2415a60cd3050582acc3fce0cbb06338b2dc2d7a09dcb164c30042dce15e70ef382cec2d7609bb0e9d87e9c110e0afb0520888bc2d820808b864cad943b3150c9864e87b4c2cba43490ecd82dcc556d4f498400820945392) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17351a1482d6ad96b0c9d0f698766c3fb6093b1f2485972f16b1fff0baf8237c10ee0a6f0bf7831e4866a09db0eed82c2c19161d9b0bad8228c3e460c4304e987ffc904a34610b598d5442a9d43358ba982d4c3cc67044b69ac276c3bb60b0b06458232c3ed67cd4bc9ac7ffc2bea5fc5046f87d5c10ee0a6f0bf787fd4193e1679301a8200418020a9d04b182cc42ea609db05858742c986a168104ee877045f2a6c35864a82902986b0801060082a74112a0c350b9e82cc42d021dc1052082c442b81603584b1830242ea609db0aed8776c16161f0b06458232c3f56166b0fb59cb54191173d58604828243ffe0a310f98822c411920cb10ba49735411be1f57043b82c3c14de0adf0ee782a1412c6175304ed8576c3bb60b0b0f858322c11961fab0b3587dac19120c79396ac2d1415f20b7906129f35657d20a64ae6ac2004193a56e524aa9e554150a6555206a905543bca17e504b1943562ea620b1064650356193a1ed30fff82a8c3d4609a30ee985d4c2bb61ddb0f858322c2cd61f1b0b4d85d6c15f20c8d0446826942f5a15350e9a8228acaab09631bbb85d4af2ab1fcf05e787b3c82a9495584008327418d21e6913dd505568d2a0c0d232a5795618121ed3042282914159e09631a875195618020a9d04e997b14632a089d1dc8987c413ca0a4104d38569c19765fc5059d87cec16f60bc7063387d9c15ce1ff1054382e1c168e162705f38561c184e16172b2282c8411424ee53aca9e6542bba09dd0bf1880443e4a0ab30ee1856e446621d58bacac2e94190a5bd1051790962f32b51950ecb82cdc175e33dd0fd754656153a16793af291924c9a21e5d39f28795c2f261d59223251a5610020c01060487b4c2bea5ec518ca82274772209e505208269c2b4e0cbb0fe297f143b820b3b0f9d82f1c18ce1f670ff882a1c170e0b470b1382f9c2c2e1db105b882c8411426515277292f94d7ca0c850a898a0d413b60b0b0f3582414148a17d10b3c9a852ca2b0c9d054e85a742bba09dd277292f94d7ca0c850a898a0d413b60b0b0b15879ac3a0a20110f92878e413321718b50ad3b94a42a1ff50f2b5485618120c9d0f6992f94190a6be50a898a0d413b61ddb05858322c11961fab0f358226c3b361fdb0fb583224120a1d050b2e875e42cfa094d0ee487db459020a32b5f2c7fd43e3d4be58ffa854bae7cb0a9d1f088274c16b20b2505598cbc42a8615b4baf2c3274153a09d304ee85f8c137a20110b2e82acc3b3616b3174782c2c6d1e178319d453b96153a5b6504e955b9618020a9d04e987ddc19de1ddf0ec782c7cfaca15f52f628c654113a3b9104f282904134e15a7065d97f1416761f3b05e38319c3ece1ff50ff882a1c170e0b470b1382f9c2c2e159f059082284b6cb5c250bea820d43ab20b59059e82c94b4017d658b3c83004153a09d3312c82834bd8a3195044e8ee4413ca0a4104d38569c19765fc50aaa82cec3e760bc7063387d9c3fe217d5041a82a1c170e0b470b1382f9c2c2e0b21059e9709413ba17e30eac8804446620ab2a232d9c9469a20cbb045d825ec11f61f0705e38319c10121ff1186c987c4fb4a47a51eea913128f4b0c0105049eb14a34a625906248f2bc45264e190ad85f69618020a09042991a94a34a0c4904e48f2bc452615b10b2085b04596e35cca8d2c274c2df61dfb059d826ec134e0c170f8e8227417da3350a352c3004141209d31eea831242df61efb0efd82cec3e7609bb04638269c2f0e17470f138305c13ca1f1d044e82fb4156616b3043692094b04a57251ef28228416425c24ab92dcc642b6167258600828243da60a893a6297b14632a09e50fe297f1410121ff10f98822c41192089d1dc88269c19760b3b0f8382f1c18ce0b8705a38589c61b20a4130f896f1411420b21326897094c4b2582504e787c7c12c64825185b8574c57d2330aae12c2a742faa0835059e827744022097d30125e09616062b68ac12c321484b168258b208d732904b243f2cc45c0962ee21ff0a812cafa4b2d16025860087c842b721f24afe2c274c2ef608fb141082cec19761df305f38ab9ab78b0a09054e8274c101208b10464832c4113a3b9104d3832ec16760b7b0fb38279cf41216fb05c382d1c15a67d4504be985142c661f24af62c2824158e16c7065d826ec11f617a71ae75eb16180274c51a688aabc1976097b047d9631410124c450f4089ebc2b6174c5850487d242d923c94a262c2824f18b343106245631618020a9d04e9822ec11f61f6704f39e8241482080904698797414e66b68b3a2c322457d20991066856d1614120ac70ed38279416520b1cb1a2c790c3a223968bea2c2a74ea8a08d30f2e87f8aea8b0a093d04979a41976080904649c7a2d28b1f231b1f8abfc4dfe27a2b0a2c300410121ff129d49cda4ac8a0b210adc5591618021f210bb851916141217ed050687c74134e1da7059d832ec2c4e08fb0f7a878a43fe14c4585048202413f208d30b7382cecb08b1d3b0b7d88a4c18917045860082824193a0a9d0f698274c3ffe08130ec2910a4b9f208dd056e822cc15ae095d049987d7c115e4c592de48577c146608ad0a8599814ac0a44850f629c1c42c8608a30ead82c2c3b36165d0f8987e7ca50a1d7105b8831242df609fb059d832ec2ef608bb1f8282902a50b0a090ff885dec167616fb0a938329c1892150d0ef683332890b0a090be79e414197609fb0ed39ac14189263050ff887dec15f61f3b04dd85d9c3bce08d30ff187eb474dd6b058604829242c867559045158c1614120c9d0eb8854a43f3e1f1d0f89859743c1a29dd0b4f5e416141208fb0fb38279c101208d30fa487f8c795e0c490b7d82cec134e3e40ab02dc01413c96605860082824118e0cc7056382cec3e760cbb0e9d85bec2ece08fb04f3820243fe208d335b4829042ae20c490458832c43fc57005864e87f14fff27768a002cf0bc10717ff98600832742f7a1f130f9187e7c3ab61f5b058582a2c119608eb3e7c85f3ce0e279f90b7d827ec16760cbb0bbd822ec3fe2) (ReplayFast.packedGroup 6 0xa9d0fff9ce74d73a09dd043387cec19ce1f9304e682b4c2e060c9eb5cec7d8ceada08d2b9cec3004153a1fff0b7387b9c2bce4f4d059d87cec2d765e693d3487e9c2c2e17c70ff88290413ba32f1045087d8c2ae609cd0a9e87f54193d569d860082a7413a61fff0b199dc742dce09e70af38779c16760cbb0b5d826ec3a761fa705638221c15f60a4104f287fc43e4208a104f9857cc139a0c9f2c26827742a061e58bb8ed287418020a9d04e987ffccc3a08090ff8822c4196209cd064f9c4742a060ad30b69827cc157a09e5247682b1c11420cbb05e387f52e23b0a9d04e9827743f4e0b3b046382d9c13ca1fe304f98234acc3b09d3047d979a4197609f31ea8528763ffe1e9305698580c139a0c9ebe0ec28241192700cb60eddfb48fda7bed200e8aec4afd9441d864e87b4c3cd61fdb049d874141466087d057950076139a1556bff6cbb1419395fed860082904c5926bacbbf6c273410bd57ed84e68793acfdb1f0b0fc551fb6139a1faebdf6c27342f3d5bedb17691bb2d7db16ef04e6827bae7db080115b285a0411d20b98bef6c26dc139a1db6b6f6d57d4e3da586cbaf6df9b43d265b68b2f6c7cc4e01945ed8b369c7a2f3db0a9d0f92856e411fa3b60b8f6c303484d951ed850687a7ac3db0a41058e8c0443a755eed8e9d87aec167609bb0b8385b9c875946ed84e99813415660cb105f39aec4101152ed8f368e162c5db09d30458820242ef61f7b059d87cec108e0be70f2385de415660ce30bfc523b618020a4118e485dc2c1db0c090f698232c15d6089b0fed824ec19120a33061287db415e6094d056182952e6db0c01055d8221c14820a990f2c575b6193a1f9d10f182a7aeadb4f4d14f0855cc74b20a170b0b82cec3e7616fb047387decbe9a0808bf36c282413a616333aa2827cc3de609e5056385b1c197609bb047d85e9c101208c9058e509b614125ec504f297f14101208c91dc8832ec88db1f0706339cb32b0db1fff0baf8237c3eae08770587829bc2fde0c792dd693eb613ca77ad846382b1c16760cbb0fd392b32b75b1fc53ed65aeb63a761ebb059d826ec2e0e43ad853399fd2fb5b0c01050487ffce01a0a310f98822c411920cb10ee79c8b43f4e086706338299c16761f3b065d826ec2ef615c705b385b9c2f0e17470673827ec2d0e1ebb0ff8829043b6208a129d487704173e172f0f829a2b42bea1ff52a848327ad15b0a9d04e993cb43cba7f2d04f99c822fe5b604d0fc987d8c96994f2d854e8274cb65a09f30fc985df4b3995b2d8604832743da609d30fff8234c15a61fa30ff1858cc2d661f250f1c826642e060c9f14ee9a51463860a330b8987d0c3ee656cd14f78597419161515056587f2c3d360c8915f485eb4a39a1628b916c274c931a4e4d0b199b334df9a3bc1056985b9c2bce1de7059d85aec13761d3b0abd85bec110e0afb0ff894ea4ac8a1e58b7e6c3004153a15930bbe98f3414821d3b0b9d82cec3e76177b0ebd9c092c79b4acd065d85a1c3f0e1f472ce69d7363fe20cfb057d85aec137677f4ace6c30041642602538e6c5d643ab151cd8b4685c6c3e360b0b0f858742c4cca09eb281255b361256156b1e7751b3618120a4b056599d12d59b62cd0f6952b363e0e72cd84f399fd2a59b080d041a58b3611162aff064582b0cf0c16ccd854e827743ec64b4d27a68a7842ae63a59050b8585c16761f3b0b7d8239c3ef65f4d8ff894ea43f254f4d860085b9c3bce0b3b04dd874ec11ce0afb344652d3618020a9d0fff9e824bcd27a690469832ec3fe20a410af38785c16e208a10b5d8cbc42ae60b9f0be385e0c2a7a1fd504518eb0c193d4e4d860082a7413a61fff3026857cc13e64b8d3dc687fc4193e5fc9052087c841142584d04ee8540c15a615e70b5d8221c3cb1584d8b0182b4c15fa16e7059d8599ac09b0a9d04e982accc71a0be70ff38797416760cbb05b388f52f71b1fff05929ae366b62154ea5c6c2becc7ea09bb0ef358e36180209d3055982f9c2fce1fe7059d87cec1976177b0673822ecd11a7a08a4c6c7ffc2bea670d3f4687fd4193d7e8d854e8274cb51a16033846827cc3efa0ab3142c820d2b51b0c01054e8274c13ba15033846827cc15660be70bf387f9c16761f3b065d85dec19ce08bb3446c7fc4a6121f92b846c3004b4520ad32fe487fc42bce0a41045085aec2f8e0834b386c3004153a09d30fff858cc3fea0c9f22868285c2c2e0b3b0f9d874ec3dce0a4139fa9683413b9450d860082a749c1a09dd0b019683414821d3b2fe482cec3efa15c7041a538362a0673f519788579c186a7a0d8b5d85f1ab41b0c01054e85d542c0608350ae385f1c167616bb0b1387a9c19f615e70ff882b4c16e20b210bbe8307413e9700d8404940362ef60cfb057d82cec2d7609bb0fd39dfd6110e1de733fac2a74778252b105698796497eb08fd04ee5cfd63ec615030b6958fd69bea09d2a1fac274cebea0ce30559937d613e63b60bafac5de42ff155f58fff9cf541012177b0fbd823ec19f60b3b0f9d832ec2d761d3b04238589c2a4e0ca70f5387e9c17ce15bb0bfd8791c2ece1617056385f1c13ca1fc5347a993d4190a4eb50b97553d6155617d8b27ac763cad6944f58f218228c62d20bd8b47ac2004193a1fff35ba831a414d216690f3485c5c106e1df7058787c3c2d1e0b9d1f1b8763ad6eb0c01054e8274c3ffe56b5275a85d7c11be1f57043b829bc2fde0c79223a857d4f26a1ff50ee78327cf8ea1ec90588829042aaa08350bea87c54196a08950a868277412fa157d067a85bd43be60c1d059082b32f8eb0a9d0eb6825b42ef217f90efc85af43bc5447586048327413a678b524da82acc2d664825143b85a7419127c610eb68200418021ec9133b8304416161d0b059582c4414822be906218770411463cd90b4082d6c19a21ee90f8587a44155615590eec526d63ffe1d7305929f1842e5e154f048982c646fc94eb5860697f12ed6b69c1045155ad63ffe1f7706778777c15be0b1f2fe2857d418f20a0d312c50ad61146))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e58bab1c7ffcbfda79632eae9258af2c775cd0fff82dc492c70b9f04e68c70aa2c708b10f62820242ef61f7b047d82bec16761f3b065d826ec108e1fa705f38791c158e1de721fa8279284c71fff0afa9f68c15be1ff532318327aa8c70ce305595918ec0c6700ca231c3274e7da70c915b28546417320ce90b2e5818e18020a090f98823243e9277ad04f2926343f4e0a67059d826ec2ef615c70f5d87fc4148208a12a845f68ee98a5ec5213682794bf8a0809065892d0cf3471ff50acf5668e141209d32161859943e9216c90f6285714178a0cc9040485dec3ef608fb067d82bec16761f3b065d85aec13761d3b0a938329c3f4e0be7048b856ec3c0e0c270bb38769c110e17c70ef382acc3ae66823063c82a74ce4615f53a9e83254112a2a6eb391dac8ca6461fff3191829bad6471fff046f87834e9895323a19198c8e141a74c4a191c3004153a1fff0baf821dc161e17ef0ee79788cb4521e9304ee8540c2da60abd0b5e87f542b827808af11c32743ffe0adf05429488c866a7c610eed85a74191648250bad89c62a4475823040e87954a1fa0c01054e87d34119a1d9305b882774f2fa0a40ac11c7ffca70568238fff9b70c400e175f046f82c3c14de17ef0ee78327c18f21ff529e19bb0c15be09930569979a4103a2230a9e1c7ffcfb8617cd056f5f70e13260b0d31615b70e3ffe7ac30baf8237c161e0a6f0bf782e7c3b9e0c9f063c87fd4139a1fff376199fd415bd6ec3864e82a14f8c2169d17278590c90497ac385f682c72b5871e0f0f8f87ebc10be1db7326858b0e4c5e0a9ca161db7b4d3ba638325c19a30ce98744c3052f85f343e3d44c3ac61827342b3d58c385e68a652d1870a093ba1823241012177b047d82cec19760be705639690aee870a0d2f628227413ca09a7059d82f9cd4854b438600828242bea5ec518a282794bf8a08090ff887cc4116208c905208ee44113a08a10590832ec134e15a705e38319c3ece0b3b0f9d82a1c170e0b470b1382f9c8f055a4384f29a90e18020a093dc1820243fe21f31045882324196248ed045082c84f08564438beb857342aad78438f068ee44113a0cbb04d38569c178e0c670fb382cec3e760a8705c382d1c2c4e47838b0b93b92f7070a0d2fe256e0e3eee15cd0edb52e0e3ffe0adf29c1c5734173d63838fff97574acfa67fd05b899c0c13ca5983056f91a0cec0663dcacc1dba0c3e620809047d832ec3b4e5a0304e99abf4f8056e8384e9968f4bb7a0ab30f3694ef28d0709d30f98820242ef61f7b067d82cec3e7616bb05a38549c194e17fb0f938585c110e17c7204187c9413e61df33e0182c342a1a4e02a041c274c3ffe0b25055998f749606417d2e7e59c0e158e4a3d065d87cc411f60808a581c274c3ffe76030f98820242ef61f7b059d87cec168e1527065385fec2a1a61030aa782c9415661d6d1bdd5840e13a61e390f92827cc3be64e038f2a87d32ec075a3d353e976f2cc0753a904045180e3c861d112c015680e141a28dab501c30247b521d9106445480e3da60a331c148eadaf80709d32401858ccb47a1f310404823ec197645ed34015600e79b20cd0b401c7ffcaff9480384e987ffc15665dbd0f988202411f60cbb0ed394bb4affb63dd056f59ff613a61ff10bbd87dec11f60cfb059d87cec197616bb054382e1c168e152706538239c2b7617fb0ac387c9c2c2e0ac70ed38221c2f8e09e5317e96bf495fa4efd84e9858cc3be671e90666831b42a195afd84e99abf613e64afda97682acae5fb164f0be68233ac5fb1fff056f9a3f4c7b95cfd860082a7413a60ab32ede855b43d9276bd05608e3a2d1fb60fd0f2a82b34a1fb0b0d0a86583f613a609f305599a9f43e62417d0a869c5f43d9216730f2a83004153a08cd3cbe827742afa177d047e87c943faa083504e0855d42c721d590adc5e5f6153a16950ae085cf43fa9717d860082b045f620b92a0bec2a742ada76bd054a827743aaa7dbcab3ec2f9cbb920b3b05b8969f62ef61ff0b53ec3004d0fa1ff10bbd82cec3a761dbb05a38239c14820b550f9282a7418a20b93047e82a82d0fb0c0105b8829043a76173b059d87cec2e0e1747067387c948e7a0b92b3dec3004142e1617059d87cec3a761f7b1ec054ef618020b7105a6987b2fb7b157d0fea576f6180209d33d5e87fc42ef608fb059d832ec3a760be70ed382904156652ed0fff82b7c3ffe66bd297698f72ed7b32f104f182e32cd7b0b55058699d72f57b0c01050482a7413a61fff05b882904bb921d3b0b9d82acc16761f3b0bbd85c1c134e0a170ba3820243e4a08c91c2c82b7c2f9a0c9f239e8277416060959065e85af42ae5473d864c89e02f67b1ed32a9e8254c13b61ddb05858322c3fb6613d0bad828cc3ee61f22ba9ecf5542b69553d8f698584c88520a32bc9ec777c2f9a1e9eb49ec33bc2f9a0baeb89ec277c2f9a0a9eb09ec32743da61d9b0fed824ec2cba0a330fa182bccd96a5bc90b57568f613a609f3311e528f6180208c71dc082b1ac47b0c0104e99c0f43fe2177b047d82cec19761d3b065382b1c148209e50ef9890a2e07b0c01050487ffc16e20a410e9d9d524167643dd0bbd8269c3a9a0809046482c7415be17cd0f2a8327ac7bb17cd064f50f76180209d333ae82cec2ef608c70ff88279416e21df32e6e82902d3bb0c01054e8274ce3da65ed3e0e9a574baba40dd3c6e858cc13260ad30469874f413ba66050ebe827943be65cdd052082dc48f615cdd8b9d82aecea921f3b0b5d82a9c164e2458bc6ec2a74b7da535d05698234c3a7a5b6904ee50376180216e70ef382cec13761d3b057d8f602cebb0c010e9d8549c194e0a410a8682dc41599535d854e8564c9e9a6b9d04ee575763f4e0c67053382cec197609bb0bbd827ec3d766768b4aec30043ffe0b9f2b4e96fb4c0ba7c5d0b738579c3bce0b3b0b5d826ec3a7617c7057d829043fe208a104e68327c2c0652ccbe2ec2a743ffe09cd064f8580c15a61f7d047e94174cfea0c8704dd87f1ca599505d9ccc87e9ac0bb) (ReplayFast.packedGroup 6 0x72cba16583002a5971f1d0b368cda28597096105b082902b997166339a585d4a99970c6704f39d52aa9970a9d050a8be5413ba58cb85048274c3f4e0c67059d832ec134e09fb0ff38ee443e3a774b8b36829b4ce972791062451d2e3e1a0c8d04d687e8c4aa14b4b932c82772e69720b11a7454d2ee2960834b1a5c590c17b1434b84ee85a54f0115d4b95f88e812da9716810a8c85972ea970a9d38a594f242da60835061a87df4157a09dcb8a5cc2141539514b864e82d4c2ea61e1313045792e2c4a1628b725c27743ec60ab2bb25c3024175e09b70f2b83222f49709632d25c544c2aa56a4bba618ffd29497789904ee5c92e153a17e90ff49cdb413b97c4b8f4585a2c79e16c4b85048aabc69a20cbb045d823ec101227af34c59412c45262d2ea825c2824a34a0c48a025c2824f6665a8b0afa8d344197608bb04bd823ec10121ff13cd18302cab16758b1e57831242df60b3b04639469413c9758b863c9e62aab170a090b32824a4f189798b85049c62cd31709e51eea8e1dae31761f105049d30c3fea0a0f054f85bbc3d3e09b70f2b94694189209c92f3956a2e18020a093f0587ddc19de1ddf0ec782c7cca16567d37059f42c189216fb04fd82cec1976177b0aa38231c134e08bb040487fc416e20a41055891c2c2cca0c0d1a1851c2e13ca730b04e985f1412e63858b985c274c3b8a0ab30af68854afa171d710ef687fc473d2177b059d9d9caca1774c3063c98962f2170c090ead82d6c16161f0b04658572c6e31410b8b0d87cd2fc170c0b058690fcadc170a093aa49882c2ef608fb059d832ec2df61da70624877b43f5a0b1cb105ce5041801420b8400832743da61de505f287abc103e16ef0f6a8d8fc3dd615eb0ef582c2c19160a8b0fed85d6c17b62ac6b7f9c7cbc506a179ebbf9c7f6c53ee0b0b0e978276cd9e55bf38b3c8a18470c61f232f248270ac7e70905065750fce193a1ed321599dbcc18ba0a5d055185a8c106609d70f4f9e4f43ca609db05ed82c2c15161d0b0ef59bbce2cf226ff1c315dbce10020c9d31d9973cc18d20a690b34879a42e2e1df70f8782e747b263e36ae79c31e491e56cf38f6985d4c16a6244f0531913ce14262028bc79c2724189158f38be087f043a0948f38400832743da656733ed89d30c9ae61de505f28207c2dde09ef0f6a88d8c3dd61deb045182c2c15161fdb05ed85d4c16a61eb3189b535ce14125d6d32688795c181a3d371a6883124197609c91098825ec11f608092f39c8a4cd04a15b0a739c290c90497673ae3982822ace70a090ecb87abc3cde0baf349e94ecc9f6674730ff885dec16765c738b7d8201ccb660c48ba39c300414121d7105b8831242df609fb059d832ec2ef608bb04048290414620ab12f2a53ece180234d11fbb832ec11f608090ff8828c416e224812f2a54ece67ba5ac2b1d9c2e94150a0c8518f1828bc3c5e56b32ad9c32ec41ad65b3854e875c43bda1ff1294285dec1676152706538239c2a1a08cd0fbe879d451c20b92ab59c3004117608fb040487fc4b04a74c305b88290415620ccea159c20041812088106408774417a21fd10f84829dc2aee090104db85f3481660ba535e8918c281670c793ee85fcce3b6e5b8334c482d4a9e670a9d0f838319c596e473d16875ecce141a34d1065d822ec11f60bc7063382b9c10127e330ff85b4ce3e463fc9365a5d4ce2b9a2362aa99c3004141216b11e5782904189208a10b7d85f5416761e8d18c75f8ce18020a0930f88f4dc189215290494855c47baa1f1d05208269c2b4e0cc10f608f4c416761f3b1eaa85f542f260c270f5a8cec416ea28f6ac19c28cc2c260952a419d6114141170338400832743bca17e504f787b3c12c615cd286a5df4e18020a09062485bec3df60b3b0f9d859ec3af615b10f4085dc287a70cef0fd78302c2b9a5e54a6e9c30e42f8975d38e88913d2aba70a090f6982a24149259a30ff98202c181616a50ed287e9410ca426339f19204c3eee0cef0eef8277c3b1e17d7058f828cc3fb6083b061d828ec16161f0b064587a2c14d615ab04b587b6c1116179b0f659e54c2b3e6753047d832ec158e0a0d3ba95bd4e15a22c3f06685dd4ee98a5fc504f259d4e18020a09054e820243fe21f31046482834628a3b910520832ec11420bc70633820d42faa089515b45e54e19aa42a13a6185e34baba567d338182c34ff2678530617822c41012177b0fbd823ec19f60b3b0f9d832ec2d7608470f2385d9c3b4e0887054e9d7d488a61d3d0ff48256288a752ed0ef15e14e193a0a9d2b4987e8c16c6165d04de9de4c13b97f93850487d242d920cc930095de4e13a609e536c987dec19f61f3b0b5d8585c110e5d93174782acc164a28f0aec9d3a4c15396d93860082824153a08090ff887cc411920b7133de829043a7608bb059d832ec2e0e71e9174793a4e2a7a0cbd04ac55a4e18020a092389828c43e621f4933de82794a1261ff105b8829043a76173b045d82aec16761f3b065d85aec2e0e1d07055382c9c942550938bbd823ec19f60b3b065d85aec2a0e152706538221c9425471384008327413a608090bbd87dec11f60cfb059d87cec197616bb0a838549c194e16170ed38221c400e09e5250982cc42d0252ed0559827cc9dfa0b250b57876c4119e1d190e829a80c112617bd3ee45284e153a09d30f7c82da410b22fb104ac827742a7a1d3d174782acc13e64efd059282dc43d314813860692f8ae02716e90b405404e5cb21fdab009c20243ef608fb0f9d832ec2ff61da7100387b22cfc70a0904e985b24178a2f19058e52f8ee98a426cb9f1c28243ffe175f046f87d5c10ee0b0f053785fbc15be35990fed820ec18760b0b0f858322c2a561e2b04b58222c2f3651630ee79c0343e621f493bd682794eac60c9f3db19d7343b62446306008274c3ffe5fed0b81877043e420b710f2c85cbc2e0e0887059d85aec168e08e70af382b4c102609f30e8287c943f261e3904de85c62f6c70c010fd38299c167609bb0bbd85c1c3d761ff1052087c842e06)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5efb845699342ddf75f7b066a87614c1f65cfb1b008542cacfa17d70aab82f34132e0c851a7188d8c63455cfbaae99c3ecb5154cfb8f3c82a5c9fb6270f3d4d82c2ca4061d5b06218228ae1f7595b2ae9956cac1f724b1063087f34ec755f7b8f2b971eccef6150b05c29b46acef717d7333d955ec2cc21d850ec582e2cf7b60b0b0645879e43b361fdb0bad8f384152d557b8f548334410960a4b0f258f36416160c8b0f458766c12b61fdb0eed8236c3e463ce11437990eaccf70ce50b728d80417ce1fe7059d832ec2b8e2cb705069f1eef7760a9cae3ddeaece3761565067285b946c020be70bf387f9c102e0c17059d87cec197616bb04dd85dec3af61787045d87a1c3bf64bbb1b885eeee96560b030f5e830d297770a0904258792c16161e8b0ecd87f6c11b61f231e7085d0c152e4f330eac87fc43b721e2930a25c6ee6e22084b0f2582c2c3d161d9b0fed8236c79c20a970f3c87614f7b57abb8a8582e146e22084b0f2582c2c3d161d9b0fed8236c79c20a970f3c911b4141a0cbb1a689796cacb568bb8b509b0ecc47640bb05708795a81774e3b289d85f5c2a160b851b888212c3c960b0b0f458766c3fb608db1e7082a5c3cf23d972cad874ec3d760cbb059d826ec3fce16e705338ef042da60ad32aad90072a2770bcd0aab8f65c181a3f76af1dc290c9d360a32a71dcdc44ec77084b05258792c79b20b0b064587a2c3b3615eb046d9a702c47735990fed82c2c10963710b61dc7b343e5a1e2d127c8795ac8770c9d0f6987a14a076165d0bde87d0c9bb5503b864e87b4c2d3a083d04e182dcc12a54fdb866298d2c2c862806b3edd866c101147db8bc29172af7b755d33d9956f6e10960a4b0f2582c2c19161e8b0ecd874ac11b62c64b6edd60ac11394ddb851987acc12a555db859d8209c3d6945db864e85974a5b608a30f918590c18120c9d0f69859743e86087d0ecc854ac3a560b0b064587f6c3ed60a3304228311414c952db84008756c2eb60b0b06458742c3a561d9905cc8546447f144db862187da475a158db845187c8c18863460b86dc7c7417da17ed206dd596c18917f5b84f687c74134e1da7059d832ec17ce09e73dadc2b4caab616d2b5adc2b4c92b616d2b9adc32ec3b4e1fe7109b50d6e11f609e70ff882b4c3b6208130b265556e153a09d304c98564cdc95595b845d8f65c88d9495b854e8274c15c608e320adc27743d260ab2af2dcde9440b24ccaa72dc226419324a4aab2dceb9c13a5665b8b738779c167609bb0e9d85bec15f66768a92dd59f46c01625b8f5d8e46413b97c5b846590a6c16160843168b5d16e13a609fb0efd832ec13762391060b9518a90b72d411fe49aa6aa0b71d370f178d6c42a5d7f9ba8cd82022bf37150b1b0082c7c17ce1fe7060b959f416760cbb04dd85dec11761dfb04049466c14627032aecdc20041812087105e49bd4aab370b211b575966e3af26f1aa2cdc5bec13f60b3b065d85c1c2dce6e9aa8cdd65e41411619b85048f2bc19620c48af4dc7c1cdd370c6733fa53a6e3c9624c50f4587d0c11b61f22bd4dcb5047f92270eb54dc2004193a0a690b348badac5370c0d1e9b50a6e193a08cb056582c2c19161d5b0bcd889bac93708010b688334417821790b44dc2834c411489b840083024154a0925064487b8413c20cd0b78dc289412094f1b845d8f65aee37096304a955c6e11f60bc737e551c6e141209d304fd8769c3fce0c4917f482c72c6371e6d062450c6e18f24d1abe8dc2774ba370895061a5b46e141a45caa68dc3274153a4c1b0bf985b942a163601232487ddc17ce1fe72b3e85a742bba0b3b065d876dc2ef61707045d8319cb7a2080904ee9f184d3123dc9122082d4c3cb245d10481826da98377e6b220d87ddcb7a24b6aa20dc327410a6616b280d9b5ac6b327feaa80dc3274b7d61fa53ff5d19243cf21e3718028597468c21f230ead82c2ceed55beb8b0a82824193a46eb23249574ca01a080b1acc87fc43fb6083b061d82c2c3e160c8b0b8d82a6c12d60c9b0bcd9ecc42cba1fa337d88d88418921d710e9b9cac43b6d46eb864e879e43c6e30050b2e8d184eed60b0b053585c6c15361d5b066d8b50474c21f231b08820ec101616a50ed287c2cf66215ab04b585d8c805633f7046c832e2eed71e6b044d8266cdf621db506069f72ca3e14b6b860596624904a46490f3c878dc198676cab6b5c32743fb6083b061d82c2c3e160c8b0f75825ac2f361ed537d885972c2d709b705069c0aafcd70c9d0b4e85774b4560c0d3335559ae3a221734b335d64aca8560cbb045d823ec3e0e0c6704f392cac136e706b060585a943f4a35990fbb820ec77820ad30f858204c12d64870b835d4aacfb5615150f6996cac2e361f1b058587c2c15d6089b0ecd87f6c13d60b5b0f6a87c8c4682286f2b688ed02fb57472b0f3c878dc5dc20c4304518756c16b6175b058587c2c19160beb048d87c6c2bd61ddb051a91aac3eee23910fd185454191946ab85a98f724932269890f6a856442ca952ab84218785411461d5b05ad85d6c16161f0b064582fac2c3615eb0f6a8744410121ff10f9a90ad4135a1635044e85654134e1db7059d85beca751472bb3fa9f7443eed5b2bade891d2c3eed4b2b860082a7411761f0705e38319c13ba2f950481820d42eaa0cfd0520827042cb1592b9ecb9a4ae117624a9065d827ec3fce682b1dc85f8ae3a960b4b0ba582c2c19160a8b0ecd85d6c3bd676b4ad15c57d43fea09b705709c0ac3eee0c0b2a15832ec178e5bd12a659732aa85709fb0ed387f9c7722582b8f8e9a0ae1412774b04e95c0ae15c245caa815c31242ae20a40a015c327414fa4870afe5c5d5414816fcbb965820243fe20cb12a9959f2e141209d304fd8769c3fce3b910f8e821b418da674aa1e5dcb2c8b957dcb8f6987ffc3c9a0a4d0bb987bb2ab971e130bca879328b970a0916b28de94999608090ff8832ec13f61da71dc887c74dd9708c90a9483122ed971ed30ae98590c47861d22bd65c755416aa6acb84ee85a541481) (ReplayFast.packedGroup 6 0x84f065d8ac947bb21da706258792c79b2089d0f8587a2c135a1e3b046d9dd5e3f66172305ee8d1828eaf178505069b55c151e7266a5abc2e1c2f0e0b3b0f9d8269c3df617e736ed5b55e153a09d32dc38560c3b06095d05709c55c2e0671172ad35c55e9cae16d1056882244dcad7e578b8193f1cedcd6e578b819cf9a9caf0c9d04258312c3c960b0b0f8587a2c3a1608cb05958766c155608db0b2183314e12e17d91e6c85c8c17b21fdd1a3085562b0af0a9d0f698274caece0add04c18560c3b060b8306598257412661e0d0bc2824fc19fe72e7057085c0c2fbe4fc7059f9db9c9fce084b0f2582c2c3d161d0b0465858ac16561fab05f58766c3fb608db051a8d66414661e3f0fbf82dfc2afe1e7f32d387de43af271173c8b9945cf42e70970fef85cfca92e58670b6189c3ce92f0ad90b915525e2ab26717051f82afc18fe1ebf0bdf856fae12f080106008302412221611064485a0413921dc118ca82902ce2f0c01050487cfc117e0cbf041f85afc137e42170ee0829043a763195059d874a4134e1f1cb28bd099cf82e7e16bc8bc32743e4608a30fa188812e22f0c951f82830d4822f7a0d067d5f85ecbce421704df85afc197e1f3f0b9f87f7cf42f25cf0f8882eec2f760b3b0f9d87dec90654217a60b876faf82f0c090f488eb24b0cd4c17860082d3c2ab223c5051f831fc10fe0bbf0b3f830fc2c7e08990bbc82904148e16bb055d53f9e2da20ad1060882244e7ce0c9534f3830d4793245a6b9f3c3004cbce4ba704e49f79e632a0a410aaa820d42dea27e90ae35979e18021dc13cf3c29048c8a3194b4f3cfc14192a1f7b152887ad2c3cf0c3b051d8322c3d16088b0f659099aedcf09791be78aabc2da6568722d387f8c19761f66b973d639c6b321fdb061d828ec16160c8b0f458212c11161ecb2273c5b4484ce0ad0ac73d6f6c2da20ad120738f01489b645daa073c5e6c10b60c8b0f4582b2c2d164266abb3c2824193a1ed304e99e99c2c8a1e450ffb878342f0a0ae137e39119c1976084f0ed38ac947bb21f1d04258792c16da0b0b0f4587f6c127608db1acc828cc79c21e250b6182bcc2e461dbd11025e99ee4ce0a0d2c659c52cad4d72678f0685e1415c23d24a133c2004181209110b088899298cf0b3b065d874ece5966fc6a233c2b843cf24facac33c7b4c564a084b0b2582c2c15161fdb04758aac2bf4f0801060485e6c10b60c8b0f4582b2c2d160c8935d3c90842d014ba78b088ea92e74f1fff058785fbc57b20cad064f5769e2da20ad10488858444cc955a7a7e39969e904e45a78504827ec3b4e089d0f8e859b418922aaf0a9485b4c3fe21fe30fbd87cec2ecd56a7bce39ef1acd4f0c01054e823ec160e1f0706338279cbd361ff104ee85b4c3cf216bd0b2c9d29e3e421e98aa53cf65c181a692aa253c7ffcae4e086905fb82c3c111e1e8f0ec787ff4141e1e0d0f9682b843b0a5126ab93c7ffcc24e5d271fc78af64171e15df057782b7c17be159f0ec29249aba4f1fff0607856bc2fde0c1f048f82c7c3ffa1d850b779249e3c1a0ae12893dd09cf78d61278fff9789cb84e17eeaf13c7ffc7f1e2bd9056f9589e3e5a159eb313c7b4c3ffa3f8f0f8f8766c2f360b0b06458276c187631370aa95709e163e1ffd34235309e19ca74278b728d80417ce1fe73c13c2cec197615c73a235209e19761f6704f398f1ac04f0a0904fd8769ca596089cb7e3c2f1c99954fc78fd687c54113a0c351e4c8769af78f1e0d2c65950acd2560cbb29e3c2f1cee8d63c78ff185b4a878f09d30f058282c15656dc78ada9971c104e3d691b005971e113a31110ada5e71ed2565446ace3c7b4c3ab6175b05858322c3fb61ddb2c195fb1e18121ed3051987f6c14760b0b0f458212c3d963c850b685ab1e2b0a7f9aa563c2a743f5a1f150bea8be543caa09dd0e86874f42b1974c78ead82d6c2eb61f5b058587c2c19160a8b0465859ac3bb608eb33a48254abe8f0a9d2a239e094ee8f0c01054e830d4106a0895064a9ad1ebf9609dca5a3c2824117624a9065d85fb413f640473e2c831229a8f0a093965822ec49520cbb05f685fb4df0d6947865d822eca88d714784658a1dc161633b6a0a3cf65c11760cbb0606950aa9c8f72cb0f06822ec1976542aa323c756c77d17a47858f87ff4d48f7bdb2afd5291e3d0a1ffd21055491e46c608a2b123c28349f0e54473fc39b11e19764c4785e39d11ef8f62cb6aa23d211c180164478f4982772888f1e432b355e11e148615ad059a5a11e3e5a16eea423c55842ec20a40a823c790c2e456047865d9656a808f279904e95fe1e3b4e236923c35be1e13f640daa7c3c22ec49520cbb05f691e1eacb634d0bdc3c5ea4b70f3f4521e55ae1e16760cbb0b7d823ecfd0d63878ac887b0c18e97d8784008302415a216d10f088544444c9658786048b084422216d0acc3c558c3f65698797cc8d802930f3f910b8e5c61e18024e5b054e5861e10864e72a0c3c226414817e87859699f6abd0f0a0904e9859143c8a09e4ab43c57a42d8a4004a343c20042cf256071bb09b21ca40e40870eea85754122a5c878b1085a02d90f0c651acc87f6c14760b0b0f458212c3dd61ecb0b68857542a221e1116485021e9a0e2be9046582b2c16160c8b0f758756c2f3676b4bd83c31946b321fdb061d82c2c1916084b04458dd8415a15d078b738299cebf54d07bb1d82b42ea0f45072a83dab343f066100a283ccfc4fc0d79078f75857ac6c7e0b0b06458766c3fb6175b14375f81e10021dd50aea82c544d317607845694032ac0f6101052187b4c11167fed157f8322c3e867860a903c32743da61eeb0af58d8fc16160c8b0ecd87f6c2eb6440784518210c1486239eb403d574c809548078eca88902e00f1d950b2e5401e10020c090fff82c042e021f010b7087b8413c215e104448745c3e2e0b97062b82d5c3eae0ad70aeb828043c020909063c997eaebf73bc13dad557eeaba67e0ab2fdc26642f5268bb38fd83194a0263598b8fdd33ecddf61ecd2f7d87cb43cad))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc72fa354c7ef23e09df06058f7e43ab608db058587a2c11961e4b15f49769af23f511f0b8f87f5c11ee17a9330f5447e9c3e16a915f4898e415966e1f9f788fe3a9c3f2b251eec8fe3c5361661fb90f8ac947bb229b11fc785bf4e83d721f8b548afa44c720acb0b7e8322c2f363f8f3a0fc2d7cae4d541f850487b4c13a608530a859b4dc829e1f850b2287914172e1f97045b87fdc2b5e1daf0ab7875bc3ede08ef0f0685ea42f0a6b4f057085c0c88ce6fc70427832ec3b4e089d0f8e826b416da506f3db787a44152248ef063282a942d522be90aa8898e441c208cb066582b2c3d961641058587c2c19161e8b3846832ac3ab6153b0bcd828ec102644ef0b9182bcc469144ef864e8d1842e721fdd17fb523be18122b253b6b92e9c754a084b062587a9416161f0b04658572cb69e0c88bdb7c3274d2de08d104258312c3c9629b1058587c2c3d1608cb0ecd87f6c155608db15f48d664e35e5766b4b7c32742c220911131c909bc18ca15a515f48232c16160cab0b2d8756c2c76412f05de8280c3fba0c430aec854e42e45426f840083024564a76d7042583294161609ed0e858232c1796086f0b408c43c1911506f840083024f55e084b06258792c53620b0b0f8587a2c11960bcb0ecd87f6c127615cb05558236c57d26f4f1acc996bc2c2209113fa79b43acb5f0801064e9fabcda1e1fc110879c6be2c8620810b9187f7468c17eaf840087b4c2c82154138468820410263d1105195eabe10020c9d37679c2bc2b4a2be90ea882d4411960b0b06558596c3ab6163b209787f04177a6d0f0501855047c0170af8400830243da67fcf05858272c19561d5b0b1d908bc19a2161104889b43c2f821fc12097832242c4a16290be5820ac3e160a8b05cd820ec1756359914408e2042d720a33066c85b64b30e3460a097c32743da60ccb056587b2c3e160c8b0f45856ac2f360a3b14408d6641466164306629dd5a845f08010f698254415226f4f36878332c3d9616410aa087c2c3d16708d1040854ec1476081319885ff3e10020c090e858232c17961fdb049d8d664e39e09510f4882a44de9e0c8936878772c118a16410aa082a2ce11a16ab0409827642fb21d390b9c82bcc6ad171cf84008302419a2161104889fd3c2d016ecf840083024600a33e115f49b33c16160bcb0fed8f38416b6175b0f858322c2b960b8b24675b33e10020c090ec58272c3ab63ce1041d87c2c2f9648cfb7a7833442c2209110b309fd3e191217c12f255bd3e181209510f4882a4419126d0f046296d3e2a620b48b5a7d583cc96e17a50fd29953c10961e4b058587a2c3b3608db1e0292adaca9f16d105689769c81ce61e705858f0143ab6614fb6078228a829f0a9d232785b743dba0bd70bbb878342f5259d6a327c2834849d7a4f8ad585eac3e161e8b0bf58746c146a6348a127c2004193a0a9d0f698274c127e0cff2cdb8337415ba1f0304c18560c3b060b83056b87b5c12ee096f060f87b7c12ba09330bd485e14981e16a13e478212c18960a4b0f2582c2c3e160c8b0f458742c11961d9b0fed82aac3cb608db15b28d6642e064fc732d39c45cba1e590f0ee09c25c956e0b4f368792ddc2a82208105198843c2d860bbd0b918310c14057c8f840083274ac1e170327e39969ce22e590f05a792ddcaa1e5d0f0ee09b43c2c221541066882a942b4a2be904658332c15960b0b0f858322c195615ab0bcd85f6472020c4305de85972ba1f79e706005b43e100216811ea285982aa1f33e119d08afa4e12e0cd0ac87c30043cf25f770520822643cb21707044382cec2d7616fb067d9ab1aac1f2b650e858222c2d160b0b064587a2c3ab60c3b042d8d664780a61013607d0adc3da54c0f85049a5dcc01e72cb2207c74ec11760b3b065d8269c13f62520a807ca4843e39600f8bef82cfcdfee17032ad35bfde3ef265f735fb85b4415a20c1134f385c0c96ed6bf78f698319457d208cb056587b2c16160c8b0f458756c2f360a3b395b597de2dfa4fc7388b9c7dcc96e17a527f35c7de10020c013cdb93f9c154a17a515f48332c159616cb0f858322c1516158b0f15856ac12d61edb0445821ac3e56081b0ebc828d43c7e1f7f05bf855fc3cfe5b7705a7879e4beee0a410ee085a042c227e16afbbc74ec632a0b3b1f978e5542e0e16d30afc82562b6ef4b7731bb822ba96ef0c01044891914fbcd63778400823442c2216810e8c93d24412228810e90878141986167104495a5de10961e4b058587a2c3a1608cb0fd582fac3b361fdb046d828d46b321e3f255b85bf415c279b70bef93f1c167e65a70fbc9c45cf42e1d79384b87f7c2e7e1f3f065f85afc137e1dbf0fdf90edc2ef2163f053f825fc3afe177f047f82bfc2dfe1eff04ff857fc3bfe0bff0bff854fc10461d3ea1dbc211c188e0a47059d832ec2d76177b04fd82aecff3579b785709f95ab36f0c01054e94adc3fca08150b2b87adc2f52542b065d82f1c15c217d4ab5bc589c3c4e0b3b0f9d8269c2fce2136a55bde45cd96d72b7a15b8228aa56f17a9393393f5a856f791711a45f2de2b721e650bdc5b2de3da6084b1e6c82c2c4ad164b7864e978dc18ca2be904658332c15961ecb14d282c2c3e160c8b0f45854ac3ab6155b044585e6c14763c051d829c32411461f23051e8a1bc10fa429b04e15b4de141209d3055685ab42eae1fb70e8782fbc12be1d5f0f0685e142a3a09a726338769abc6f17a9271b5b8de18ce5f46a71bd88dcd06e16e10f8b82e5c18ae0ad70aeb9401c9c8e16fd3de3588de18020a0904208310410620c310ec4825dc2eee1e0d0bc28b59417e16837860082824cfae17810fc085e243dae0bd70f0693f5e2f0a0ae12bebdcd6cdf8d67d7860082a749bae1fe5040a876bc2c3e1d1f0f06950acfbaf0cbb05e39b75e2e060bd4a6ebc2a7413a676d70f6e87ccc3c1a59d78bc289abc2dce09e7059d832ec3a761da73965822742cda2aaebb6bc2824193a09d32c2b85acc101647570b22879143fee1d6f0f0685e142c860cc505709119cdf8e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc270edc826e41122172106688290418220c950f5a6d3063fe2bd4104046530771820cbb047db13063fe208095ea0b6303718360276c60dd4cc3f3d98c185048228d9682177b0fbd823ec16761f3b065d85bec170e084706138769dee82089d0f8e859b418920b290e94876e3ee830c010ab285d943b7209b90b90829042ef208af064a87ad4523217cf04b1a050396831ff10404af5043f3e15cd49a0da62416a609db0585a0d063b361fdb36076f50618020b7129d4829042df60c9506609576bea8309ed27016d506141209fb0fc394ea43b72298b0f149cda3f28374273ded6e5063b361fdb143766506141209d30ec2a7804155a16ad04a7874743cf2c240f0a0c258d028274c72ce3605063da61f2304518590c18867b3d2a9e823cc7892771afb20c32ed3881b641aed39879c81ce42670585984043ab66c0efd20c78e59f01ba418f06a0903b4830cbb4d20c769c3fce3601109b7290618120ad1161082a4419125fa712108fe3c7b51c241b6238769b0483692b4e20af1061976dc4185e39b8db38831fe761c07b10618020a9d0ae385f1c3f8e0b3b0b5d826ec3a761fa7067d8321c14821ff10f909e0943cb1e841860082a74106a0c350aaa82554112a9041b12d82903c08339190f5d68106f78e692b1b0082f9c3fce0b3b065d8571c18ce7746e7c0c5d651f030c01054e94c7c2d42709f7700a0e043fca08150b2b87adc3b5e0bef0b0f8747c3c1a17a979c0c5f542b8e0bc7059d832ec17cec3819b00950ab0703e1010605b2805b4022be90bd4a36035b0316fb3c13827eb1b03080106008302414129501470085e0417c217e1040885e243f121ed705eb87835850230052c6d8756c16b60b0b0f8582aaded020cd10b08824447b520c890fe085894421e16b3287f7da0610020c09064e82a743d220a9104a883224da1e08c50aa0825042fb2790b0bc18310c135a165d36e38ee44137a089525a570a0610020c090f69877f47f1e1d9b05cd85e6c10b60b0b0f858322c3d1609cb065582dac2c7617cb0ad58546c2b36153b0ff5830ec2d160a35341fa6c043d220a9104a883224da1e08c50aa082504fc9217d9104082d243a7217390bc1828cc135a0a6504da8294c184e0af30f9d82db42b4e1d1ccd80c200418120cd138e78584412220b6d0b40832243f821625045c85ae451020cd90b6c85d0c70523a0f0f7a8594cad6e1fb304d68d0432a030c010504820c418621d8905c4825dc2eee1df10f068761411f628211e4a832ec14da0a1d20237840616be1fd7047b82e3c2bbe0aef05ef9dc7b3c03692b3d8f7b80656ca168b1eb28df831c030c0b345f833942dca090b0b05b2805b402f20104018ce8456c9da0184258a6c416161d9b1fc77280615966e1f19f07c806141a08010604832743f8657bf3c7f94bfc19a208910f4882a4419126d0f0462859042a8209412dff8c014b1b61d5b05ad8a84cf2160b0b0f85824e43a72173904d68296c1556396910408310c6ad2165d3699826f418261e7d05b6826543a3a09a7059d8589c3ace489eadffc30043da616fd0efe8fe3c3b360b9b0bcd82c2c3e160c8b04e5832ac16d6153b061d82d24410209d904d68e0a414661d3905328294c15e60b6d0e8e8269c3b4e0b3b065d874ec178e0a41397fc5554106952ff840083024182209510b0882444da1e0c890ee087f042c4a70febc7fc274c3fee1d0f0ac794562e1ff517f287fc7f0c600a33a11b299636c19b216d90fac8756c16b60b0b0f8582f2c1356210f062d878ece39e16b905b68d1842bba08630fd9824f4135a0a150e8e8569c3e760c2704b388032a2ff0c010f6985bf43dfa1dfd1fc78ee141736179b042d82c2c3e160c8b0f4582dac2c7617cb0ad5830ec2d1671cf144085ae411720b6d05198208c19b20a650b2987ecc135a1d1d04d38769c16760cbb0e9d823ec178e64deabdfc200418125ebf04a88584412226d0f064487f042c4a49bf0f7e877f47f1e3b8505cd82c2c3e160b6b0ad5822e419b258bea4dfcc0146ca658db066c87d6c15165cbeaf5fc200418120cd10f4882a4419126d0f046285504d97e30052c6d87d6c54260a8b0e9c972fe11d658beb65fcfe3c3b360b0b065582dacfc921d392c5fcedf414c968bf854e8274c91be16fd04018fe3c3b360b9b0bcd8216c16161f0b064587a2c109609cb05b585f2c2b560acb061d85a2cb1be0a0d309f9ff7c15ba15830ec1832cca3be1d85066882a4496ee16413687584fe18120a9d0f698274c3dba1f3328ef833443d226f4f0644826b4175a1d49044e828cc134e1da70f1282cec19760a650e9d85bec11f60a8506429ab1c199d683f840098e1c2b220821066885844da1d7fdf860082a74d7be09690ab487fdca8561d85065d87c1c2cb16bdf840083024a3be0cd10f4882a4419126d0f046282504169209ad044e8269c3b4e0b3b065d874ec3f4e53c6a8efc200418020c09213385844122271cf0b408322416da1dc10fe0858943e3a08b904d38769c19b20b3b065d829943a7608fb05e385c14c9bf0a41040487b04186958df850493d7c13a548df98028ce8467c229b115b29636c3ab60b0b3eaf53d7e155a16ad0e878257c3abe0b1d0f069ad7e134e1da7059d832ec3a761fa7398f5f57e10020c09054e8274c3f860bcb04d58296c3fb63ce105ad87c2c2b960aab062d878ecb73e0c11213385844122271cf0b408322416da1dc10fe0827242c4a210f1b2985ae4141a16b30b21833143eb217431a3087c742bba086304d38569c3f66093d059d87cec135a0a150fdd8589c12ce16510f7a8760c168665c6adcfc200418120c9d054e87b4c13a61fc30668822443d220a91050683224da1e0a490462859042a8209411509882042fb20b49049c85ce43a720a330bc18310c135a6d330eb985dcc2cba089d05b6826f43cfa09a70ad38265416761f3b0b138759c2f760c270f88826d43b06489f8be1827d2e13f1f030b6b879dc191e156f050f8797c2dbe771f8bd487834d2561d853d8fdd09cb63f542b2c65832ece63f) (ReplayFast.packedGroup 6 0x3d491a0261a46193a1d0b0b4582c2c3d161d5b04ed8216c16a617531e7b820f47711929185b68c53bc5230c9d0b4e8f72466e18291866298d2bf9231fe90b7187fe3b9230bed05e1827d3d9231df53c83b3c439923170305c282b4be9230ca1041a6d24613da31af4b88652463f4e09dcf248c27b43caa08cce248c5cb4a6958491b8a59dd1bf1230b8527d66e24612520c48ec48c7eb43a5a1f150ec68fb24772188918ecd85e6c16160c8b0ea582b2c4791a0918504822747a6e500eff88c22ec3e0e0c6711178ef04e30e1e58e788c77d4172a15d4fb88c200417b217410aec65c462c5a3520f388c77d5ad421df515f761c4618020a9d0ab48b7a3b6230c090f6982d14da6a0c2505128322414660bad1d4c64c4618121513141a8209413b63fe5369a82c2c16321d19046283314528a60ecfa88c5614f7b6360105f38305c167609bb0bbd877ecd58db9118631833145cd199118487857bd522394a135f2724463ffe74c30ae68243c2bde0bb70eab82e7c3f3e1d9f062f821bc2f52ae113965a52835c2308bb065d87f9c6c024b46db08c77ec7a6e09bb060b8d8034c231fff2803b7045d42274c30ae682834173dea118fffb5a8413b60bdb058582a2c3a161deb61088303410edc211860687ffc101a6ef3064f770463ffeac11511082e7b582308010604832751bc216a15ff082f443fa209012dc19fccc3b6e09db05ed8afbcea666989058582a2c3e460aeb044d8766c3fb61deb0f268e7e43f7a0a54dff0e7f8415c274c2cff0c30243da6d6a14b509c51c13b615db0eed82f6c57de2b356fb08afa416161f0b064582a2c3a16178b067587c6c2d360a4b0fb585d6c3bd60ad10b688228cdde6d3c10b04820a44cca0a6505d98abe31bc3d5e14af0a8884176dd5e1d1108755b2bc308010604aeb84566a29b11bf08cf855d42d6a13f999d30c2b9a17cd0487857bc3f3e1d9f062f821bc2f52fae17d208afa4cb0e30050e889180c3c8658db05e087a4416b61681064487c2c3a821dad20857eb862af2bf60dd70e6b85444215eecd70eab854442090ed570ef38565c215cd0f3c8793b65c3d6a104ed8776c16160c8b0ecd87f6c2eb6614ede70c5ea569c1dce185048274c13f61da7109082ab42d5a151cda70e63842e6e086f0ae69491ce28e618719ee8afa53a4217aecc70f8885e1c1e8e18600830d4106a0c953c047c387fec217b70ecf85734a48e33dd30c3a2984113dff61f4b0b9d837ec31d857ca077d86193a1ed304ed8776c16160c8b0ecd87f6c2eb644070f9179d873882692b065d823ed294274c36b508776c1916175b0f9185d0d72c293610ec29a91b26c315650bb2833941216160b1b0085f9c182e1f3b04dd85e1c3bf60c010504820243fe2298b39b482904139215290b208e07372c3164f0f1b8cf743c9de9618b3b87e7c2b9a524719ee85a7cc30e8a60c8b0c3004153a0c353d65820d302c386616f3087e1514c1de61c730be90514c2084f0f3cad9831cc38a610abcad986141209d30b22879143b0a23513a236198714c21f856f506e9862faa089504ee855f5ea81aa61b56387e4cc5858a61863ca318415ca16e50fb2879e42af258df4f0082d3c15ae16770447825bc183e1edf60306318613a6e2a10459825bc3dbeb8610b8285ea414123b7d4cd06e1875f420ae50b7287d943cf215792c6fa7804169e0ad70b3b8223c183ec0619bf08a6c467c22be915928f3c4a83efa40d7d0c274dc5421f03045982b5c2cee088f060f85ea43b0adba0c3d0cdf84536233e1775076e879b4217f30605831946b3215df42d087f6c1876170305858322da3421d4b0445832ecc04e1f9f1e7887734ba95cda1dcd0a168410a61e517d20bb704169e2be96850b12830b4315df1b679507b73430a096750a66862bbe150b0b81b2687a3420cbb04fd8769c4a41d1a18600822ec3e0e0bc70f2c820d4186a0ca1361a77a86105a714747507ba8679e2ca40d750c20b5ad41cea1f6e0a3a865412f6a18416a9a85ad4317534b50c318c2cc64824d350c276c3bb6f2a105858322c12621e310e858292c4cca3cf105687ca8613b62fc905858742c79e1e2a185048274de9420aad0b56ab284b1be1d1d0672b090359431ee50472b09042a39f4a1ca50823955b022120ca50ed8841539e4a18bd4876143fe1c4a1854e8274d32821e790ec28260c2b061d8305c1822cc3fe232814d6074286153a09d34ca0879e43b0a158305c1822cc16ba1d337590874ec2e7608bb059d87cec1976177b04d385e1c19ce09fb0404af7042aca96c0cd90c2d3d3281eb21854e8274d328209830ac18760c17069ac0c990c7fdc3a1e0a8f0ac782bdd38821d850f3c8fabb3a430a9d4710875bc11de084f0ec2879e5fc421ff10404bc4843a761ebb059d826ec2e0e15c7053391cf413ba0b032e8d7c487a242a22104377448618020b710b17829041562e1410b677f8862ef60cfb059d85aec3a761fa70be397d1b1c43c6210eafa97036c439c415020832ec12060b03187471886153a09d352e08768c17461f4f0ec2879e5f04292210ff8a8885e8420c5ec910e3085c4430c5f5110dd4cc2b9a934104517f086ab360c00de10c28243df60c270624ab0862cda174904da630872842f4218bbd82cec194ef540ca10c2024a7521efb0f9d82a9dea81f8218e9d85cec16761f3b0bbd8269c3af61787055387fc57b8215650557bd5043da60c5f3a99857342a2628350f918228c13b615db0eed8afbc2e860b0b0f858322c5316178b0f3587f6c19d61f1b052585dc4415a09c904798efc5a7830c09064e83224c9360a112600830f42e29bdc1850487c742a523194f6e0c232c15961ecb05858322c3d161d5b0bcd828ecc29da5c1854e8274c57d2994104c18560c3b060b83045982d743a660b4f0ec2879e535821d3b0b9d822ec16761f3b065d85dec2f0e0ce704fd87fc4101296c10ab287494632996c18504876e453161e2939b482e4c3caa09ed2e6e66b07318208db0f458792d298215656260830042ef61f7b059d87cec170e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8f15278c774417a217d10fe8a8f4371e3e0f16c78d632d38820cbb047d8241c3e0e09e70404abec4c5366ac6f078da01d01e21e791338603c618163a9effb8c57d54aa20cbb045d823ec120e1f0705e38319c13ce167963b865dc7ea8291610abe988238ee31ff575e8b6dc4186ea370edb8f2dc546e20ab73965826db96e3ea516de8a8dc3e6e36cf3369a8589475a99371849287db42c51a371e53883194154a15a50bd28afa4da6a08cb056587b2c16160c8b0f458756c2f360a3b1974bf9c562e2f2711ecb876153c02159f5b08987c4d58eadb104e76c5c618020a9d0bc2afec43fca081540b8db75c3dddfe718b07a8244134e15a7059d87cec17ce16176b389c99c171dd6718f698274c2ea60b531e7b828cc3ae62f8f055987bdc14da09c5133b729c63b0ad2717938c7bbc15c2ea50e938e81c4191e160f5b08b71c4e4ce0b8f0642857dbb8e372677638671c62e22bbb0f638c2e3c18160ae1040487fc42bee93210412b21c43dee0b4505329b4d416d6175305a982c2c3b363976e438c28243ef208b10624875c4121ee071985ba4c4340e3ffb1054f9cb2d3c01ffb1fdd8afec76c223d9704049ab1d5f630c01054e97a6c12f23bc1335382b4c3cba08fd0b2c85b041431fbb19ecba6ec37763166d0ae287b233763680745d8a35453c023342c5d8e35443cf20c0b4928a7804c53661f13563aa4442a5e09cf6748a76c6104aedb185a29b4d35b636cf34c88736c6193a1ed3055185a8c3d4609a30fe9820cc2aee098f0a8f876743ba617d30b3cab2c42e0a17a50fd2b06c42bea1ff50f4f9391d3c01c1b1d558b00c43ca61ddf054e8274dc5623d970e9d822ec3d760b3b065d826ec195e16e70ff38299c3e0a3bc10fe785b4daca20ad2d558c5a85c5621ddf0f298276c16161d0b5c5878ac6c5360c0d4e20b8944197608fb356387f3c3e0a0caed658f44c42d421d855c588742c161609db0ea98777d0fa298b1368d87a7b7163376149e887a7b31630c0905308dd842b421fa10e8585c2c111638630ec282c2c3e160c8b0ea98212c1436171b054d878ac12d6151b064d8566c15961feb0eef8afa54a620a357e98b64c419a2cb310aa4859241119cb318fff85eb42e1a16d53d9898e1c1462174f0404879e4ec0dfd31860487ffc181a9c412c65987c419763bc1042f90d6c3dda1fc9051498fcb4a631d110668b64c42c6a16152223764c62b22174f0b8c879e4a01a1ff10657876c4af61d1318ec2b9f456062ae3115f48232c15960b0b064587bac1116d430d718c200518621d0b0b8582c2c3e16084b0f758276c2dd60c9b0acd85b4415a21dd50aea8754c3e8216210eefa48c413223aa4c918c30243ffe16550606a7105c4a258cb065d8f65c7782435b061487bb3186388310645857ada8631dd50aea820043a2a16810fca8217c181abd911ecb987c3d06308010b68b834415a188318525bc0c6159644e6d818c7a7c15c2dfd15fe88754d806309db0eed82c2d62a1bfd1b68d8777bbfa30c6505528569457d26d3504658754c16161ddf23239053bcfa315f50ffab03443d3d87d18afa87fd4b70e1e9eede8d7d1c136d9bd18bfbb2f43d7a317f704d7b2f46be8e0baec5e8c5c7c171e159f2a23b8a8327a30c0d4a5078f463c1a94a0d1e8c24043c121d09218d7f746b1e60800dee8e76441939ddd18400878843e31edd19acc8d12582a1cdd18e8585a2c16161e8b0f758756c10b676b4d2e8c78342c1dc5d18f699581d63a20b0b04258756cfb0e08a30f659f16c14862188d8e8c232c3fb69150c8e8c28342c1de1d18b458abfcaa0e8390c0e8cafa411960acb0f6582c2c19161e8b0ead85e6c147639eedb68c5ca41891d6d18bad8236c19161e8b05a58792d15a1fad1dca087c8b75a316e70af382cec2d76aad18fd38221de7218ad1867882bc4100216d1056882d0442d1a2d1fe68b0b46197608bb48687f346158e1da71dc887c74141209d323c38d3443be62826da68c200418121ff520438aec4ec767e2b12bc85b442c1224210b24ab644b9620c210b4085e44cfda170ac868d511c988de0d18fa09721b41a3dc910fc970346b196b8512b537fd4657d27d86dfa8e954419760bc70633add449656b8510b4a830d36ea30c01045d87c1c178e0c673e3d8290570a2f4910b2c76d4618120c890508890843ea20bf50bc87cd4610021d9b0bcd8216d11220b0b064587a2c10961d4b056585a2c19e2b5510b4073546968e5b1ec6a8c7fd4be8e159edaa8c30241762e9510644795462dd21ef8d2a8c282413f61da7386d7e546808e17ed318d7654618ce09e71e107a54610020c090b24858c442d21f50d8a8c322c14965da6c8a8c7b4cfb0e5e3b1e6c7054610020c0904258752c2da20ad10578833c42c920b41061082f2441c1d6518b71a594619c6415af328c756c11b60b0b0f458792cbb4dba5185fa8564453620ad0f528c3004153a1fe5040a85f543dddb251861abd14410699251ca508593bc4a31ebb1a928d11384a32625062c60946186a08357628827043d7a6b46f628c3005a8a20a59065082903e8a30c016c2882a73a8a30a9d5c28830d4106a0a590b4abe14619fa09dcdc28de0941539d85184aa90d2b30a30c01054eb1244e29609550aaa9ab2c1869d051b3e5832ec1176571ad028c5765ee2209e8c028cda3c7811ff91860082a743fd217e948207be4614121ff12ae9ae2431f230a9904ee7de461176b7918f838319de7219791854e8274c15a616d3053982accc88e0a9d0f2e85af43d320c58e5c8c5aec102d8b91a1e382793e7231e5938c382563a723178505f864e4617e2da41047d68e46180274a70ff860e463d1608c312026f646881e0a08eec8c9abc17bd9d918aea9f81ce00dad918400832743bea790776489d41c900e15d4f2c8c22b42fada591845687ddb8b2308010604832743ba20bd10fe8874243eee1e2d0edbb9c459d2209db0aed82c2c3e16089b04cd8766c3e3655cb3ee5859742daa34e8e748c7b4c2ea60b5328a58318c89e59691c348832742d16) (ReplayFast.packedGroup 6 0xfe217250820242d62ec41061a92bc5c082b850dc54eea246ec2ea88cc54c335c13ae5006d454d25241411c8a985fc820bb1153b0a906007c2a62ff20a18d854c30d413820958c854c302414120c9d0624ab8a4139215290b20832243a3a174504d687be42d1a1e350f1e85c532e531d3b1808af7034e530a0904f38779c555e0cbb04dd8769c15f635ced594c2a743a761ebb2fe482cec137615c705339c52c186a0835044a87df413b9dd298bbd833edda530b3b0b5d87e9c2f8e8490fa94c300414820c950bea8571c2f8e0b3b0b5d85bec19f66602ec94c7fc592520cfb0f8aad8a392530a9d0ff885dec19f60b3b0b5d874ec2a4e0ca70be3a45842a1a17d5056682cf4656dae298600828243a7616fb28156d8a6f41a17d4eb14c74ec2df61fa75c28bce44110e16bb067d87fc4101253a95514c2c354c21ca298afab30a5e4531ff552a8832ecb196692b047d8241c3e0e09e70ec2ad0a59412159ef614c2b2c57d28830e614c542d805274c2fa14c3035efe1b429b0f88a653a8531f1d05368b263c8530a0d4214690a6ac0e2b654f84610a74aa24b47065d82f1c18ce9850f414c283580121d854be49d09da0a280290ae6aa443c053fb090f69680a656caff50e014c3394a4b58029854e827b43e3a09a70ed382cec19761527065387e9c178e150d4bb865f2611766987417869f27189217f3067285b946c02150b05f385f9c3fce0c17059d87cec197609bb0bbd85c1c2b8e1d070f13822ec18ce1dfb5764857d42cf21ff57f64ba945cb920c374f00826dbcb938bd17ce48323d3c020a9efce4cc365d3920c853a13854bbd393c9c94f0087a7b93939bd12b3e9ab1d3c026be50a978273d9d2230b73bf9b6c43fd93f2711ecbb7b2615c2160ecf64d511c153deec9f3a482a735d930c9d0f69b5324154616a30fe9820cc2aee098f0a8f876742fa61ddf0f298276c3bb60bdb05858322c15161d0b04658256c1496175b0ef5859e457d25bf3601887a7c2d42b8510404bce443cb2244151c87532610020c0958648774417a217d10fe887c24186e0ab7053b824043c121d091ecb90c6b61930c9d0f69a5d2419060a8306198323c143e09df0a9185d6c19161ddb0b3cab3c4153e72cb2b3e9bfcb2e930c7953a479d263a7a1de2d3a4c7945e69217f704d7833bc7b2e08092b3e9ab1df0120a3121e97cd278c929f096f24b85257292fd490606bf6247b2dfd49bb1d9021d9ba2e10915f4b442574120b0b0af58d8fc3b361fdb064585d6c1146b50905c79529b72931ea964a482e3ca88eb4d10acf725263d0a969160a8b5b441616834104517852618020a9d040a83055ac920c0d79387792618020a9d4b2487f94102a0c156d4487bbdac930c0d50c46592661b29a494e84ba9238c9316a15124b8925d49230d94d24c7834be8dea498b078567cacfa6ac73f43854bc139e1f055308789272fe23760d124c3004153a1fe5040a85c7db5121eef1bb09380485c2bd08c624c3004153a1e510fb8b36c5fee2ed894d44855a43ad20c370bfb8323c2cf29b890b50b9e248d0e560715b28761523a2080106048f494171e0c0b4bc4879e415ee29b119f08790c3a222be945848228b2f133eaf7e6879e277712160f52e89507df4829320ddc4caec5b7130c0d499066e273e120c0d25abbf6245762d5093b1d9021d9ba20af70448b8425dd127cb6fec4c583ca83efa410570a4c83db130c01054e87f94102a0c15055b826bc143e1679060695adcc5369c415048832ec134e15a705e382cec3e760be70613a3a254312fa890f7768627aa12763b2043b37441122e1090b7abba2657d217431b1fae8231d1316a175288dd849c022aff7344c5e0c2e860ab53415833d3f5130ae16d446ea27c3a20c9ced44c7835e7019a898606ae423d513f8894c84a074410020c9d5d2882b442d2209912fd3b922416161d5b0f918a1bc1186083b051d859743e161e8b2a8387e2c3d96df08f244c20043a16178b0465b7c23f11308010405831946b326acd5d2887f6c10760a3b058587c2c3d16084b0fc587b2c15a2169104c8b7c27b6a21680cf84d581d4e120c651acc87f6c14760b0b0f458212c3d967d86d384c7b4d8ba22be97d84c232c3d967c5b058587a2c3ab60a3b191762c2619a20b5b05e087a443e166d0f67f8832238613414f708060c263a222e58fe84c790c3bb1bd09b9f097843ba13d5094e84f3745da13763b2043b842457d2b6410b686d427e2120c9cea84c31946b321fdb061d82c2c1916088b68846e4262cf2592b75046642610961e4b058587a2c11b6fad0f884def047a7e165ce884c212c3dd6ba08f084c2004193a08cb066582b2c3d960b0b0f858322c3d161eeb0ead85bac2f360a3b0aeaaf74473f21f230fde858842ca9ba098eeaba0c42ba99a09f1288f65bd4131d854178a28239413f5f104046282720120b370f37878d4b1969c41065d823ec120e1f0705e38279c10121ff10518ad025a8120c0b42046d027f0128408ea04f1024175e47db40b0833bb8813b8094204fd7c419ddf8098642828bb70135e5519ee822c4e8e61faed404c2dac11d60b0b05458766c3eb658dac804e9bc500120a9f6004c78d514c18009e2f8878d557e1bff18f21874448c060bd90b9c82c8b9fe315410462953d3efe355d35bf8db12c2cca39b6cbf8c742c1116168b308082c2c19161e8b0ead830ec10b66c0ed5f8d632d38820cbb047d8241c3e0e09e70404ae185ebe2bdf106058567b7be3b8617af89a01c2b3e1e790b278acd5ad41f5f19de085b4c15a6afb1335385b8d43e1c5f1854eb7bc4b1969c411de0832ec4c4a66a7047d8241c13ce1e5d040482b4d5f62a1f18f499d16cd58d81f18b9c85a042a826344ef78da01d7ea2159f0f3c83214a0b6164efb78cee443e3af951050465bc78ba2560715b269bc610020c09066aab3c5a9e2a4f16c789a01c5762f641047d820243fe21e7904678adbc150a0ab10bc760bc614121d3b18ca892a4167615292d3e6b3c6193a1ed3064182a0c14ee61a0ea78c20041812)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabd9864e87ffc10a61785400c8327d283209990b81bf6a4173e951959ac83194154a15a50bd28afa42d520ca904658332c15961ecb058587c2c19161e8b0425832ac14d61d5b0ac5856ac12d61edb0445821ac2f360a3b506c828c535b2154f0f3c94034bdda459b0ff8aeb44a3361db1664885b4c3b9e08130fd1b436415f2165d170782ef43a099ad98fffbb3643af292d95e6c82d442aa263770b9764b66193a1fff0b2e82ef43b7a1e050b976f366193a1ddd0fee85f63d9b30c9d0f69b43642cba346104de82ef4197217230b5c823642c860a910f7c828cc41c21fa30406875cc2c8216d327a69c233a1b30c9d0fee82f743df1a0d9840087ffc1012177b0fbd82beca01a5a29059d87cec13761e7904098211c3f4e0be70f238779c2a9e16d30fd185cbc2ef2ad590ee7bcd6466aa1680f9acc2cc5caa1b359e98c878e5d93209797aac820242ef60cfb059d85aec3a7617c7600c6b566153a09d37e48a5943eab30c010fffbe9643fe2177b0fbd833ec15f6caa92d1482cec3e7616bb04dd874ec2a0e1fa70f3d8221c3bce16d30b97820953cb20a415b2c87705c0b19e59860082a743d0216c10b2c823f43d31b659860082a742b620a410afc85b8d1f221658fd2cc300414120a9d56ccb516415121571571482904167608bb0f5d97f242cf617070b73832ec137616d30ff38299c92b615b10afc85b8c97ea1658ea2cc300414121fff7dcc829043b82172f0412b81655c520c49059d827ec2ef616070b8385b9c1976a198f02cc20043ffe0a4904588773c168a1f0516e28ac94da1e1e41066887a44664208cb0f6582c2c3d160b6b051d88713f7330c01050482a743a7608bb059d832ec91da16070b838571c2dce09fb045087c842da60c490fea8596411620abd050c6b6663ffe16410b5882ac43e621dcf05a29df4c10021fff04e485cbc3e0a082560ccb4a643d8615913687820843f827dc904d5a0c24f49da1998633bd7c3833308010fff827242e5e0825694c9b43c3f820bc1534c829946b320a23041d8b5a4fb91a6998fff82dac11d60b0b05458742c11960bcb04d58266c2c9671cf144087bb3a5332b2504258592c16160a8b046587f6c11d633211acc88ea3d9330c01050482a7413a6595b3bd694034bdda459b065d87fc410126ac70b438761c3a8e1f47568c82d65ce3262c92ff6b32442da616b10f98833042d821ec1398c8b1bc3faa0929059d87df5f1221fa704ee829cc3e7a4dd2f38cc3004141209d30ab887c8418921e590fa48221c13ca16bb0f928579c13e6cc90e98cc7ffc2a9e1e79280697bb41012ad19600c6f46618020c35041a87b0485e1ad19860087f1dd88209bb0b608321c12b1951984e9b846583d21e79065d9574ca01a5eed22cd8751ddf22bad135639119c2da60a730bac85f13c2331fff0aa7a41a467c229b115f4b306410021fff04069bf1d5652fe21065dba384101209fb0be3828c4d58e16bb0ee78579d992216d3040987e8c2e5e1f05041282d15583235990fed820ec16161f0b0535825ac3df2fdd138096b06750120a64e60cc200458420ad1199082a44d74d94198b7290f1c17ce17e70ff382cec3e760cbb0bbd85c1c3a0e08bb063387fc410120c0160f4927a5403324413a5370066101ae8e0c00cf45a53dd2afe921e387f9c1976c1e8d7f4c7ffc3cf2500d2f769166c3fe2080929d482e7c139a29dd1d618c70c6b32614ecdf4e4fa43cbefde945f472fa62d4a3df8c5f4c277ce27a0c0b0ffe975b327d39de90aafbf7a43bbe793d51547f7a62a161e794d54b07a33bd30a0904e9a07a4155a16ad0f56ad7a618020c0d0e8e8269c2b4e1da7059d87cec19761d3b0b138309c11f61ff10404a47a414820cc11767647a618020b21045082bd383d31e797f88607a70dd2150b4f74879e5e8519ee995ec8766c2f36085b05858322c3d16084b056585a2c57d2c6e99bb0b0aa30dd3cae90b7e879e4181a97c94d20832ed6f21cae9d3e4b30a43cf26806d974c274c3ffe0ca30b9985b7c19beace905ef8302c3ffab8a90be69444359d3150b1357830354e51f4e9e2748328c3aee091f0b6f8e4e43e9dc4e98400832743ffec3690ef282f942fca1def0bf78207c3c3e0c4f407485bf43ffa0b1f0a85abea301d31ed36db48542d60d26bed0f6a87bac13d615eb1b1f82c2c3e160c8b0b6187f6c3e36175b05198b3246a21db69858f85f343da61ed50f75857ac6c7e0b0b064585b0c3fb6175b19fc70da7a2d2896966b4b55a42f6e1f770ffe85f354f91cd6984678253c3ffa72fd53e4755a6193a1ed31baca65a42f3a0c8305418277c3ffa3d38ccb4cf1942abe1ddf78b4a8aa312d3150b40b47c5a79852c4693c9e745a63ffe175f046f821dc7272154ec0b4c200418121fff62348774417a217d10fe885edc10ee0a770abb824043c121d090f1bb69a48636b0693ef6769a63da616fd05fe8af65fb521d9b05cd85e6cfbda0b0b0f858322c2e360a9b0ead8546c1936159b0ff5830ec6b32a4690b0a87c34191a09b37234ce0a4a08da469d1d4a76a388d3c0690fffba1a510d2175f046f9ae33d0d31e5f0aaf8d6c4129d8869d3e49b07560d3fda92eae8ef0320d31fff046f8df842a9dc0698fff85bf5df52175f046f8a4e42a9defa9e3d4abea6181a9a417128898954e5258cb065d823ec120eca08e3d4c282413a60aad0b5687ab4163a0c0d04d38769c16760cbb0b138279ccd4e3b31056968ea6193a1ed30b41828d3fb53567d2eae9996cf6b59da98edb878dd6b52159531c3636a66ec22be922736d6a610020c090f6987ffc3ba20bd10fe8878243a121db73ef69f72c15aa2e04e4d4c2004181217010f70827842bc20889066b82b5c13ae17d715ec8542c3b360b9b058587c2c10960cab0ad583344154a15a56d54879e4152e2b8f31a58e0a3b553595b4d54c32ec181afcd0d554c742dd851caa98bbd82bec167609bb0fd382f9c3bce6b5ad154c7ff54f91c2a98b689039c15a1fca9854e8274c13061d8306598e63c104e6b8705137d2a615c2) (ReplayFast.packedGroup 6 0x15590fe2bba1417b19e459bc2820d3dc8b150b53948234b9c8b0a0d5d22639161802177b067d82cec2d761d3b044385f1c3cb288a920c36e91765d2099eed22c3004153a1fe5040a82fbc2c3eda890f776c916141afcd0e922c5d65be0a3f8f4bec8766c1736179b0fcd8216c16161f0b064582a2c3d16084b065582dac3f161e2b04b58546c2e561feb061d831ac2d16155978228790c3a229304f822e8ea5690a0c0d4fc28593c2d3e089f0f778255c133eda417bc867e1618020a9d73c287f94102a165705f78587c3a3eda88f3c2c282413a6eb8565c282ab42d5a1ead0babad7a3d70b16970fa7a6c83970b0a9d04e9b4a142aca090b7d42bd6141306158305c1b4684197609fb0fc38289c3b4eee8516c9876e3eb0b0801060482a743f869bf90aaeb4684197609fb0b4387e1c144e1da70ab3875641686ee85066885b44c9360bc1041482f242d0223c505578550482922784f742c302414120c1104888322413920c490b3687474136a1f75047a876e3f50b0a9d0f6b82f5d34820cbb0f8382f1c18cef285a39e9f46b650b089504ee74a161412f0850f6b82f5c3d129a41065d82dec11f61f0705e3b92843cb2473d344d95913690b0801060487b4da10a40e704888584415a20c890b408208418ea08750561828a44689f0858504878359341d085840091b3419a216d1046282f04da1e154104ec77c17c20acf052a0f85c7dc201cf05864e8790c3a22930504258312c14961e4b058587c2c19161e8b059582aac3cb608db0aac85c8dfa1215bd0fee8280b260b0801066885b4417826d0f0aa0875050a0a0b0b06558286c3ab6fd09222385c8c2ab20bb50455858d43d160c1ac282c2cac17d615597e8482aac3d561f0b0f4582d6c3c361723222382ed42c69e10584e98593c2d3e089f0f778255c133e159f7bc88542c1976459b3b0397bb5fb52fcd10b4387e1c3b4e1fe772508202575a21d59056985b4df80a0ab30539831ccb68a0b1d39b48226418a209750adc7f01613a60b250b79ad503380b1e39149cb8015200ae7f90a85b10141616eff90f2187445f009c405846587f6d1bf1f80584008212c19561d5b1592833442e460a910b9c9b43c2a82fd08c802fffe47f1de005845687cb4c24e159f7ffcc766c2f36ca016d00acfe3dff3541f044fa1be507f2c3090b4f8255d5f52159ef3fcc567c2bbe0bdf0feb85c7c16bedbf98506a6fe6e84ea2d0f5fcc200417826d0f0b208283496edb3f985858322c16d60c3b717cb8de414c983f984e985ccc17bedaf904cf677e63c861d110b91913bc19a18df9854e8274d13f216dd0ad18768c1666173305eb82f7c3ea608ad5394b27e4141a099ee4fcc3355e9d189f9860487b4dc5f2c8f90504b8de414ca0b6b0bb5823ac16161f0b05458742c3b360aab0fada36a596f286f94d7c87e243faedaf904ab61be617de171f0f77b6be6115a414ecd7cc282413a698f9055685ab43d5a089f05af832b56bd1e2f9860487b4c114a16250f1283224146609110b21a53e419a21d390f9c82f6462d21722ca7cc312c3c961f0b0f4582aac11b6634b059c85c8b31f30c090f69bbde591f3084b0f258b71416161e8b066282314135608db0519832242d861e913a4b82ae3def3e379053282dac2ed608eb058587c2c15161d0b0ecd82aac3eb68da965bc9129da6f208ad20a785a7b96f31e430e8885c8d79b23460e9bcd129c115aafa8f1bcc30243da60cc50462828cc191216c30f488334419b21ed913878ff242e45b5798fff87d7c19be08d70ff78597d2b721ecd78bc85e6c19160acb061d8afa46b32b178f8bcdce9cbc4db1798fffa85e43cf2f3b90aa7685e63ffecbb90aa7bde44197609fb7adca19e415be73a706568766c10b60c9f4b3cc2c2c3d16084b0b45b1ba30cf31fff0ffe8fe3c3dfa0c9f0ecd82e6c2f36092d058587c2c19160b9f042582dac13b61f8b0be5875ac2dd60c9b0a9d82b2c187684790f2c825648e7a08997fc885cbcf4961dcec23cc7b4c110e16bb067dafee414cae7b9449c833142be20a330ed88284c3eda937104a68324413220a54dfdcc7b4c3ffe8fb90519bdee4184a172ec7dcc7ffd9271f7b98f698574c18c65a4b0a9279ee618121ed3199082b1412920a33324d8284c1586176d057972ee63ffe1e3979dcf45a4193e0cad056f9849c3bfaca016d008766c2f360b0b0645832ac16d61d5b061dbcae3eb730a0904d4876a4189195b9850487ffd5d721f290f7282b9413521da9062485bec13f615fb22cd82cec197616bb056f85c1c18cef79106058fe3c2a9e1d9b058582dad3171aeb98fffaaf6415be0c0b1fc7877f43b36179b05858322c10960cab05b58756c15960c3b15f4ac2e42a9ef2b9de5c8cc842c4a1e91053283344198a1ed91c1485c8b79731ed304888231419a20a650e9c87894c6960a32da5cc7b4c168a0a650f128209414662e0f0b218298c6e920af8cc5cc7ffc12b2724b0b978773c104a3ff6d85cc78e43cf2df39040485dec19f60b3b0b5d874ed55a1df398518bbce33e7317cd40787bce62eb297d915f487b4c3ffec1390b7e8fe3c3bfa1d9b0bcd87e6c10b60b0b064582a2c3d16084b0615832ac14d60b6b0b95830ec18d6168b0aacbde44197609fb449c82995f2721dcf4a9c824446642489b06128e3232a730801066885b4413b20bc138097e4e63da61fff0fbca81442c860a33649cc28942e5d8939850487ffc168a08c50ee78cc84116278f2e09cc300414121fff4bf8bbf65d4720a6505a2823143b9e3321045882ac413920c49551485bec13f60b3b065d85dec11763d80f51cc2824153a1fff0fe2b40e46ec20c9f6b1482cec2ef617070ae387fc48e7ab0395c288277412b2f3910f5e85cec11760c350fea85cbc3e760cbb061285e1c13f6168719908756414920c490f14859d43b71b039aeaeaa8a3a0730c090f69b99443e4608a304798590cd96e7ec7041482b43dfb30b6b047582c2c15161d9b0fed87d6cc29d97d9846582b2c3d960b0b064587a2c3ab6179b051d8fe3cc29d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f15853282414118a2944eb8ac2004193a1fff0434831a414d216690f3485c5c106e080f0a8782c3c111e0b9d050787cb5d22a1705054285bdc15c2e2157a88855942c16a914f68ac2004193a1fff066aa845410d20c690534859a43cd21717041b8203c2a1e0b0f0447ac853d22b1d851f1b6a45613a61d3b045d82cec197608c70ff38d8047ed5a115df0a87fd48416fe158642878bb7c2b1fff570a87d5c10ee9a14d70aee855ec2a8e158ffaa62a3ec2b1ff54beca5fc5942a17b753e4878b43b6e5bd151106e85615ae16774d0ac7fd52fb297f1650acafa46ec2cba56ed26c856173ad2158ec28c78c7c6de215857087cb4d00dc2158f69828cc2c860cc53b65ae44419860bad1f349b4d3182b16fd0ffe87bf43bfabd650f6687cb43c5a5c2704db8795c3d3e0a9f05d787c7c18f23f8f0ecd82e6c2f361f9b042d82c2c3e160c8b054587a2c109609cb0615832ac16d61d5b0b1d85f2c3c5615ab04b58546c2ab6153b056585cac3fd60c3b063585a2d85ca15f50f118588c57d2a5e57ef28556540a21f7935257f7963da609d344f293c6c19761da70ff38b06414661d7305098789525220af2d2f2c7b4c3d4a08a5066282314cc4e0a333b258314c3eda0af2c4f2c30243da6a6e505198284c3c4a0af3053282db43eda0a850644824442fb20b6904f4825642a621f0705a4832ec135aa2e4d372c318c3f6609ad05d69d92c2c4a1e91053285ae4190a16196ee8879642c521f0705b69261b45cb1da70b8e70b9706ca1e5115f4bf494146acce50b278cd0d3809cce5850487b4c13a61e397bc885564197609fb0ed387f9d36ca0c0d4fb285c8c13860b730eb982acc14da171d0bf6831241492764b0a978ffd4190a5d9b0fbc9966b3ecb0a090f698274c104616430519875cc14260ab3053685c7416da17ed0579831241492489acdb2c2005690ad0850f5282a142c2240e7502885a0415a20823041098d2306cb16a17eb2cafa58551bd65f6b28f65d355208baf6b2fe5942bea51ed42b2635962b4a2be9046585b2c16160a8b065587cac4b1d8565ae93a4593f2cb0c017e68a5f24197608fb058387c1def22e4a10404a80643cb19165dd32859e5f4ca3f8f0ecd85e6c16160c8b0ec58212c1596b6656b329ef1c175db665e53282003accbdbf904db8593c57d2334348026199657d2fd24fd32f6fe4153dba658f1cbde441976fcd10506ac99394cb0a010f00859846e21b26584db8795c153e0baf063ca5f642c1a2be919a1b4913b8cbcc654e32c32ec3fcedba56c32731961176d864c632f2fa47949f465c052ada9368cb156f2f43859e43cf239390427711963f0ab068c232c3004141208310404761967b2eb068cc32c5f34136de8659ecb822ec7eee0cbb0ff38d805341274c2c832c295c2d6e54a6d032c5ea415c20a9d7fd2e690419760bc70633ae144106a0c3504aaaca13ef4b17f57014bf493af4be82953e465e961976dce152a869e963ed2176936a561e96f38efba58f729a51db9c1dba58e9d87aec167609bb2e8372e963b36085b058587a2c2d16d108c9d2c756c11b60b0b0f458742c11961e4b143077697cca2614f255b82b459b4b61e70b6863696153a151d04d38569c3b4e0b3b0f9d832ec2c4e1fa706138279c778216d305698ecc413ba29e1055e82ad3a34bc1a515ec646961976e1a58504827ed2149c1a58ecd85e6c10b60b0b064587a2c10960acb0b459139b1d4bdce14e207da963c1a169edb52edc95f54a3cf10e8582c2c10961d5b4efc7ea96193ab7250f2187445cca217230b68856f410960c4b0b2e82c2c3e161fdd5e6c82cac17d61fdb0b0d8db64504a1558d652e02947f1ea0a4c652c5a943b4a1fa51acc8b71418760a3b064587a2c11161ecb1e789139b314b0a090a858234c2dce09e7059d832ec2df690a58ed3b73844a41a0a5ab038f3c58ba180a58ecd85e6c10b60b0b064587a2c10960acb0b458f3c4fb0db725865582aac16161f0b0e858312c79e25da6fd92c7dc42eb20c79459282f7ddc8a15f5672262c9610a60c0b0f28ab895748a97d9066a8afa43c1a8124fe92c790c3a22c52556928200d2de1ad25d09282c2c3b361fdb1fc78f365260ae379717cab0638a4b08010f5285a15424a0b0b0e8582cac3b361fdb1fc7a4544eba6460305e0a07c42ab1a1258425be015260981258f1abe90413323d7d471085bf5a489ae258afa87fd4133e099963128317c7afabf456512b08938c4bf5410f2a827b4154e68f90f9d82dc42e76f528e512c5e35144bc91167488c2dc13b60b0b0fedb6c44155dc2258400830243f86082f526287d3dbd8a0aaf49e282cec3a760a8705c38329cd58e1d597aa087dec11f60c5f0f9d832ec2a260c2704b38769c1686c9114b48b3a44616e09db0aed8776c57d20b0b0f858322c16561fab0f3587f6c15560a4b0aac875e5d78a16710538b92242d020c890ba8855047425ebc58f6982414de361fc50452828cddd0a634ac9e2c302414121fc30bbd8209c134e1e670ff882024d58e0b430518822c42e7608bb4b94831243e760cbb0ab2827242fda1d710bc385a1c3a3a0c5f648887564135ace91185bbba142bb62be9064487c2c118a15cb05a477b16180216fb0f7d827ec2bf60b3b0f9d832ec2d76177b04d3875ec2f0e0aa7045d87a1c3fe222937aa082abc3ab21db12b2285dc418be1dc10590b24442a261eb90adcb3a443f8a15650ba18276cda6a1f1d3b6582c2c118a0b6d220e983b3498b98c50f7d87cec154ef541406282abb318b0aaf786282cec194ef54140627c3161412177b0ff88202411620c490eb8a031618bec91170386fd163f8616fd2b938788c3bfad1a10ecd82e6c2f361f9b065d82c2c3e160c8b0545827ec2d0e1f8705138769c2ace0c2b0655829ac16d6163b04b582b2c2e560c3b06358756416862be970a2820bc3af2994572a282cec3a766ac7208bba383ca8b177b0b8387fc43cb21db10b0c8cd84155d99458604828243e9e15594722a8144101208c504588d6dbc28b0b455a5c829943e9e) (ReplayFast.packedGroup 6 0x1f3b065d85aec2df60b8704238589c2ff61e070f238309c2ece08870ef1bcbd414820c010504b86942aaa17650b72833d42dea17ed0b90af084189208594e3885de5e151f2f5860082824192a17d50f5a8330416220ac1062482725c34a1e550ab285d942dcac91118b78201475aa17ceca7ac30043fe208095a60828c43f3ec91167488c2dc2bb61f0b0b35833ac3e3680f50520bf0842ae21e270f9daf08301eb0c01064a82ac419821f310be787ad412c60827061382cec3e7616fb0ad3a42a34eeb0a090e9d85cec11760b3b0f9d832ec2ef608270f13827ec3fe2080961ba831242a521e290f7a70dd758420a08c1bac30042dfa86750ec2a45d4106ac0190e9d85cec11760b3b0f9d832ec2ef6170704d38741c2f0e0ce704fd87fc41012bdc10450855942dca96c10f4c8796322eb0c010ae382f1c2f8e1fc7553a82cec197616bb04dd855942dca1d3b0a83833ec190e1ff10404879656a8274a6c33ac542c2f0a55a7388baa9d4e5fe5d0ed53ae4694178dca7585048274db8ea0aad0b5687edc3a1e0bef35afa09d63a3a1ee50a8e6f1d7b66a09a6ee3afd1d42bca16b70607856bd286ac474fa3ae11d410d20a3705fb8203d48eb87a5623af10d529418475d43a87e143b2e1f370bfb826bd5f69a875860082a75c0ea1fe5040a87adc3b5ee834f03affed4190a15f70b17a8193ff6b8fb504eb82ddc131e1f6f57dae90d5f74a4d46c7dac282413a6cb350b2287914128a154505cb85cdc116e1ff70ab785a24131215330bd4831e415c2fe217250876141012d0b5759a82cec2cf6164704638209c134e1e6705b3a56d43e2a3e410b72bd2a32b6ba9b504f6874743e3a16e52623832ec124e1e55735a85f53536b086f0ae6b3a45826a09db058587f6c1276aab50e8e87c742dca4c47065d8249dcd6a17d5061a8555570a208670f9d875ec2ee1e6b5864a82254116ae8410ad88778d23d209037fc882fe3556b0c0105b6bc2d413ca4c47050e832ec3f0ee4b5064a82255d08215b10ef18240c3ef20bf97fc885e6416421eb90b17a4c44109de4b5860087f0c2faa0c350ebabbb2416060ab50b5a82d0c198253390ad87c2d63cf2bb350427742d62b8e0bc7059d832ec3a761fa70ed3ae1455a3216e50f3c87c749f8e084f05b6a00a410dec91167488276c16161fdb049daecd65e12c214ed9ac2cec3a765446f59ac74ec3f4e5f46e59ac31e5466a1f17061b858dc2f528711441a68cd618020a090f698274d446a96350ae8820c418621e77726a87ea43be2177b047d82cec19760be71dc88d804135a0a6d7c1a82acd92220bb70eb9b3a4413b60b0b0fed828cc198a3a98e09ac327411960acb05858322c3ab609db0bcd82d4c2ea616631e7ba01442cb99635d21a8200416020cd7621aa710540820cbb05e38749c114e16a7063392b1c2a1aa8353221b88d71aaafb94d11aff0d43a2efba56bca7f0d7186a1e775a6a87b95b9c20cbb045da7b23186bd4350ae883385c9a9d435fdd2ad353286b17a934959cb2b486bd7a5621ac2b95e9418435859d8209bf06b09d30ed387f9da8523b90f41ac5ea5f511a835854e8795574c18835d3e4b80d534820cbb05e3bc9c3c06b0c01050482a7413a6692b4e20832ec11f61d27045385a9c3ece0ae77a6a825a42ad21d6904c0876043aba1f5d5b08ae7550baa1f150fd6bea243caa1d0d1db48563419621eb105f18312412160a73043985fb541226dc70ad387cec2f761587061387c44731e08390bba8799542a985d58a86b92459221b9d58504a1b543de216f15f6a8543592221d717aa0857dc18920813045887bdd26429db13b8d6fb563e2a1fad0f58aa2a43dee1d0d0487856342bee1fa349908544c104aedb104a961b57d5aa1f156c488eda42a9afa88f56ac282413a6150d6488827b43caa1d717aa0831241726166d0b0585bcc3a3ad4d504d382cec3f7616510f3c8e93be9ab72cb6bd26d356f38ed7a4ea6acd044ad6e09f4f26ac3004141208410620820c4186215890ec48745c146e17774eaa87b34105a17a90ec282fc411f60cbb4faa8afa5db82df558afaa69033eabd35505f885dec11f60cfb059d832ec2d761fa705f38769c110e17c71b0082b8570a2ab550afa884db56ab0a9d7bd2be9043c1af285049b74d563eca0bf1047d832ec3cf209374d20bde942beafa40ceaac76142f52fb950b72bc1531aab0ae5472a7d5563ffe15e5052b832dc2d6e0c0f0ad7877bc2fde0c1f048f85ea512aa16ef0be6a965312ab0cd54f2a87b35c2aa0ce566ca785566b52c0d0d0aac2824163a09a7059d85bec100eb6d0cf2afee542dca1f2d2723b8f431cab08010604a89542e021ee104f08578531521ff50f2bb5e54145a155767488276c2bb60b0b0f8582aac3cf20a97414889c3b44ab0c094c2aa7a554f92859567488c2dc13b61ddb15f482c2c1916c855049d87dac4df28695050985b0c3c4a0a65442a82bcb30ab0801064e821a5dd29c8558f96a9f2310ab1f6d1d647c15618020a090418830c43a2e0a370b5ba7a542b6e1f2d05f885dec11f60b3b065d82f9c3b4ede94dbcac783545a1d7958f8b8315d315215f563cae6904d256bc40fdcafce5410d21f170b1b8303d3d2aa7c90f968583be72bbd950e8b8315d315215f50ffa8795c3e5a4d475fb06f6578b2a15e50b5ba96543e5ad594e6cad7e6c6c021fe710649cb2bab2b1d85057097e6dc429a5959cd29082b8b2b1d855cca616563e5a1e2d0f8f6e65618020a096b4a820c418620a374f4a856dc3e5a0bf10bbd823ec16760cbb05f38769c6c02de958506884db3d2b1ff540787ba5618d20a690b34879a4101e0b9d748a75a57da2ad71553e4a62543e5a86958604832743da61e2d0f8f9d4cc616ece9151108276c2bb61ddb05fa82c2c3e160c8b044d8266c12b61fdb0f1d87dac1466c2150b218331418c61fb33b658e2dc741e0bad0bde87ef41912340f04a6662563e5a1e2d0f8f8c2dd9d220a1315f48276c3bb60b0b064587eac3cd61fdb0fb5854bd3e2b0c096d88828943af2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ff541d687b35475b9be90606a6823075b95ad1bb08742c1116168b05858322c3d161d5b061d8216c6b32a8cccad6e66b418ca2be905658322c1116179b15ecbf533335b08ad68d2a9f23535b1fff0baf8237c3eae08770b3c87fd5bd5a43c70ff3a06b6197608bb1ecbb07a3bd5b1fff4956b3ab5455a172ee756c7ffdb55aabd90a9682e7df95a16fd15ecad5e43b36085b0bd2a59e3b55b16a16e568af643b36179b05858322c10960acb7eb264ab63ffe1ecd4e5668ab618c21ea90442bb2b3f95b974d18e18d663b95bd5094ba6672b7d29aa94cf656fb74582a23af94ba6632b610020c9d0fff821a418d20a690b3485c5c112e0837051b82fdc101e150f058787c3c111e168f0f478763c2a16f72d0b7e82e15de5ab32cff96c5b9c16761d3b1ecbaeb43de5b0ae50456830353412afa8fb96c31e5265a16a50ed28d6643fb6083b058587c2c195615ab05c2accb43cf20cf70aec8308c1971b32d8bd4822b5b551932d8bd482e143fea08ad0604b6aa43cf2ee2d067b82294118a0cc51329a2733ea5b0801064e87ffc10a60c0b0ffeb58b410d20c690534859a43cd21717044b820dc146e1df705fb8203c2a1e0b0f0f878223c2d1e1e8f05ce85ea47b26d214f716c79e419ee22b70b219216c6ca63d12eb16c32743da6ea2d055185a8c106609d70abb859e43feab4ccf516e28b42cf21ff55c66628b7b85a822d491682d5d8459922d8fffab0b43eaec22d8b3ca50b3045b1fff0637ab0b414dddc2d8fff85edc10eeac2de76685ea5085a1f8505cb85cddc859942d8be6a6853c85b16790ffa953453e71842d863c830041412b7cd43e68574410620c310e8b87cdc12ee17770ffab3f353f9a0bcd05db8303413da1d851af467f373d2a0c0d0b82a4e439f9b1ecd0f16b8734176db7cd8b7082c5c2f2e17cd4f4a832142b2d87cdf8e6a3855c79a0b3704b787fd5179a693d53e462f363d9a1e2d0fd7880d4506a0a2ef1e6c20041812a5cd0ee887f442cee1ff54c32a9f243c5a1db72de89fccd8b22524771489e4c4b311a5cd8ffa85f34b34185cd8f6982e6c2f361f0b0645854ec1876270905196273661660c88f8e6c575c3aee176f0ffab7b33c39b20351d618a774d28a256313b18228bbd9b0aaf0642a7ce3dd9b0ce50b72bec939d9b09b70f2b85a7c2b6e160f0f778267c2f5e095705d785ea42cf2fccd696687d94181ab2cd0f66ba1956851b2cd99a1b88d3a59b0c0d19a1b16543d9a1d8574329a01bf99b16e51b0087f9c197608bb19a1b16543d9a3d9766146d336f27a1e5304ed8776c70c60b0b064587e855551b8cd864e8217517d20a9ef466c30b4948da8cd95ec9853b919bfb4d0b7e95c9c3b369679042d64336f60e376166d268337e8cab14ce066c3035e81980cd8f06a9233fe9b08b70ffb876bc15de1e0d0b96a92339e9b0a250612828cc1912091131a565d363ffe2bb10ffa8553c170ae34cfda6e5fc46ec2dda50ecd85e6c16160c8b0425bc0c3e69b09fb056387f9deb728b90f1a6ef5343d9a97f11bb0bb423fa9be10920436f537ea9a1ee521e387f9c197608bb1ecba0063ea9be54d0572bd6e4c08e09faf2a6c79e43ffee94d05cf82734758629dd18e19853bd29b9c652cad6a536139a0b9ee4a6c7ffdfd1ae14d056f6c5362fea1ea95052645362feaa428f0a6c7615ac9abe4d0572bb133fc9b1e7979c86f937dc9a1e552eaeb64a3dc9b1e552eae82dc5ea52b8514f22874ebac9b1fff05cfbde35389a0ae50fffbf8843cf2154f4926874ec3d760b3b04dd8571c14ceb8516506649363ffedc41065d827ecd58e1dcf5e26c2d142b9af370ce26e3135d89b4c47065d827edeb718c4d8fffbf88410124c47065d827ed5f1a0b3b0b838571d109a0a6704dd87aecd58ea04d0ee762136153ab851061a820d43cb208957c28681363ffe15cd4026cc2dd9d2209db058587f6db622172ed7c6c7e9dd66ab851568c7de363ffe16fd1fc78766c1736179b0fcdbf88416161f0b064582a2c14d60b6b04ed858ec12d60acb061d831ad0b1a1dcf0ebca3635a3420cbb04fdbd6e43fe208090458a84331b1b1fff0f3c8553c57d2172f06048544c104a8f14c2c6c7ffdd31a1e790aa78afa56971e98de8d0832ec13f6f5b904b1857342aa60b450a898b83c15f20a3104047fa37d91a43c705c283004153aab2937e3b74a5291a0cbb04fd85c0dcc1acc9104bc85b4c15ca1e79356387fc41012bd190ae38771c3f8e0b3b0f9d826ec2a0e1e070643a796414821f210b2c85af41431ec8d85f387f9c16760cbb0ae3822ec18ce8490ca46c5b9dda5215e6d246ec834141209d3042487e142c8a1e450ab787dbc2d1217a945868214c2a16178555949bf1dba520cbb04048769c113a1fad49069119dd1c215c70ee385f1c3f8e0b3b0f9d85aec137615070fd3879ec2bce0c87664885b4d3cb2b658c586c2bbc181684751fc785bf43b360b9b0bcd87e6c3b0afe21058587c2c19160a8b040487fc414d60b6b0b1d825ac15960c3b0635876c5421a1e7904278afa4a9a21ed35a5c875e42c5e0825053282414198a3806d086c3004153aad19759a830d4106a0b3b0f8a822842e0e2c6f0f2c8256419faff90cb06c248d1949e60dc1068571c2f8e1fc7059d85aec13761fa70af38321ccfe9ca0d861a83255d081f20d8605b29d3641be20d0572b8a83241b1703057778837841a58df4a50708362dcae2a0c106c3005d66a0c35041a82cec192a17070520832843cb1f40d854e8274c3ffe1f0304c18560c3b060b830459832cc15ae16770447825bc183e1edf04ae82d7412661d330faf831e42f5297f4c006c20b47f1e1d9b042d82c2c3d161d4b0b458f3c415e2093179a875fd6f896085acbfae0dd43b0afca94dfab6fd42a16bd9159fa76fd676fa15decdfae9dd567ea15df7cfa8302c822e94f4d9fac30042a16a72970d291914197608fb0fb382b9c3fe208095a60af08554c21f3b0b7d8789c1676fc21041382904192a0cc10f5a7e7d6180215df0605a53d42ef61f7b047d833ec1676) (ReplayFast.packedGroup 6 0x1fe70bd4884db77bb1e797a7476f7618020a090418830c5a721cbdd9ecbb11a317bb0c010504820c4186217f0c9eec2a7413a6f5dd66ee827743ec608950f9e82acc3d6a843505f37377613a61ef358ee7d776153a09550bbe85bd32bbb09d32b5b884dc431e15a7055987cec18e608730613826d353bb0a9d10c787ae411fa1f92d8eec5bcc3de9d1dd8fd38319c16760cbb04d3827edede1fedd8fff8327d2e9a9edd8fff8327d4eda0adee76ec3275d13a0853616e8317414ba09d7538e833543feae2dd402e9656dd29af4e9065d9dfb43e8e0ac70ff3a9f242dfac45cf16ec300dff5aa7c8e16ee537509ba15e5042b8303c3d5e0c795bca85bbc734a41470fb8a997589d194dd8434877dc101e62476c766137618f2b8dcfc6ec323d6f39b8dd860082a75af3aee5d0ff282054182a0c57055b8287c2ebadf5d0afabf34419760bc70ffaa05c3bebbf55d53e4add743f9a1eef05069f75df9a1b75dd5ae87bbdb6ba0a0d7e68832ec178e9f090b50ba943b6bbda450f0682384849dab5d9c9c83034149efcd15048ad844ad6e8fed065d8269c2b4e16a105738279c16761f3b05f38309d62dad56cfaaec5bf4181afcd1065d82f1c17aa1eef15ec8766c2f36085b05858322c3d16084b056585a2c1412376115f482b442da208915b0895adc18220af518a88b483dcbb0c01054eb6aa412d215690f8b830dc191e0c0d632e699763c728fece32eff34419761f07592ea29742c1ec2510b7e87f354f918a5d8b81b0943e4bb17f554f66c97724ba0ae1186c649762c1e1ff51c9c82bdd1fda16a1612885bf598ba1ff30632a95b398bbfb4d76e08afa3e8bb16a50ed28b7143a220cd0f22ec790c3a228d64e22ec274c7b2e1e610e9d85cec3d760b3b0f9d826ec2e0e16e70e83bfe73a0bb1615602e858d4f08ee468e02ec7b0ca08d805d8f1ca31b3ff3b0a67056985b4d2f2209e504f987c9415660c732da26de772e3a1d4eebcec30243da608450622829143b2e0b370bfb826bc3cde150905e9a6274175e949d534e82a7413a6e94d0fd791fb54f9216fd15ec8f65cb2b61d9b05cd8216c3a761ebb065d82c2c3e161e8b059d826ec145e1fe704c585c6c1536096b0b4585dec2e0e16e7053385b4c15a61fa30409afa743e0ad65105676fa76100209050f02876c42ce2161969c885a0418b20a31157c874545ec1a69da2cd97bb4a01ad86572509ab1c101247ed0ed882b3c1462a7c9051785bf457b21f050ecd82e6c16161f0b0535825ac15f208f90b0287e8c16d216190b699fcc410b1949d8b50b11946ec2168b0f4591fb410b62bd953e46627615c2e428f44ef34753a3aa09d0f57826bc19dea76d05d78a3a545a1a09df38e82c7c3b1e17d70fbb85c7c13be1ddf0b3c9891c2b3e1ff51c9c8233d2e3b0999773679c761816c71cd38ed891c3d3dc71dc58eb0074a94dfb1d8f42a0033763b0c090f69b3d3414c9eb1d8400832054eda09b6c58ec335418020a9d312387f94102a1e0d6e3abf3442dfa0cbb05e382f533a3b0c0f05c7a9db5bd91cd1dea8e8303c171ea76d4ef675477ca3a080f7f76794777fdac01d0b3ca4474163e17d70fbb8277c3bbe0cef0acf87fd4727208cf0fb8a2fb3223b0c0b640e87aa43d0a981d53b682a7c3cae09b70f4f82ebdb43a164f730ebda842dfa9aa97bc8798762beaa551065dae8742dfaf790dd0ef28a54f91da1de20e857d54aa258cb065d87c1d41220ba70b5da8875e452a7c8d10ec5bf47f1e09590ecd85e6c3f36724b05858322c151609cf053582dac2c760acb061d831ad6971c41dc3d0b68059402ca416bfa8fe3b303b1e1f1cd2ba3342dddc81dd80e8e694f48e16eed80ee9db4153e1e9f56168200dd5d9c01d8af287bbd4eda171edff6c33553fd9dfede500a19933fdbda456dfc7bfb62cf217f50f54ab2931fdb0c9d45f687e7410ba0c8f050f85b7dd7da09df3403a9db42dfa86ed054f7afb610a6b8ed547682a7b17db0a9d04e9b77b42dba1edd0ad18768c174615d70ebb87a3daed9ddededc4bb7b33bdb91d14bc47b7b618020a9d68f6857943fca0815060a8315c156e080f0baeba7b43ddea76d0ffab1db42e3de9ed866ab691353db914d1e028766c2f36b6ed042d747b755da68070b7ebfbb55dda15f57cb27fbb610020a810ec7a9db5b7f20a0ed776fdbb4f48e86ed0b777dbb7b7f2baecdb76c2c2c19161e8b042582b2c2d16a028c376fde441976b244dd76c26656eda159f7576c302d1829aaedc576830356fe18aed860082824151255d325f185bf5fb52f8ed4476b07a48b3676077f969d7b4197608090ff891c6c2d0e1f8739b4825d42aea1f2138e69f2dbf1db0cb164766e3b6141a7b86ec76e32b4141d98ed8507ba3b74eda8cacd476c2665c8d9c8ede5548202311db0a090f6282f143e9208090bbd87dec11f60afb059d87cec197609bb05f385d9c3b4e1de733f198b0b6edba76d573675db6123e155d0f19bec934edb0cd57a9671db6181a17a90456bf3454122b6112b5b832ec134e15a705738279c2cf20b3b0f9d82f9c184eb16d6ab68dd841116168b064587a2c1876085b1acc8af65f699d56dfcb6bed343fe6a56d9acc9ec1cd96ecda4fcb6c5bf457b20ad30ecd82c2c10960ad10448ad24541a1b16d86328afa411960acb05858322c3ab6179b15ec87c8dcd1208a2f736c76155cdb1fff463687ddc2fae1ddf04ef82b7c2cf21ff50bd4ab1b598da1e2d052fbc9b457d2946d1bb08e014c9a1f26d846582b2c3d960b0b064587a2c3dd61d5b044585e6c14763f8cce36d3c6def21ec6dac95a77a358db1ecd6636d529d3bd18c6df2368259416ca81ad79a6651b7a34add08f236ea6b42a16e86d0b3c87fd531520bfd72c8b26a3d0dbe06d053b859e43fea08ad51d66c1b618ca2be91f2c8f7e3c0db9fad0abb859e43feabfacffd6fa534efd9bfad84569529d37d19fad840083025675a0bd10be882405175aa59153e485bf457b2ff2d05cd82b4c3a6e1f0b0409878ac12d623c52bd862eb63d9ae94d3ef66ceb618f2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84905778213c2a160b8551c185ea5e7071e795a3288144b2b59383d3e482395e4f9a3838f66b760c175ea76d0456833bbbb070c794ac1826dc3dde0a9f0f2b822b588fa0c0b56166560f4eda8583066b87fd559e18583d2c8b9645330608ad623e6660e115ac01cf4c1c300414121fff0bc087e042f1208d70eeb82f5dbd06be8353b6822b43fadbe838f968255bbd0716795741b9a0c12adae83d3b687f5d1d070c0d4b817da0e11760cbb0ff3af1f32d071f2d5c7e79a0e15c2f282d341ee3f5e506099ec341c7ffc3ebe0cdf0b2fbbc0c193dea838fff859bc3ade08ef48017ca0e153a09d30fffbbc0c194615a30ed182e8c2f461f330aeb82f5c3aee17770f4785dbc123e16df0aae878cc19be16794e3e828342f52988305c2bb91331070bdf776687615f64aaa750eb2b86958c4abd911ebe832ec18bee8e104a385bf43f328a2564547bc0e3ffe080d738187e142f2e1f377981829bb2e070b85593e79c0e3ffedb030eeb82ddc3edef303046f76c0e3ffed3030b6b879dc2ade175f7981d309d2f4ad002e981c7ffddc0617f3060582195da060b970fcb822dd2006166ef681ef80da206f1035a81b640c3b1db503d481b140d72060b1f05c2a040b8a0716e10beb82e159db9b903cc81b640e170a8e3ccc81c7f5c3eee947cd481c239564fa1fd7513e7c40e11ee17a96e017440e15ca1f657a7ea38f43faecd50c081c5add1c7a0b1edf01c7ffc11ae0c775d7e7b80f5ffa0c79050487ffd4c061789046b876142f52c202d301c7ffd8006b203043b831dc161e166f0bf7bfa343ffe0adf6b7eb85336407c8030ec2a2f742ef6ca3d067d7080fb4821f0705e38319d1099dc0385c282a74df8e37a5065d8769c3fce3b910f8e85c0c51320835061a898942dce1e5904ac82cec19fa1ebd4a487200f2006e27d4dfc83395ff79d003845db0ff32007173705fb856bd71f9c0038fff8745c172e1f57713e9309c3b0acedcd7fec7ee415ca16e50fb287ffc2af209790f3ca6ff5e7fa15d1058b85cddff7a0876cdfec7ffc2dc21d1705cbb8f443eadf3fd8fffbf7f4112e0a3705fbbfef4161dc3fd85e38319d41f9fdfd8fffb37f414ae16b70ad7b8f442fddcdfd850487ffd03fa15890ec4831dc126eb9fd0bfab8bf43d52fc7cdcfee67f4afae08f6ccfec214de8ea3f8f0bcd8322c15962be97d8ea11951f0208fb065db7d5303fb0a09054e87ffd5dfa17897fd28235b5dfb1fff5c7ea5bf42cdec6fd6b7ec32142e5d96fd8fffae3f42cdec94ce37ec7ffdb5fab8fd5d7effa3415bddafd8600828243ffe0be10bf087f84102208d70f44a48f43fade2fde27e87ffde9fadcfd0fcba09f42cdddcfd8fffb33f411aeabd9056f733f70afa8e3d0feb7d3f614121fff0ec4831dd08ca2d65047b713f7e4baefed6ff6ac5f371fbef7d044fa7df4141acc7d04d38769c16760cbb0e9d87e9c178ea0fddc28aeef4186a1f655ba885a5496559f7d8f06b49f3defb8f7d0bd782b8501998f7dce3e830342f52ba413495a7104197608fb0f838319de2fa3d970429ab0b43b0a16fd1fc7bf9343b36179b0fcd8593c16160c8b0545829ac16d6163b0565830ec18d62be919a1b95f42dca360165c8a8873cafbb4b91e9b9ab1c139d857df8be8214d8f2aac2d1fc785e6c19160acb0bfaa1993e2fb1d85793e6c5f63c861d11722ea5f658a4aad24e0bec28243ffe1daf05f787fbc3dde17a9057087614141aea510ae382f1c2f8e0b3b065d85aec2df60be70ed38ee4419f636010f8eb9284dd960808f93ef01f564fb150b471e749f778eacc7cc93ec783548e9e27d8472a89f615cac2d16a3e609f615c2ff4cfe3ec5fd54199bc7d9b0082834968d9c7d8605a6ef3d8fb1e790ea76b1f63cf2094ee63ec282413a60aad0b56a09d3a8fb1ee56e70651f617be171f0aefb01f388fb159f0bd4ac1f46b320c3b06458222c2f362bd90ffa8dd85aa11b07d8ffa878b414bef26d15f4b233380fb17a95d20b3ef3ff7b4b4752a8832ec178e0c675c28ac9439f7b159f53de87fd4727208cf060687615d8d9a7bd8fdc821e414f2ee6d04676eef61802a5bd054e66ef62fe616a50ed287e9418ca359916e287f6c18760a3b05858322c3d16152b06558756c1116179b0f65b5af42bbe0bdf0b8fb06f5b37a1fa97cde696f63e0e0bc70633a0943f37b15790ec2ba273b37b8ca50bd4a86f43b0ae89d0f3c825e5be7a28f10467affc51f01a1bd8b7e9129b837b15f5575e82b95b9c20cbb0ffa822ed17a1aebdd2a887fd57b220cbb6e208567bad7b0a9d04e9b12f411ba0cdd0ac18760dd57a3c0515b2b82f3d57b0b850f28bf2f5597a16fd15eca58342d3e464f3ec385ea415c2a4bcfe5ec57d43fea169f70d29a51de819acbdc65285ea5219a169f0b819193c15c29f09525efafe5e8b9c4bd854e8274d7e7a16dd0ad18768c2f5217856ec885b9c16761d3b1ecb83035dc89e0bd85cca02f43b31c0bd8606a38f3017b080153d2832737e7b9f3d6f9ec7fd521999f3d85c285ea4181a8e3d0f7782b85b489b73d860082a743ffe09690ab48325c2c6e1ff70e8785c3c151e158f459e82e1546798b3d85c7a9db42c1e1f2d48e8876150679a33d845683035067bd53d0bf985b942a16360105c782f9d4eda0b3b0b0785c1d1279d53dd89e82e3c1816a76d0b07a64f550ea16fd409ea9543327b0ae56e70832ec3e0e893dd43a85bf418b1b13d8429859e5bc7a160f0b81a3a95027b0cbb0f8382b842cb1de3d8ffa8e4e415ee1e790bd4ae3731c7b0c010504a40f42dc20be10bf087f8410220b17044b85e5c14ae16d70f4485ea52479ca3d859d85aec3f4e08870be3a2133247b9c3d04ab95add34820cbb0633b654527ba53c8ce1ec2a743fea39390b4ba5f743cf256b74d20a5774431e0cbb0bf38319c15ce09e70f9d8ef042f0e174705699fd6c3f26a9dd0bbe9e7b3207b17a94d04b89454e52bfdd68ee8ef037fbb262547ee832ec3b4e1fe716228ee431fbb08fb04838319d9411d7dda0a3aef732fbb1d856ca8832ec3b4e) (ReplayFast.packedGroup 6 0xc013848fb3f8b00271fff0b708745c3e2e1f57056babf8e2baecfe38b3cbcf8b1fc716794bf17df8e14f20c037fd175f8e191eb73ccbf1c7ffc2eae1fb70b2f8757de7c5fbe3d3b6823dc2f5208ad6dee823ec19760c0d4d207cf8e141209d36cf182ab42d5a0b570bdb8543c3bde0bef0f2f8557dff46a12353b682d7c2a160b850ffa85ea4115a0b1d0ed3832ecb2b62939563e7678e100289e3054082fdc101efda2c4f1c3275cdc60c5d04eb855dc3ede151f4b7187a7d4eda1ddf0a8585ea4115a1785676e87fd4181a1e797128b2f732dc70cd5596179b8e1002e2e30f8082e5c18ae0cd77fd1aab8d65861e56d571e9db417fa17d705c2b96443fea17a964d478b8e193a1ed3587187e7419061e83053b855bc143e1e9d0ace85ea511c60cd553b68277c2a1608ad0bc2ae3743feaf0e30f3cb11a5274ab06d0b50a319311c7a8c3054f7c38fd8faf8dcd871edd8c2e6e15af0ed785ea57ec617af0f96baa0b7ec7a76d0577876142a1608ad0ffa8e4e5e706084edbb1e398c19aaed6359b1bfe8d8ec72bd90ecd85e6c10b60b0b064587a2c10960acb0b4587fd51b51b3638af2b218c2f521ffd058f876142a1608ad676ea4194734abbdcf6b1c200419020ab7758ebfe8c3eee2bd905fe8542c3b360b9b0bcd82c2c3e160c8b05c28286c2e360a9b0ead8546c1936159b0ff5830ec6b32a5910bd4ac9f59dba15f56e32879e43c6ed05d52346398facc60ab75961826dbacc7a923743185bf5624616ef77be87dc50b2a08ad0bd48567cbc4e0c0b0401876143b36179b05858322c16d6163b0565830ec57d2b8630b728d80417ce1fe7040b82cec197616bb0b838319c9e369c6d19a1a88742c9db863cc3189be51829986399a1ae70bd0c7ffa3589185bbb90c716ef683182c7dfc2afd22e831c542c115a1ff50bd485e15afbacedcffd1c300414121fff6e21bce8c10620c310ec482e2418ee09770bbbb6e8c2b6ea76d0606823dc2f0a8a42edd1c33543c1a1f2d45d18542d64858ba3f906823dbe7471fff6ed182fdc101e150f05878223c3d1efda3f476aad0c141ddda3854e8274c3ffee9a3046e8337411660cb3056b859dc3ebe99a3462185a7c3d9a1ff54e3eb317333470cd566617a68e3ffe92a3066f87d5c10ee166f0ff78597d2d4681a3066aaf48b03471fff064fbfb742d4a1da50fd2831946b322dc5061d8322c1116df3ccb51c7b35354692434f6ebfb743fea35991adfb72b335470cd5065687ffc15befd230b8285a15a5470ae14f1164a8e141209d3425182ab42d5a1ead05ab85edc17de1d5f5a5187b3518860cd550916d28f71faa76d05af8542c181a178546d26128fc1461737055b875dda1461f770605a9db5d63a1f2d0f06b81d3a147085352c8a3a0bc1470a9d04e9b2c8df6468323066aa9db50e46b7230ad18768c3e66f7238606be90b6e47c7234dde876bc3fea39397dc171c8e3feacc5cc391c2bbd28f9fb2385cb8315c2bae98a90ffaa49f43cadcb238f66b4c8c2bae1f2d462174c8f06460cd553b6a310c115a0bdec191ec48d2485fd238605b748b7a470ae143417748e10a6f6c3054e87ffd4edaa9236a91823756d85d5238fffb148c193e089f67667148e3ffeb923063bb448b72470a09689182e243ca2e4d4d491c7ffc3fde161f776187bbb62470ae16ae17448e13320ae10ec2a048b42471d5f5a118227b02471fff6d11a788d64461f5ecf11c7ffd6846f2830f6687cb4195a092d0fab821dc14de0adf05cf8302dc7861f7969117688e13a61fff05998575c3aee176f6ae18337b64471f2d60667488e3ffeb423794187b343e5a0cad049687d5c10ee0a6f0b3782b7c173e0c0b6b7eb908b68470b570bdb831bdae85e423f7e185bf47f1e1dfd0ecd85e6c16160c8b0615832ac16d6163b056585cac18769fc30aac8afa562f21e230b11a8144114ae1c2cfe1cafa57385efc3e7488c2dc13b615db0eed82c2c3e160c8b059587eac3cd61fdb055587dac3da61fff15f4bd70c3c7215590b978544d763a9f15126478f0e3ffe1dcf05428258d009a1fff1fc78766c161609db0aa98544c2e5df5c38fffb9b0c2a9dd5c38f96bbb0d0b86f2830ef7a3b0b0b870a090fc4a5b0b73870c090f69a40143c46162370e1822943c4a162505198e1c41911e1c3860487b4c14ca08c506628322414661f6d42e67bb0e2cae1eb70e8fb590b1d871d5f6ba17db0e10a6f554db61c25dd59861f5ecb61c7cb5e505e6c3854e8274c3ffed2c30b6e87b74166617330f478247c19bec64315d8acb0e3e5ae682e961c2a743ffef4c3066e82b743dae097704478307c3ebe2bb15661c5a7d99871f2d0570b0333e9878b43066aa9d0d7486c4c30607adcf389871fff7861857942d6e15af0ef7aad0c2fdda8c38f96bca0ded0672caf861c7ffd21861eb75b216430e3ffe0ae16ba1bbc0c3d9a1f2d0656824b415be0b9f0605bdd0c150abc4cfba1c5cbc190ae070eba1c7ffc3f6e96830b2f69d0e3ffe0869044b828dc17ee080f0a8782c3d56870a0d0f96b290b1687080169a182a0531d9d343840083024193a1ed30fffae90dcc8615e50ef282f942fca16b70607856bc2fde16ef1cd285ea5dc8616a104ea87bac13d615eb1b1f82c2c3e160c8b0b618232c3fb61f1b052585d6c14662be91a8885b4458421eb30ed9a590c1911ee43fb218a3c4115a17857a747d90e10a6db68db21c7fbdac871f2d60be6590e2c920a8cf321edcf457629242e321c247c5762099efd21c2e153149ba4386008282417021f895521c295dd305ca43c3d2bca0b148717a90456a4e43648717a9311b7490eac4e947cc921c7ffc193e1eef0b4f8227c2b6e099f62217710e18020a0905c087e2598871ed774c16310f08861eef0b4f8227c2c1e1e570b3cb110f4706ef7cc221e9db42cf21ff54c548aec56e7a90430ed782fbc2c3ea3830bd4a9f23208709d36fc1822cc196615df0456a6ef598b9df8385048274df706c783055685ab43d5a0b5f0a8582e14181a08ad46d271e0e181aa38349c17ee0e1412)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb0f044787a3d9fc58993860487ffd7d2615d10f8482c5c186e08770b3b875dd9fc5be938fffaaa4c3f0a1f370bfb87abc135e0c6f0537825bc16de176f4b7182ebd4eda0cef0a85831e4170a08ad605e6aa4f5a26f2930f8bbd84be5270c010504b0a4c17021f89052bb310b85270a090fffad24c3b120b890b5b831dc12ee17770f96bef8c2b6db493ca498257d1fc594938fffbe24c3fde161f0e8fb3f8bf1271fff6989aa24c1946cfe3046f6a24e3ffea7130baf8337c3eae166f0bf787ffc1332df13064f8761418f2d2a2ef89c7ffc19aaa76d4f6e82e152e26805d0aa7821e5ce2597138fdcb9c4f1826ffa2d389f004d5fc6bb130477b3f8b762708ad0f96a2c4c153e099f063cb598b1627a76d05efa9ef5e7c5d3138fff87c0c183e1edf0faf859e5ff4608ad0f968577c3ffa169ed689c2a7413a61fff4009ab84c11ba0cdd056e87c0c11660cb30f6b825dc183e1edf0faf85ea42cf2ffa35089876158ec6169f0570a048b4227f7e3040185a7ded4ac0cd69219cb2c2a16bd90d709e384c3a1e8fe2c709f584dec270c0f04c7b5f8bac270c01050487ffd54260c410ec485adc18ee17777df1b9a0c2b6daa138fffa904c2ebe08df066f8235c2cde17ef0ff787ffc2cf2ffa34e098300d58259c138fffa304d5827868305708327b18270cd553b687fd45272d1690f3cbb9b34827aa43600982a7413a6cfe30b6e8328c2b461da30f9985b7c2cf2e01353b6bdc8d3205e01384cf82b854d05) (ReplayFast.packedGroup 0 0x7ffd13260869044b828dc3bee))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 4 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 0 (by decide)), (sz.holeEC 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.holeEC 2 (by decide)), (sz.holeEC 6 (by decide))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 2 2 (by decide)), (sz.scPropC 3 1 (by decide))⟩, ⟨(sz.scPropC 3 2 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 4 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scPropC 5 2 (by decide)), (sz.scPropC 6 1 (by decide))⟩⟩, ⟨(sz.scIncC 6 2 (by decide)), ⟨(sz.scPropC 6 2 (by decide)), (sz.scPropC 7 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 7 2 (by decide)), (sz.scIncC 7 3 (by decide))⟩, ⟨(sz.scIncC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 8 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 9 2 (by decide)), ⟨(sz.scPropC 9 3 (by decide)), (sz.scPropC 10 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 3 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 12 4 (by decide)), (sz.scCapC 12 (by decide))⟩, ⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scPropC 17 4 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scCapC 18 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b84 : f 84 = true) (b91 : f 91 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 65, 85, 90, 113, 153, 169, 182, 193, 205, 207] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 84 ||| pos 91 ||| neg 96 ||| neg 102 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 169 ||| 2 ^ 182 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h182 : (2 ^ 182 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h65, h85, h90, h113, h153, h169, h182, h193, h205, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 182/2=91 by decide, show 182%2=0 by decide] at ek; simp [b91] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, false, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b76 b84 b91 b96 b102 b103

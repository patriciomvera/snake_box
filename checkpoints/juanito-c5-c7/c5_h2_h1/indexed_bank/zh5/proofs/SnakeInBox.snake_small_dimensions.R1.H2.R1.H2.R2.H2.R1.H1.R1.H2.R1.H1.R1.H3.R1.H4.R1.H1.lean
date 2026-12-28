import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
open Wedge Higher
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 12 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48) := by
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

      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


theorem geometry {p : Path} {w d} (h : Sheet p 5 w d)
    (sub : [0, 12, 48] ⊆ d) (b : Bool) : PoolCut w b := by
  have nine : missing w (columns true) ≤ 9 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 5 = 9 by decide] using a
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 15 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0, 12, 48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 12 (by decide)
  have h2 := bound 48 (by decide)

  unfold PoolCut
  omega
end Q7.OrbitH5
namespace CertH5
open Wedge Q7.OrbitH5
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 12, 31, 47, 48]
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
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t ports
  ne : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))

  have a : i.val+1=j.val ∨ j.val+1=i.val := (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩)
  apply (h.sh.ports _).mpr
  rcases a with a|a
  · exact ⟨i,j,a,rfl,eq.symm,dif⟩
  · exact ⟨j,i,a,eq.symm,rfl,Ne.symm dif⟩


theorem Physical.endLayer (h : Physical t p) : layer p 51 = 1 := by
  unfold layer; exact if_neg (Ne.symm h.ne)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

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

theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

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
    have := Higher.close h.ord eq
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
          unfold near at edge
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

namespace ZH5BankH4Proof
open Wedge CertH5 Q7.OrbitH5

def bankFn : Nat → Nat :=
  (fun j : Nat =>
    let page := j / 16
    let k := j % 16
    let pg : List Nat := (if page<84 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then [0x3,0x83,0x801804,0xc01804,0x1401804,0x2401804,0x4401804,0xc02004,0x1402004,0x2402004,0x4402004,0x40c4308c1302c0701404,0x8821884,0x8c21884,0x9421884,0xa421884] else [0xc421884,0x8c22084,0x9422084,0xa422084,0xc422084,0x60cc328c9322c8721484,0x21806,0x380a01804,0x580a01804,0x980a01804,0x1180a01804,0x580e01804,0x980e01804,0x1180e01804,0x981601804,0x1181601804]) else (if page<3 then [0x1182601804,0x105114250540d02406,0x2388a21884,0x2588a21884,0x2988a21884,0x3188a21884,0x2588e21884,0x2988e21884,0x3188e21884,0x2989621884,0x3189621884,0x318a621884,0x185314a52548d22486,0x22008,0x400a02004,0x600a02004] else (if page<4 then [0xa00a02004,0x1200a02004,0x601002004,0xa01002004,0x1201002004,0xa01802004,0x1201802004,0x1202802004,0x10711c2705c0f02408,0x2408a22084,0x2608a22084,0x2a08a22084,0x3208a22084,0x2609022084,0x2a09022084,0x3209022084] else [0x2a09822084,0x3209822084,0x320a822084,0x18731ca725c8f22488,0x2280a,0x681202808,0xa81202808,0x1281202808,0xa81a02808,0x1281a02808,0x1282a02808,0x681202806,0xa81202806,0x1281202806,0xa81a02806,0x1281a02806]))) else (if page<7 then (if page<6 then [0x1282a02806,0xa81a0480a,0x1281a0480a,0x1282a0480a,0x1282a0680a,0x1090a4190440a01c05,0x109124190440a01c05,0x109124290440a01c05,0x109124290640a01c05,0x109124290641102807,0x109124290641102805,0x2689222888,0x3289222888,0x3289a22888,0x2689222886,0x3289222886] else [0x3289a22886,0x3289a2488a,0x1892a4992448a21c85,0x189324992448a21c85,0x189324a92448a21c85,0x189324a92648a21c85,0x189324a92649122887,0x189324a92649122885,0x2300c,0x700e03004,0x701003004,0xb01c03004,0x1301c03004,0x2708e23084,0x2709023084,0x2b09c23084]) else (if page<8 then [0x3309c23084,0x2380e,0x781203806,0xb81203806,0x1381203806,0xb81e0480e,0x1381e0480e,0x1382e0480e,0xb81e03806,0x1381e03806,0x1382e03806,0x1382e0780e,0x10d0b41d0440e02c05,0x10d1341d0440e02c05,0x10d1342d0440e02c05,0x10d1342d074110380b] else (if page<9 then [0x10d1342d0740e02c05,0x2789223886,0x2b89223886,0x3389223886,0x2b89e2488e,0x3389e2488e,0x338ae2488e,0x2b89e23886,0x3389e23886,0x338ae23886,0x338ae2788e,0x18d2b49d2448e22c85,0x18d3349d2448e22c85,0x18d334ad2448e22c85,0x18d334ad274912388b,0x18d334ad2748e22c85] else [0x24010,0x801204008,0xc01204008,0x1401204008,0xc02004810,0x1402004810,0x1403004810,0xc02004008,0x1402004008,0x1403004008,0x1403008010,0x10f0bc1f0441002c07,0x10f13c1f0441002c07,0x10f13c2f0441002c07,0x10f13c2f07c110400b,0x10f13c2f07c1002c07])))) else (if page<15 then (if page<12 then (if page<11 then [0x2809224088,0x2c09224088,0x3409224088,0x2c0a024890,0x340a024890,0x340b024890,0x2c0a024088,0x340a024088,0x340b024088,0x340b028090,0x18f2bc9f2449022c87,0x18f33c9f2449022c87,0x18f33caf2449022c87,0x18f33caf27c912408b,0x18f33caf27c9022c87,0x24812] else [0x48100380a,0xc8120400e,0x148120400e,0xc8120400a,0x148120400a,0x1483204810,0xc8120380a,0x148120380a,0x1110c4210480f03409,0x111144210480f03409,0x111144310841203c0d,0x111144310841203c09,0x111144310841203409,0x248902388a,0x348922408e,0x348922408a]) else (if page<13 then [0x1912c4a12488f23489,0x191344a12488f23489,0x191344b12849223c8d,0x191344b12849223c89,0x191344b12849223489,0x25014,0x701605004,0x701805004,0xd01c05004,0x1501c05004,0x2709625084,0x2709825084,0x2d09c25084,0x3509c25084,0x25816,0x781a05806] else (if page<14 then [0xd81e06816,0x1581e06816,0xd81a05806,0x1581a05806,0x1583606816,0xd81e05806,0x1581e05806,0x1583607816,0x1583605806,0x1150d41d0641604c05,0x1151541d0641604c05,0x115154350741905813,0x115154350641604c05,0x115154350741604c05,0x2789a25886,0x2d89e26896] else [0x3589e26896,0x2d89a25886,0x3589a25886,0x358b626896,0x2d89e25886,0x3589e25886,0x358b627896,0x358b625886,0x1952d49d2649624c85,0x1953549d2649624c85,0x195354b52749925893,0x195354b52649624c85,0x195354b52749624c85,0x26018,0x801a06008,0xe02006818]))) else (if page<18 then (if page<16 then [0x1602006818,0xe01a06008,0x1601a06008,0x1603806818,0xe02006008,0x1602006008,0x1603808018,0x1603806008,0x1170dc1f0641804c07,0x11715c1f0641804c07,0x11715c3707c1906013,0x11715c370641804c07,0x11715c3707c1804c07,0x2809a26088,0x2e0a026898,0x360a026898] else (if page<17 then [0x2e09a26088,0x3609a26088,0x360b826898,0x2e0a026088,0x360a026088,0x360b828098,0x360b826088,0x1972dc9f2649824c87,0x19735c9f2649824c87,0x19735cb727c9926093,0x19735cb72649824c87,0x19735cb727c9824c87,0x2681a,0x68180580a,0xe81a06016,0x1681a06016] else [0x1681a0600a,0x1683a06818,0xe81a0580a,0x1681a0580a,0x1683a0680a,0x1190e4210681705409,0x119164210681705409,0x119164390841a05c15,0x119164390841a05c09,0x119164390841a05409,0x268982588a,0x2e89a26096,0x3689a26096,0x2e89a2608a,0x3689a2608a,0x2e89a2588a])) else (if page<19 then [0x3689a2588a,0x368ba2688a,0x1992e4a12689725489,0x199364a12689725489,0x199364b92849a25c95,0x199364b92849a25c89,0x199364b92849a25489,0x1b,0x9b,0x200781c,0x1e07014,0x1e0700c,0x3c0781c,0x5c0781c,0x2007014,0x200700c] else (if page<20 then [0x3c0801c,0x5c0801c,0x3c07014,0x5c07014,0x3c0700c,0x5c0700c,0x5c0f01c,0x46c5b0ec1f0741c04c0b,0xa02789c,0x9e27094,0x9e2708c,0xbc2789c,0xdc2789c,0xa027094,0xa02708c,0xbc2809c] else [0xdc2809c,0xbc27094,0xdc27094,0xbc2708c,0xdc2708c,0xdc2f09c,0x66cdb2ec9f2749c24c8b,0x2781e,0x781c0580e,0xf81e07016,0x1781e07016,0xf81e0700e,0x1781e0700e,0x1783e0781c,0x11d1743d0841e0540d,0x2789c2588e]))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then [0x2f89e27096,0x3789e27096,0x2f89e2708e,0x3789e2708e,0x378be2789c,0x19d374bd2849e2548d,0x28020,0x801c06010,0x1002007018,0x1802007018,0x1002007010,0x1802007010,0x180400801c,0x11f17c3f0842005c0f,0x2809c26090,0x300a027098] else [0x380a027098,0x300a027090,0x380a027090,0x380c02809c,0x19f37cbf284a025c8f,0x28822,0x1884208820,0x188420881e,0x188420881a,0x1884208812,0x388c2288a0,0x388c22889e,0x388c22889a,0x388c228892,0x29024,0x1902609004]) else (if page<24 then [0x1902809004,0x1902c09004,0x1903409004,0x390a629084,0x390a829084,0x390ac29084,0x390b429084,0x29826,0xd82e0a826,0xb82a09806,0x1982e0a826,0xd82a09806,0x198360a826,0x1982a09806,0xd82e09806,0x198360b826] else (if page<25 then [0x1982e09806,0x1983609806,0x1250d42d0a42608c05,0x125194350b42909823,0x1251942d0a42608c05,0x125194350a42608c05,0x125194350b42608c05,0x2d8ae29886,0x398b62b8a6,0x398ae29886,0x398b629886,0x1a52d4ad2a4a628c85,0x1a5394b52b4a9298a3,0x1a5394ad2a4a628c85,0x1a5394b52a4a628c85,0x1a5394b52b4a628c85] else [0x2a028,0xe0300a828,0xc02a0a008,0x1a0300a828,0xe02a0a008,0x1a0380a828,0x1a02a0a008,0xe0300a008,0x1a0380c028,0x1a0300a008,0x1a0380a008,0x1270dc2f0a42808c07,0x12719c370bc290a023,0x12719c2f0a42808c07,0x12719c370a42808c07,0x12719c370bc2808c07]))) else (if page<28 then (if page<27 then [0x2e0b02a088,0x3a0b82c0a8,0x3a0b02a088,0x3a0b82a088,0x1a72dcaf2a4a828c87,0x1a739cb72bca92a0a3,0x1a739caf2a4a828c87,0x1a739cb72a4a828c87,0x1a739cb72bca828c87,0xc82a0a026,0xe82a0a026,0xa8280980a,0x1a82a0a026,0xc82a0a00a,0x1a8320a828,0xe82a0a00a] else [0x1a83a0a828,0x1a82a0a00a,0xc82a0980a,0x1a8320a826,0xe82a0980a,0x1a83a0a826,0x1a82a0980a,0x1a8320a80a,0x1a83a0a80a,0x1290e4310a82709409,0x1291a4390c42a09c25,0x1291a4310a82709409,0x1291a4390a82709409,0x1291a4390c42a09c09,0x1291a4390c42a09409,0x2b02c]) else (if page<29 then [0xf0300b82c,0x1b0300b82c,0x1b03c0b82c,0x1b03c0c02c,0x12b0ec2f0b42c08c0b,0x12b1ac2f0b42c08c0b,0x12b1ac3b0b42c08c0b,0x12b1ac3b0bc2c08c0b,0x2f0b02b8ac,0x3b0b02b8ac,0x3b0bc2b8ac,0x3b0bc2c0ac,0x1ab2ecaf2b4ac28c8b,0x1ab3acaf2b4ac28c8b,0x1ab3acbb2b4ac28c8b,0x1ab3acbb2bcac28c8b] else (if page<30 then [0x2b82e,0xc82e0b026,0xc82e0b00e,0xf82e0b026,0xb82c0980e,0x1b82e0b026,0xf82e0b00e,0x1b83e0b82c,0x1b82e0b00e,0xc82e0980e,0x1b8320b826,0x1b8320b80e,0xf82e0980e,0x1b83e0b826,0x1b82e0980e,0x1b83e0b80e] else [0x12d0f4310b82b0940d,0x12d1b43d0c42e0ac25,0x12d1b4310b82b0940d,0x12d1b43d0c42e0ac0d,0x12d1b43d0b82b0940d,0x12d1b43d0c42e0940d,0x2f8ae2b0a6,0x2b8ac2988e,0x3b8ae2b0a6,0x2f8ae2b08e,0x3b8be2b8ac,0x3b8ae2b08e,0x2f8ae2988e,0x3b8be2b8a6,0x3b8ae2988e,0x3b8be2b88e])))) else (if page<36 then (if page<33 then (if page<32 then [0x1ad2f4b12b8ab2948d,0x1ad3b4bd2c4ae2aca5,0x1ad3b4b12b8ab2948d,0x1ad3b4bd2c4ae2ac8d,0x1ad3b4bd2b8ab2948d,0x1ad3b4bd2c4ae2948d,0x2c030,0xc8300b028,0xc8300b010,0x1c0320c02c,0xc8300a010,0x1c0320c028,0x1c0320c010,0x100300b028,0xc02c0a010,0x1c0300b028] else [0x100300b010,0x1c0400c02c,0x1c0300b010,0x100300a010,0x1c0400c028,0x1c0300a010,0x1c0400c010,0x12f0fc310c02b09c0f,0x12f1bc3f0c4300ac27,0x12f1bc310c02b09c0f,0x12f1bc3f0c4300ac0f,0x12f1bc3f0c43009c0f,0x12f1bc3f0c02b09c0f,0x300b02b0a8,0x2c0ac2a090,0x3c0b02b0a8]) else (if page<34 then [0x300b02b090,0x3c0c02c0ac,0x3c0b02b090,0x300b02a090,0x3c0c02c0a8,0x3c0b02a090,0x3c0c02c090,0x1af2fcb12c0ab29c8f,0x1af3bcbf2c4b02aca7,0x1af3bcb12c0ab29c8f,0x1af3bcbf2c4b02ac8f,0x1af3bcbf2c4b029c8f,0x1af3bcbf2c0ab29c8f,0x108320c02e,0x108320c02a,0x108320c012] else (if page<35 then [0x1c8420c830,0x108320b82a,0x108320b812,0x1c8420c82e,0x108320a812,0x1c8420c82a,0x1c8420c812,0x1311c4320bc2d0a411,0x2d034,0xf0380d834,0x1d0380d834,0x1d03c0d834,0x1d03c0e034,0x1330ec370d43408c13,0x1331cc370d43408c13,0x1331cc3b0d43408c13] else [0x1331cc3b0dc3408c13,0x2f0b82d8b4,0x3d0b82d8b4,0x3d0bc2d8b4,0x3d0bc2e0b4,0x1b32ecb72d4b428c93,0x1b33ccb72d4b428c93,0x1b33ccbb2d4b428c93,0x1b33ccbb2dcb428c93,0x2d836,0x1d83a0d834,0xf8360d026,0xf8360d016,0x1d83e0d834,0xd83409816,0x1d8360d026]))) else (if page<39 then (if page<37 then [0x1d8360d016,0xe83609816,0x1d83a0d826,0x1d83a0d816,0xf83609816,0x1d83e0d826,0x1d83e0d816,0x1d83609816,0x1350f4390d83309415,0x1351d43d0e4360cc25,0x1351d43d0e4360cc15,0x1351d4390d83309415,0x1351d43d0d83309415,0x1351d43d0e43609415,0x2e8b62d0a6,0x2e8b62d096] else (if page<38 then [0x3d8ba2d8b4,0x2f8b62d0a6,0x2f8b62d096,0x3d8be2d8b4,0x2d8b429896,0x3d8b62d0a6,0x3d8b62d096,0x2e8b629896,0x3d8ba2d8a6,0x3d8ba2d896,0x2f8b629896,0x3d8be2d8a6,0x3d8be2d896,0x3d8b629896,0x1b52f4b92d8b329495,0x1b53d4bd2e4b62cca5] else [0x1b53d4bd2e4b62cc95,0x1b53d4b92d8b329495,0x1b53d4bd2d8b329495,0x1b53d4bd2e4b629495,0x2e038,0xe8380a018,0x1e03a0e028,0x1e03a0e018,0x100380d028,0x100380d018,0x1e0400e034,0xe0340a018,0x1e0380d028,0x1e0380d018,0x100380a018,0x1e0400e028])) else (if page<40 then [0x1e0400e018,0x1e0380a018,0x1370fc390e03309c17,0x1371dc3f0e4380cc27,0x1371dc3f0e4380cc17,0x1371dc390e03309c17,0x1371dc3f0e43809c17,0x1371dc3f0e03309c17,0x2e8b82d0a8,0x2e8b82d098,0x3e0ba2e0b4,0x2e8b82a098,0x3e0ba2e0a8,0x3e0ba2e098,0x300b82d0a8,0x300b82d098] else (if page<41 then [0x3e0c02e0b4,0x2e0b42a098,0x3e0b82d0a8,0x3e0b82d098,0x3e0c02e0a8,0x3e0c02e098,0x3e0b82a098,0x1b72fcb92e0b329c97,0x1b73dcbf2e4b82cca7,0x1b73dcbf2e4b82cc97,0x1b73dcb92e0b329c97,0x1b73dcbf2e4b829c97,0x1b73dcbf2e0b329c97,0x2e83a,0x1083a0e036,0x1083a0e02a] else [0x1083a0e01a,0x1e8420e838,0x1083a0d82a,0x1083a0d81a,0x1e8420e836,0x1083a0a81a,0x1e8420e82a,0x1e8420e81a,0x1391e43a0dc350a419,0x308ba2e0b6,0x308ba2e09a,0x3e8c22e8b8,0x308ba2d89a,0x3e8c22e8b6,0x3e8c22e89a,0x1b93e4ba2dcb52a499])))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then [0x2f03c,0xf83c0d01c,0xf83c0b01c,0x1f03e0f01c,0x1003c0d01c,0x1003c0b01c,0x1f0400f01c,0xf0340b01c,0x1f03c0d01c,0x1f03c0b01c,0x13b1ec3f0f43c0cc2b,0x2f8bc2d09c,0x2f8bc2b09c,0x3f0be2f09c,0x300bc2d09c,0x300bc2b09c] else [0x3f0c02f09c,0x2f0b42b09c,0x3f0bc2d09c,0x3f0bc2b09c,0x1bb3ecbf2f4bc2ccab,0x2f83e,0x1083e0f036,0x1083e0f02e,0x1f8420f83c,0x1083e0d82e,0x1083e0d81e,0x1f8420f836,0x1083e0b81e,0x1f8420f82e,0x1f8420f81e,0x13d1f43e0ec350b41d]) else (if page<45 then [0x308be2f0b6,0x308be2f0ae,0x3f8c22f8bc,0x308be2d8ae,0x308be2d89e,0x3f8c22f8b6,0x308be2b89e,0x3f8c22f8ae,0x3f8c22f89e,0x1bd3f4be2ecb52b49d,0x30040,0x108400f038,0x108400f030,0x200421003c,0x108400e030,0x108400e020] else (if page<46 then [0x2004210038,0x108400c020,0x2004210030,0x2004210020,0x13f1fc400ec370bc1f,0x308c02f0b8,0x308c02f0b0,0x400c2300bc,0x308c02e0b0,0x308c02e0a0,0x400c2300b8,0x308c02c0a0,0x400c2300b0,0x400c2300a0,0x1bf3fcc02ecb72bc9f,0x41] else [0xc1,0x421003e,0x421003a,0x4210032,0x4210022,0x8210840,0x420f83a,0x420f832,0x420f822,0x821083e,0x420e832,0x420e822,0x821083a,0x420c822,0x8210832,0x504811083f0f4390c421]))) else (if page<49 then (if page<48 then [0xc2300be,0xc2300ba,0xc2300a2,0x102308c0,0xc22f8ba,0xc22f8a2,0x102308be,0xc22e8a2,0x102308ba,0x102308a2,0x70501308bf2f4b92c4a1,0x31044,0x1904611004,0x1904811004,0x1904c11004,0x1905411004] else [0x390c631084,0x390c831084,0x390cc31084,0x390d431084,0x31846,0x1584e12846,0x1984e12846,0x1384a11806,0x1985612846,0x1584a11806,0x1984a11806,0x1985613846,0x1584e11806,0x1984e11806,0x1985611806,0x145194551344911843]) else (if page<50 then [0x1451544d1244610c05,0x1451944d1244610c05,0x145194551244610c05,0x145194551344610c05,0x358ce328c6,0x398ce328c6,0x338ca31886,0x398d6328c6,0x358ca31886,0x398ca31886,0x398d6338c6,0x358ce31886,0x398ce31886,0x398d631886,0x1c5394d5334c9318c3,0x1c5354cd324c630c85] else (if page<51 then [0x1c5394cd324c630c85,0x1c5394d5324c630c85,0x1c5394d5334c630c85,0x32048,0x1605012848,0x1a05012848,0x1404a12008,0x1a05812848,0x1604a12008,0x1a04a12008,0x1a05814048,0x1605012008,0x1a05012008,0x1a05812008,0x14719c5713c4912043,0x14715c4f1244810c07] else [0x14719c4f1244810c07,0x14719c571244810c07,0x14719c5713c4810c07,0x360d0328c8,0x3a0d0328c8,0x340ca32088,0x3a0d8328c8,0x360ca32088,0x3a0ca32088,0x3a0d8340c8,0x360d032088,0x3a0d032088,0x3a0d832088,0x1c739cd733cc9320c3,0x1c735ccf324c830c87,0x1c739ccf324c830c87])))) else (if page<57 then (if page<54 then (if page<53 then [0x1c739cd7324c830c87,0x1c739cd733cc830c87,0x3284a,0x1484a12046,0x1684a12046,0x1a84a12046,0x128481180a,0x1a85212848,0x1484a1200a,0x1a85a12848,0x1684a1200a,0x1a84a1200a,0x1a85212846,0x1484a1180a,0x1a85a12846,0x1684a1180a] else [0x1a84a1180a,0x1a8521280a,0x1a85a1280a,0x1491a4591444a11c45,0x149164511284711409,0x1491a4511284711409,0x1491a4591284711409,0x1491a4591444a11c09,0x1491a4591444a11409,0x348ca320c6,0x368ca320c6,0x3a8ca320c6,0x328c83188a,0x3a8d2328c8,0x348ca3208a,0x3a8da328c8]) else (if page<55 then [0x368ca3208a,0x3a8ca3208a,0x3a8d2328c6,0x348ca3188a,0x3a8da328c6,0x368ca3188a,0x3a8ca3188a,0x3a8d23288a,0x3a8da3288a,0x1c93a4d9344ca31cc5,0x1c9364d1328c731489,0x1c93a4d1328c731489,0x1c93a4d9328c731489,0x1c93a4d9344ca31c89,0x1c93a4d9344ca31489,0x3304c] else (if page<56 then [0x170501384c,0x1b0501384c,0x1b05c1384c,0x1b05c1404c,0x14b16c4f1344c10c0b,0x14b1ac4f1344c10c0b,0x14b1ac5b1344c10c0b,0x14b1ac5b13c4c10c0b,0x370d0338cc,0x3b0d0338cc,0x3b0dc338cc,0x3b0dc340cc,0x1cb36ccf334cc30c8b,0x1cb3accf334cc30c8b,0x1cb3acdb334cc30c8b,0x1cb3acdb33ccc30c8b] else [0x3384e,0x1484e1300e,0x1784e13046,0x1b84e13046,0x1384c1180e,0x1b85e1384c,0x1784e1300e,0x1b84e1300e,0x1b85213846,0x1484e1180e,0x1b8521380e,0x1b85e13846,0x1784e1180e,0x1b84e1180e,0x1b85e1380e,0x14d1b45d1444e12c45]))) else (if page<60 then (if page<58 then [0x14d174511384b1140d,0x14d1b4511384b1140d,0x14d1b45d1444e12c0d,0x14d1b45d1384b1140d,0x14d1b45d1444e1140d,0x378ce330c6,0x3b8ce330c6,0x338cc3188e,0x3b8de338cc,0x378ce3308e,0x3b8ce3308e,0x3b8d2338c6,0x348ce3188e,0x3b8de338c6,0x378ce3188e,0x3b8ce3188e] else (if page<59 then [0x3b8de3388e,0x1cd3b4dd344ce32cc5,0x1cd374d1338cb3148d,0x1cd3b4d1338cb3148d,0x1cd3b4dd344ce32c8d,0x1cd3b4dd338cb3148d,0x1cd3b4dd344ce3148d,0x34050,0x1485013048,0x1c0521404c,0x1485013010,0x1c05214048,0x1485012010,0x1c05214010,0x1805013048,0x1c05013048] else [0x1404c12010,0x1c0601404c,0x1805013010,0x1c05013010,0x1c06014048,0x1805012010,0x1c05012010,0x1c06014010,0x14f1bc5f1445012c47,0x14f17c511404b11c0f,0x14f1bc511404b11c0f,0x14f1bc5f1445012c0f,0x14f1bc5f1445011c0f,0x14f1bc5f1404b11c0f,0x348d032090,0x380d0330c8])) else (if page<61 then [0x3c0d0330c8,0x340cc32090,0x3c0e0340cc,0x380d033090,0x3c0d033090,0x3c0e0340c8,0x380d032090,0x3c0d032090,0x3c0e034090,0x1cf3bcdf344d032cc7,0x1cf37cd1340cb31c8f,0x1cf3bcd1340cb31c8f,0x1cf3bcdf344d032c8f,0x1cf3bcdf344d031c8f,0x1cf3bcdf340cb31c8f,0x34852] else (if page<62 then [0x188521404e,0x188521404a,0x1c86214850,0x1885214012,0x188521384a,0x1c8621484e,0x1885213812,0x1c8621484a,0x1885212812,0x1c86214812,0x1511c45213c4d12411,0x388d2340ce,0x388d2340ca,0x3c8e2348d0,0x388d234092,0x388d2338ca] else [0x3c8e2348ce,0x388d233892,0x3c8e2348ca,0x388d232892,0x3c8e234892,0x1d13c4d233ccd32491,0x35054,0x1705815854,0x1d05815854,0x1d05c15854,0x1d05c16054,0x15316c571545410c13,0x1531cc571545410c13,0x1531cc5b1545410c13,0x1531cc5b15c5410c13,0x370d8358d4]))))) else (if page<73 then (if page<68 then (if page<65 then (if page<64 then [0x3d0d8358d4,0x3d0dc358d4,0x3d0dc360d4,0x1d336cd7354d430c93,0x1d33ccd7354d430c93,0x1d33ccdb354d430c93,0x1d33ccdb35cd430c93,0x35856,0x1d85a15854,0x1685615016,0x1785615046,0x1d85e15854,0x1785615016,0x1d85615046,0x1585411816,0x1d85615016] else [0x1d85a15846,0x1685611816,0x1d85a15816,0x1d85e15846,0x1785611816,0x1d85e15816,0x1d85611816,0x1551d45d1645614c45,0x155174591585311415,0x1551d45d1645614c15,0x1551d4591585311415,0x1551d45d1585311415,0x1551d45d1645611415,0x378d6350c6,0x3d8de358d4,0x378d635096]) else (if page<66 then [0x3d8d6350c6,0x358d431896,0x3d8d635096,0x3d8da358c6,0x368d631896,0x3d8de358c6,0x378d631896,0x3d8de35896,0x3d8d631896,0x1d53d4dd364d634cc5,0x1d5374d9358d331495,0x1d53d4dd364d634c95,0x1d53d4d9358d331495,0x1d53d4dd358d331495,0x1d53d4dd364d631495,0x36058] else (if page<67 then [0x1685815048,0x1e05a16054,0x1685815018,0x1e05a16048,0x1685812018,0x1e05a16018,0x1805815048,0x1e06016054,0x1805815018,0x1e05815048,0x1605412018,0x1e05815018,0x1e06016048,0x1805812018,0x1e06016018,0x1e05812018] else [0x1571dc5f1645814c47,0x15717c591605311c17,0x1571dc5f1645814c17,0x1571dc591605311c17,0x1571dc5f1645811c17,0x1571dc5f1605311c17,0x368d8350c8,0x3e0da360c8,0x3e0da36098,0x380d8350c8,0x3e0e0360d4,0x380d835098,0x3e0d8350c8,0x360d432098,0x3e0d835098,0x3e0e0360c8]))) else (if page<70 then (if page<69 then [0x380d832098,0x3e0e036098,0x3e0d832098,0x1d73dcdf364d834cc7,0x1d737cd9360d331c97,0x1d73dcdf364d834c97,0x1d73dcd9360d331c97,0x1d73dcdf364d831c97,0x1d73dcdf360d331c97,0x3685a,0x1885a16056,0x1885a1604a,0x1e86216858,0x1885a1601a,0x1885a1584a,0x1e86216856] else [0x1885a1581a,0x1e8621684a,0x1885a1281a,0x1e8621681a,0x1591e45a15c5512419,0x388da360d6,0x388da360ca,0x3e8e2368d8,0x388da3609a,0x388da358ca,0x3e8e2368d6,0x388da3589a,0x3e8e2368ca,0x388da3289a,0x3e8e23689a,0x1d93e4da35cd532499]) else (if page<71 then [0x3705c,0x1785c1501c,0x1785c1301c,0x1f05e1701c,0x1805c1501c,0x1805c1301c,0x1f0601701c,0x170541301c,0x1f05c1501c,0x1f05c1301c,0x15b1ec5f1745c14c4b,0x378dc3509c,0x378dc3309c,0x3f0de3709c,0x380dc3509c,0x380dc3309c] else (if page<72 then [0x3f0e03709c,0x370d43309c,0x3f0dc3509c,0x3f0dc3309c,0x1db3ecdf374dc34ccb,0x3785e,0x1885e17056,0x1885e1704e,0x1f8621785c,0x1885e1584e,0x1f86217856,0x1885e1581e,0x1f8621784e,0x1885e1381e,0x1f8621781e,0x15d1f45e16c551341d] else [0x388de370d6,0x388de370ce,0x3f8e2378dc,0x388de358ce,0x3f8e2378d6,0x388de3589e,0x3f8e2378ce,0x388de3389e,0x3f8e23789e,0x3f8de358ce,0x1dd3f4de36cd53349d,0x38060,0x1886017058,0x1886017050,0x200621805c,0x1886016050])))) else (if page<78 then (if page<75 then (if page<74 then [0x2006218058,0x1886016020,0x2006218050,0x1886014020,0x2006218020,0x15f1fc6016c5713c1f,0x388e0370d8,0x388e0370d0,0x400e2380dc,0x388e0360d0,0x400e2380d8,0x388e0360a0,0x400e2380d0,0x388e0340a0,0x400e2380a0,0x1df3fce036cd733c9f] else [0x61,0xe1,0x621805e,0x621805a,0x6218052,0x8218860,0x6218022,0x621785a,0x6217852,0x821885e,0x6217822,0x6216852,0x821885a,0x6216822,0x8218852,0x6214822]) else (if page<76 then [0x8218822,0x584811885f1745914421,0xe2380de,0xe2380da,0xe2380d2,0x102388e0,0xe2380a2,0xe2378da,0xe2378d2,0x102388de,0xe2378a2,0xe2368d2,0x102388da,0xe2368a2,0x102388d2,0xe2348a2] else (if page<77 then [0x78501388df374d9344a1,0x63,0xe3,0x6819864,0x6c19864,0x7419864,0x6619044,0x6619024,0x6c1a064,0x741a064,0x6819044,0x6819024,0x741b064,0x6c19044,0x6c19024,0x7419044] else [0x7419024,0x58c731ac671946410c23,0xe8398e4,0xec398e4,0xf4398e4,0xe6390c4,0xe6390a4,0xec3a0e4,0xf43a0e4,0xe8390c4,0xe8390a4,0xf43b0e4,0xec390c4,0xec390a4,0xf4390c4,0xf4390a4]))) else (if page<81 then (if page<79 then [0x78cf33ace7394e430ca3,0x39866,0x1b86a19864,0x1d86a19864,0x1a86619046,0x1a86619026,0x1d86e19864,0x1b86619046,0x1b86619026,0x1d86619046,0x1d86619026,0x1986411826,0x1651d46d1a46611425,0x3b8ea398e4,0x3d8ea398e4,0x3a8e6390c6] else (if page<80 then [0x3a8e6390a6,0x3d8ee398e4,0x3b8e6390c6,0x3b8e6390a6,0x3d8e6390c6,0x3d8e6390a6,0x398e4318a6,0x1e53d4ed3a4e6314a5,0x3a068,0x1c06a1a064,0x1e06a1a064,0x1a86819048,0x1a86819028,0x1e0701a064,0x1c06819048,0x1c06819028] else [0x1e06819048,0x1e06819028,0x1a06412028,0x1671dc6f1a46811c27,0x3c0ea3a0e4,0x3e0ea3a0e4,0x3a8e8390c8,0x3a8e8390a8,0x3e0f03a0e4,0x3c0e8390c8,0x3c0e8390a8,0x3e0e8390c8,0x3e0e8390a8,0x3a0e4320a8,0x1e73dcef3a4e831ca7,0x3a86a])) else (if page<82 then [0x1e8721a868,0x1c86a1a04a,0x1c86a1a02a,0x1e86a1a04a,0x1e86a1a02a,0x1a8681282a,0x1e8721a866,0x1c86a1984a,0x1c86a1982a,0x1e86a1984a,0x1e86a1982a,0x1a8661282a,0x1e8721a84a,0x1e8721a82a,0x1c86a1282a,0x1e86a1282a] else (if page<83 then [0x1691e4711a86719449,0x1691e4711a86719429,0x1691c46a19c6512429,0x1691e46a19c6512429,0x1691e4711a86712429,0x1691e4711a86512429,0x3e8f23a8e8,0x3c8ea3a0ca,0x3e8ea3a0ca,0x3e8f23a8e6,0x3c8ea398ca,0x3e8ea398ca,0x3e8f23a8ca,0x1e93e4f13a8e7394c9,0x1e93e4f13a8e7394a9,0x1e93c4ea39ce5324a9] else [0x1e93e4ea39ce5324a9,0x1e93e4f13a8e7324a9,0x1e93e4f13a8e5324a9,0x3b06c,0x1c06e1b064,0x1f06e1b064,0x1b86c1904c,0x1b86c1902c,0x1f0701b064,0x1c06c1904c,0x1c06c1902c,0x1f06c1904c,0x1f06c1902c,0x1b0641302c,0x16b1ec6f1b46c12c2b,0x3c0ee3b0e4]))))))) else (if page<126 then (if page<105 then (if page<94 then (if page<89 then (if page<86 then (if page<85 then [0x3f0ee3b0e4,0x3b8ec390cc,0x3b8ec390ac,0x3f0f03b0e4,0x3c0ec390cc,0x3c0ec390ac,0x3f0ec390cc,0x3f0ec390ac,0x3b0e4330ac,0x1eb3ecef3b4ec32cab,0x3b86e,0x1f8721b86c,0x1c86e1b04e,0x1c86e1b02e,0x1f86e1b04e,0x1f86e1b02e] else [0x1b86c1382e,0x1f8721b866,0x1c86e1984e,0x1c86e1982e,0x1f8721b84e,0x1f8721b82e,0x1c86e1382e,0x1f86e1984e,0x1f86e1982e,0x1b8661382e,0x1f86e1382e,0x16d1f4711b86b1944d,0x16d1f4711b86b1942d,0x16d1c46e1ac651342d,0x16d1f4711b86b1342d,0x16d1f46e1ac651342d]) else (if page<87 then [0x16d1f4711b8651342d,0x3f8f23b8ec,0x3c8ee3b0ce,0x3c8ee3b0ae,0x3f8ee3b0ce,0x3f8ee3b0ae,0x3b8ec338ae,0x3f8f23b8e6,0x3c8ee398ce,0x3c8ee398ae,0x3f8f23b8ce,0x3f8f23b8ae,0x3c8ee338ae,0x3f8ee398ce,0x3f8ee398ae,0x3b8e6338ae] else (if page<88 then [0x3f8ee338ae,0x1ed3f4f13b8eb394cd,0x1ed3f4f13b8eb394ad,0x1ed3c4ee3ace5334ad,0x1ed3f4ee3ace5334ad,0x1ed3f4f13b8e5334ad,0x3c070,0x200721c06c,0x1c8701b050,0x1c8701b030,0x200721c068,0x1c8701a050,0x1c8701a030,0x200721c050,0x200721c030,0x1c87014030] else [0x200701b050,0x200701b030,0x1c06c14030,0x200701a050,0x200701a030,0x1c06814030,0x2007014030,0x16f1fc711c06b19c4f,0x16f1fc711c06b19c2f,0x16f1c4701ac6713c2f,0x16f1fc711c06b13c2f,0x16f1fc711c06713c2f,0x16f1fc701ac6713c2f,0x400f23c0ec,0x3c8f03b0d0,0x3c8f03b0b0]))) else (if page<91 then (if page<90 then [0x400f23c0e8,0x3c8f03a0d0,0x3c8f03a0b0,0x400f23c0d0,0x400f23c0b0,0x3c8f0340b0,0x400f03b0d0,0x400f03b0b0,0x3c0ec340b0,0x400f03a0d0,0x400f03a0b0,0x3c0e8340b0,0x400f0340b0,0x1ef3fcf13c0eb39ccf,0x1ef3fcf13c0eb39caf,0x1ef3c4f03ace733caf] else [0x1ef3fcf13c0eb33caf,0x1ef3fcf13c0e733caf,0x1ef3fcf03ace733caf,0x3c872,0x1c8701b86a,0x1c8701b852,0x1c8701b832,0x1c8701a852,0x1c8701a832,0x1c86e1a852,0x1c86e1a832,0x1c86e14832,0x1c86a14832,0x171204721bc6d1a451,0x171204721bc6d1a431,0x171204721bc6d14431]) else (if page<92 then [0x171204721bc6914431,0x171204721b46914431,0x3c8f03b8ea,0x3c8f03b8d2,0x3c8f03a8d2,0x3c8ee3a8d2,0x1f1404f23bced3a4d1,0x1f1404f23bced3a4b1,0x1f1404f23bced344b1,0x1f1404f23bce9344b1,0x1f1404f23b4e9344b1,0x3d074,0x1e0761d064,0x1f0761d064,0x1d87419054,0x1d87419034] else (if page<93 then [0x1f0781d064,0x1e07419054,0x1e07419034,0x1f07419054,0x1f07419034,0x1d06415034,0x1731ec771d47414c33,0x3e0f63d0e4,0x3f0f63d0e4,0x3d8f4390d4,0x3d8f4390b4,0x3f0f83d0e4,0x3e0f4390d4,0x3e0f4390b4,0x3f0f4390d4,0x3f0f4390b4] else [0x3d0e4350b4,0x1f33ecf73d4f434cb3,0x3d876,0x1f87a1d874,0x1e8761d056,0x1e8761d036,0x1f8761d056,0x1f8761d036,0x1d87415836,0x1f87a1d866,0x1f87a1d856,0x1f87a1d836,0x1e87619856,0x1e87619836,0x1e87615836,0x1f87619856])))) else (if page<99 then (if page<96 then (if page<95 then [0x1f87619836,0x1f87615836,0x1d86615836,0x1751f4791d87319455,0x1751f4791d87319435,0x1751f4791d87315435,0x1751e4761cc6515435,0x1751f4761cc6515435,0x1751f4791d86515435,0x3f8fa3d8f4,0x3e8f63d0d6,0x3e8f63d0b6,0x3f8f63d0d6,0x3f8f63d0b6,0x3d8f4358b6,0x3f8fa3d8e6] else [0x3f8fa3d8d6,0x3f8fa3d8b6,0x3e8f6398d6,0x3e8f6398b6,0x3e8f6358b6,0x3f8f6398d6,0x3f8f6398b6,0x3f8f6358b6,0x3d8e6358b6,0x1f53f4f93d8f3394d5,0x1f53f4f93d8f3394b5,0x1f53f4f93d8f3354b5,0x1f53e4f63cce5354b5,0x1f53f4f63cce5354b5,0x1f53f4f93d8e5354b5,0x3e078]) else (if page<97 then [0x2007a1e074,0x1e8781d058,0x1e8781d038,0x2007a1e068,0x2007a1e058,0x2007a1e038,0x1e8781a058,0x1e8781a038,0x1e87816038,0x200781d058,0x200781d038,0x1e07416038,0x200781a058,0x200781a038,0x2007816038,0x1e06816038] else (if page<98 then [0x1771fc791e07319c57,0x1771fc791e07319c37,0x1771fc791e07315c37,0x1771e4781cc6715c37,0x1771fc791e06715c37,0x1771fc781cc6715c37,0x400fa3e0f4,0x3e8f83d0d8,0x3e8f83d0b8,0x400fa3e0e8,0x400fa3e0d8,0x400fa3e0b8,0x3e8f83a0d8,0x3e8f83a0b8,0x3e8f8360b8,0x400f83d0d8] else [0x400f83d0b8,0x3e0f4360b8,0x400f83a0d8,0x400f83a0b8,0x400f8360b8,0x3e0e8360b8,0x1f73fcf93e0f339cd7,0x1f73fcf93e0f339cb7,0x1f73fcf93e0f335cb7,0x1f73e4f83cce735cb7,0x1f73fcf93e0e735cb7,0x1f73fcf83cce735cb7,0x3e87a,0x1e8781d86a,0x1e8781d85a,0x1e8781d83a]))) else (if page<102 then (if page<100 then [0x1e8781a85a,0x1e8781a83a,0x1e8781683a,0x1e8761a85a,0x1e8761a83a,0x1e8761683a,0x1e86a1683a,0x1792047a1dc751a459,0x1792047a1dc751a439,0x1792047a1dc7516439,0x1792047a1dc6916439,0x1792047a1d46916439,0x3e8f83d8ea,0x3e8f83d8da,0x3e8f83d8ba,0x3e8f83a8da] else (if page<101 then [0x3e8f83a8ba,0x3e8f8368ba,0x3e8f63a8da,0x3e8f63a8ba,0x3e8f6368ba,0x3e8ea368ba,0x1f9404fa3dcf53a4d9,0x1f9404fa3dcf53a4b9,0x1f9404fa3dcf5364b9,0x1f9404fa3dce9364b9,0x1f9404fa3d4e9364b9,0x3f07c,0x2007e1f074,0x2007e1f06c,0x2007e1f05c,0x2007e1f03c] else [0x1f87c1d05c,0x1f87c1d03c,0x1f87c1b05c,0x1f87c1b03c,0x2007c1d05c,0x2007c1d03c,0x2007c1b05c,0x2007c1b03c,0x17b1fc7d1f0731ac5b,0x17b1fc7d1f0731ac3b,0x17b1fc7d1f07316c3b,0x17b1fc7d1f06b16c3b,0x17b1f47c1cc6b16c3b,0x17b1fc7c1cc6b16c3b,0x400fe3f0f4,0x400fe3f0ec])) else (if page<103 then [0x400fe3f0dc,0x400fe3f0bc,0x3f8fc3d0dc,0x3f8fc3d0bc,0x3f8fc3b0dc,0x3f8fc3b0bc,0x400fc3d0dc,0x400fc3d0bc,0x400fc3b0dc,0x400fc3b0bc,0x1fb3fcfd3f0f33acdb,0x1fb3fcfd3f0f33acbb,0x1fb3fcfd3f0f336cbb,0x1fb3fcfd3f0eb36cbb,0x1fb3f4fc3cceb36cbb,0x1fb3fcfc3cceb36cbb] else (if page<104 then [0x3f87e,0x1f87c1d86e,0x1f87c1d85e,0x1f87c1d83e,0x1f87c1b85e,0x1f87c1b83e,0x1f87c1783e,0x1f8761b85e,0x1f8761b83e,0x1f8761783e,0x1f86e1783e,0x17d2047e1ec751b45d,0x17d2047e1ec751b43d,0x17d2047e1ec751743d,0x17d2047e1ec6d1743d,0x17d2047e1d46d1743d] else [0x3f8fc3d8ee,0x3f8fc3d8de,0x3f8fc3d8be,0x3f8fc3b8de,0x3f8fc3b8be,0x3f8fc378be,0x3f8f63b8de,0x3f8f63b8be,0x3f8f6378be,0x3f8ee378be,0x1fd404fe3ecf53b4dd,0x1fd404fe3ecf53b4bd,0x1fd404fe3ecf5374bd,0x1fd404fe3eced374bd,0x1fd3f8fb3d4ed374bd,0x1fd404fe3d4ed374bd]))))) else (if page<115 then (if page<110 then (if page<107 then (if page<106 then [0x40080,0x2007c1e070,0x2007c1e060,0x2007c1e040,0x2007c1c060,0x2007c1c040,0x2007c18040,0x200781c060,0x200781c040,0x2007818040,0x2007018040,0x17f204801ec771bc5f,0x17f204801ec771bc3f,0x17f204801ec7717c3f,0x17f204801ec6f17c3f,0x17f204801dc6f17c3f] else [0x400fc3e0f0,0x400fc3e0e0,0x400fc3e0c0,0x400fc3c0e0,0x400fc3c0c0,0x400fc380c0,0x400f83c0e0,0x400f83c0c0,0x400f8380c0,0x400f0380c0,0x1ff405003ecf73bcdf,0x1ff405003ecf73bcbf,0x1ff405003ecf737cbf,0x1ff405003ecef37cbf,0x1ff405003dcef37cbf,0x40882]) else (if page<108 then [0x2088018842,0x2087e18842,0x2087a18842,0x2087218842,0x40900388c2,0x408fe388c2,0x408fa388c2,0x408f2388c2,0x80d04,0x81a04,0x81d04,0x82a08,0x82d04,0x83a0c,0x83d04,0x84a10] else (if page<109 then [0x84d04,0x85a14,0x85d04,0x86a18,0x81506,0x81d06,0x82d06,0x83d06,0x84d06,0x85d06,0x80d08,0x82508,0x82d08,0x83d08,0x84d08,0x85d08] else [0x8150a,0x8250a,0x82d0a,0x83d0a,0x84d0a,0x85d0a,0x8150e,0x81d0e,0x8350e,0x83d0e,0x84d0e,0x85d0e,0x80d10,0x82510,0x83510,0x83d10]))) else (if page<112 then (if page<111 then [0x84d10,0x85d10,0x81512,0x82512,0x83512,0x83d12,0x84d12,0x85d12,0x81516,0x81d16,0x82d16,0x84516,0x84d16,0x85d16,0x80d18,0x82518] else [0x82d18,0x84518,0x84d18,0x85d18,0x8151a,0x8251a,0x82d1a,0x8451a,0x84d1a,0x85d1a,0x80d1c,0x81d1c,0x8351c,0x8451c,0x84d1c,0x85d1c]) else (if page<113 then [0x8151e,0x81d1e,0x8351e,0x8451e,0x84d1e,0x85d1e,0x80d20,0x82520,0x83520,0x84520,0x84d20,0x85d20,0x81526,0x81d26,0x82d26,0x83d26] else (if page<114 then [0x85526,0x85d26,0x80d28,0x82528,0x82d28,0x83d28,0x85528,0x85d28,0x8152a,0x8252a,0x82d2a,0x83d2a,0x8552a,0x85d2a,0x80d2c,0x81d2c] else [0x8352c,0x83d2c,0x8552c,0x85d2c,0x8152e,0x81d2e,0x8352e,0x83d2e,0x8552e,0x85d2e,0x80d30,0x82530,0x83530,0x83d30,0x85530,0x85d30])))) else (if page<120 then (if page<117 then (if page<116 then [0x81532,0x82532,0x83532,0x83d32,0x85532,0x85d32,0x80d34,0x81d34,0x82d34,0x84534,0x85534,0x85d34,0x81536,0x81d36,0x82d36,0x84536] else [0x85536,0x85d36,0x80d38,0x82538,0x82d38,0x84538,0x85538,0x85d38,0x8153a,0x82d3a,0x8453a,0x8553a,0x85d3a,0x80d3c,0x81d3c,0x8353c]) else (if page<118 then [0x8453c,0x8553c,0x85d3c,0x8153e,0x81d3e,0x8353e,0x8453e,0x8553e,0x85d3e,0x80d40,0x82540,0x83540,0x84540,0x85540,0x85d40,0x81542] else (if page<119 then [0x82542,0x83542,0x84542,0x85542,0x85d42,0x81546,0x81d46,0x82d46,0x83d46,0x84d46,0x86546,0x80d48,0x82548,0x82d48,0x83d48,0x84d48] else [0x86548,0x8154a,0x8254a,0x82d4a,0x83d4a,0x84d4a,0x8654a,0x80d4c,0x81d4c,0x8354c,0x83d4c,0x84d4c,0x8654c,0x8154e,0x81d4e,0x8354e]))) else (if page<123 then (if page<121 then [0x83d4e,0x84d4e,0x8654e,0x80d50,0x82550,0x83550,0x83d50,0x84d50,0x86550,0x81552,0x82552,0x83552,0x84d52,0x86552,0x80d54,0x81d54] else (if page<122 then [0x82d54,0x84554,0x84d54,0x86554,0x81556,0x81d56,0x82d56,0x84556,0x84d56,0x86556,0x80d58,0x82558,0x82d58,0x84558,0x84d58,0x86558] else [0x8155a,0x8255a,0x82d5a,0x8455a,0x84d5a,0x8655a,0x80d5c,0x81d5c,0x8355c,0x8455c,0x84d5c,0x8655c,0x8155e,0x81d5e,0x8355e,0x8455e])) else (if page<124 then [0x84d5e,0x8655e,0x80d60,0x82560,0x83560,0x84560,0x84d60,0x86560,0x81562,0x82562,0x83562,0x84562,0x84d62,0x86562,0x80d64,0x81d64] else (if page<125 then [0x82d64,0x83d64,0x85564,0x86564,0x81566,0x81d66,0x82d66,0x83d66,0x85566,0x86566,0x80d68,0x82568,0x82d68,0x83d68,0x85568,0x86568] else [0x8156a,0x8256a,0x82d6a,0x83d6a,0x8556a,0x8656a,0x80d6c,0x81d6c,0x8356c,0x83d6c,0x8556c,0x8656c,0x8156e,0x81d6e,0x8356e,0x83d6e])))))) else (if page<147 then (if page<136 then (if page<131 then (if page<128 then (if page<127 then [0x8556e,0x8656e,0x80d70,0x82570,0x83570,0x83d70,0x85570,0x86570,0x81572,0x82572,0x83572,0x83d72,0x85572,0x86572,0x80d74,0x81d74] else [0x82d74,0x84574,0x85574,0x86574,0x81576,0x81d76,0x82d76,0x84576,0x85576,0x86576,0x80d78,0x82578,0x82d78,0x84578,0x85578,0x86578]) else (if page<129 then [0x8157a,0x8257a,0x82d7a,0x8457a,0x8557a,0x8657a,0x80d7c,0x81d7c,0x8357c,0x8457c,0x8557c,0x8657c,0x8157e,0x81d7e,0x8357e,0x8457e] else (if page<130 then [0x8557e,0x8657e,0x80d80,0x82580,0x83580,0x84580,0x85580,0x86580,0x86d84,0x87a1c,0x87d84,0x88a20,0x88d84,0x89a24,0x89d84,0x8aa28] else [0x8ad84,0x8ba2c,0x8bd84,0x8ca30,0x87586,0x87d86,0x88d86,0x89d86,0x8ad86,0x8bd86,0x86d88,0x88588,0x88d88,0x89d88,0x8ad88,0x8bd88]))) else (if page<133 then (if page<132 then [0x8758a,0x8858a,0x88d8a,0x89d8a,0x8ad8a,0x8bd8a,0x8758e,0x87d8e,0x8958e,0x89d8e,0x8ad8e,0x8bd8e,0x86d90,0x88590,0x89590,0x89d90] else [0x8ad90,0x8bd90,0x87592,0x88592,0x89592,0x89d92,0x8ad92,0x8bd92,0x87596,0x87d96,0x88d96,0x8a596,0x8ad96,0x8bd96,0x86d98,0x88598]) else (if page<134 then [0x88d98,0x8a598,0x8ad98,0x8bd98,0x8759a,0x8859a,0x88d9a,0x8a59a,0x8ad9a,0x8bd9a,0x86d9c,0x87d9c,0x8959c,0x8a59c,0x8ad9c,0x8bd9c] else (if page<135 then [0x8759e,0x87d9e,0x8959e,0x8a59e,0x8ad9e,0x8bd9e,0x86da0,0x885a0,0x895a0,0x8a5a0,0x8ada0,0x8bda0,0x875a6,0x87da6,0x88da6,0x89da6] else [0x8b5a6,0x8bda6,0x86da8,0x885a8,0x88da8,0x89da8,0x8b5a8,0x8bda8,0x86dac,0x87dac,0x895ac,0x89dac,0x8b5ac,0x8bdac,0x875ae,0x87dae])))) else (if page<141 then (if page<138 then (if page<137 then [0x895ae,0x89dae,0x8b5ae,0x8bdae,0x86db0,0x885b0,0x895b0,0x89db0,0x8b5b0,0x8bdb0,0x86db4,0x87db4,0x88db4,0x8a5b4,0x8b5b4,0x8bdb4] else [0x875b6,0x87db6,0x88db6,0x8a5b6,0x8b5b6,0x8bdb6,0x86db8,0x885b8,0x88db8,0x8a5b8,0x8b5b8,0x8bdb8,0x885ba,0x88dba,0x8a5ba,0x8b5ba]) else (if page<139 then [0x8bdba,0x86dbc,0x87dbc,0x895bc,0x8a5bc,0x8b5bc,0x8bdbc,0x875be,0x87dbe,0x895be,0x8a5be,0x8b5be,0x8bdbe,0x86dc0,0x885c0,0x895c0] else (if page<140 then [0x8a5c0,0x8b5c0,0x8bdc0,0x875c2,0x885c2,0x895c2,0x8a5c2,0x8b5c2,0x8bdc2,0x875c6,0x87dc6,0x88dc6,0x89dc6,0x8adc6,0x8c5c6,0x86dc8] else [0x885c8,0x88dc8,0x89dc8,0x8adc8,0x8c5c8,0x875ca,0x885ca,0x88dca,0x89dca,0x8adca,0x8c5ca,0x86dcc,0x87dcc,0x895cc,0x89dcc,0x8adcc]))) else (if page<144 then (if page<142 then [0x8c5cc,0x875ce,0x87dce,0x895ce,0x89dce,0x8adce,0x8c5ce,0x86dd0,0x885d0,0x895d0,0x89dd0,0x8add0,0x8c5d0,0x875d2,0x885d2,0x895d2] else (if page<143 then [0x89dd2,0x8add2,0x86dd4,0x87dd4,0x88dd4,0x8a5d4,0x8add4,0x8c5d4,0x875d6,0x87dd6,0x88dd6,0x8a5d6,0x8add6,0x8c5d6,0x86dd8,0x885d8] else [0x88dd8,0x8a5d8,0x8add8,0x8c5d8,0x885da,0x88dda,0x8a5da,0x8adda,0x86ddc,0x87ddc,0x895dc,0x8a5dc,0x8addc,0x8c5dc,0x875de,0x87dde])) else (if page<145 then [0x895de,0x8a5de,0x8adde,0x8c5de,0x86de0,0x885e0,0x895e0,0x8a5e0,0x8ade0,0x8c5e0,0x875e2,0x885e2,0x895e2,0x8a5e2,0x8ade2,0x8c5e2] else (if page<146 then [0x86de4,0x87de4,0x88de4,0x89de4,0x8b5e4,0x8c5e4,0x87de6,0x88de6,0x89de6,0x8b5e6,0x8c5e6,0x86de8,0x885e8,0x88de8,0x89de8,0x8b5e8] else [0x8c5e8,0x875ea,0x885ea,0x88dea,0x89dea,0x8b5ea,0x8c5ea,0x86dec,0x87dec,0x895ec,0x89dec,0x8b5ec,0x8c5ec,0x875ee,0x87dee,0x895ee]))))) else (if page<157 then (if page<152 then (if page<149 then (if page<148 then [0x89dee,0x8b5ee,0x8c5ee,0x86df0,0x885f0,0x895f0,0x89df0,0x8b5f0,0x8c5f0,0x875f2,0x885f2,0x895f2,0x89df2,0x8b5f2,0x8c5f2,0x86df4] else [0x87df4,0x88df4,0x8a5f4,0x8b5f4,0x8c5f4,0x875f6,0x87df6,0x88df6,0x8a5f6,0x8b5f6,0x8c5f6,0x86df8,0x885f8,0x88df8,0x8a5f8,0x8b5f8]) else (if page<150 then [0x8c5f8,0x875fa,0x885fa,0x88dfa,0x8a5fa,0x8b5fa,0x8c5fa,0x86dfc,0x87dfc,0x895fc,0x8a5fc,0x8b5fc,0x8c5fc,0x875fe,0x87dfe,0x895fe] else (if page<151 then [0x8a5fe,0x8b5fe,0x8c5fe,0x86e00,0x88600,0x89600,0x8a600,0x8b600,0x8c600,0x910440c,0x9123011,0x500c,0x2500c,0x23014,0x2508c,0x990640c] else [0x9923019,0x900c,0x2900c,0x23024,0x2908c,0xa90a40c,0xa923029,0xad0b40c,0xad2302d,0xaf0bc0c,0xaf2302f,0xb50d40c,0xb523035,0xb70dc0c,0xb723037,0x1100c]))) else (if page<154 then (if page<153 then [0x3100c,0x23044,0x3108c,0xc91240c,0xc923049,0xcd1340c,0xcd2304d,0xcf13c0c,0xcf2304f,0xd51540c,0xd523055,0xd715c0c,0xd723057,0xf11c40c,0xf123071,0xf91e40c] else [0xf923079,0xfd1f40c,0xfd2307d,0xff1fc0c,0xff2307f,0x9105011,0x9424411,0x2649106411,0x9109011,0xa424411,0x2a4910a411,0x2b4910b411,0x2bc910bc11,0x2d4910d411,0x2dc910dc11,0x9111011]) else (if page<155 then [0xc424411,0x3249112411,0x3349113411,0x33c9113c11,0x3549115411,0x35c9115c11,0x3c4911c411,0x3e4911e411,0x3f4911f411,0x3fc911fc11,0x9906414,0x9925019,0x9014,0x29014,0x25024,0x29094] else (if page<156 then [0xa90a414,0xa925029,0xad0b414,0xad2502d,0xaf0bc14,0xaf2502f,0xb50d414,0xb525035,0xb70dc14,0xb725037,0x11014,0x31014,0x25044,0x31094,0xc912414,0xc925049] else [0xcd13414,0xcd2504d,0xcf13c14,0xcf2504f,0xd515414,0xd525055,0xd715c14,0xd725057,0xf11c414,0xf125071,0xf91e414,0xf925079,0xfd1f414,0xfd2507d,0xff1fc14,0xff2507f])))) else (if page<162 then (if page<159 then (if page<158 then [0x9909019,0xa426419,0x2a4990a419,0x2b4990b419,0x2bc990bc19,0x2d4990d419,0x2dc990dc19,0x9911019,0xc426419,0x3249912419,0x3349913419,0x33c9913c19,0x3549915419,0x35c9915c19,0x3c4991c419,0x3e4991e419] else [0x3f4991f419,0x3fc991fc19,0xa90a424,0xa929029,0xad0b424,0xad2902d,0xaf0bc24,0xaf2902f,0xb50d424,0xb529035,0xb70dc24,0xb729037,0x11024,0x31024,0x29044,0x310a4]) else (if page<160 then [0xc912424,0xc929049,0xcd13424,0xcd2904d,0xcf13c24,0xcf2904f,0xd515424,0xd529055,0xd715c24,0xd729057,0xf11c424,0xf129071,0xf91e424,0xf929079,0xfd1f424,0xfd2907d] else (if page<161 then [0xff1fc24,0xff2907f,0x2b4a90b429,0x2bca90bc29,0x2d4a90d429,0x2dca90dc29,0xa911029,0xc42a429,0x324a912429,0x334a913429,0x33ca913c29,0x354a915429,0x35ca915c29,0x3c4a91c429,0x3e4a91e429,0x3f4a91f429] else [0x3fca91fc29,0x2bcad0bc2d,0x2d4ad0d42d,0x2dcad0dc2d,0xad1102d,0xc42b42d,0x324ad1242d,0x334ad1342d,0x33cad13c2d,0x354ad1542d,0x35cad15c2d,0x3c4ad1c42d,0x3e4ad1e42d,0x3f4ad1f42d,0x3fcad1fc2d,0x2d4af0d42f]))) else (if page<165 then (if page<163 then [0x2dcaf0dc2f,0xaf1102f,0xc42bc2f,0x324af1242f,0x334af1342f,0x33caf13c2f,0x354af1542f,0x35caf15c2f,0x3c4af1c42f,0x3e4af1e42f,0x3f4af1f42f,0x3fcaf1fc2f,0x2dcb50dc35,0xb511035,0xc42d435,0x324b512435] else (if page<164 then [0x334b513435,0x33cb513c35,0x354b515435,0x35cb515c35,0x3c4b51c435,0x3e4b51e435,0x3f4b51f435,0x3fcb51fc35,0xb711037,0xc42dc37,0x324b712437,0x334b713437,0x33cb713c37,0x354b715437,0x35cb715c37,0x3c4b71c437] else [0x3e4b71e437,0x3f4b71f437,0x3fcb71fc37,0xc912444,0xc931049,0xcd13444,0xcd3104d,0xcf13c44,0xcf3104f,0xd515444,0xd531055,0xd715c44,0xd731057,0xf11c444,0xf131071,0xf91e444])) else (if page<166 then [0xf931079,0xfd1f444,0xfd3107d,0xff1fc44,0xff3107f,0x334c913449,0x33cc913c49,0x354c915449,0x35cc915c49,0x3c4c91c449,0x3e4c91e449,0x3f4c91f449,0x3fcc91fc49,0x33ccd13c4d,0x354cd1544d,0x35ccd15c4d] else (if page<167 then [0x3c4cd1c44d,0x3e4cd1e44d,0x3f4cd1f44d,0x3fccd1fc4d,0x354cf1544f,0x35ccf15c4f,0x3c4cf1c44f,0x3e4cf1e44f,0x3f4cf1f44f,0x3fccf1fc4f,0x35cd515c55,0x3c4d51c455,0x3e4d51e455,0x3f4d51f455,0x3fcd51fc55,0x3c4d71c457] else [0x3e4d71e457,0x3f4d71f457,0x3fcd71fc57,0x3e4f11e471,0x3f4f11f471,0x3fcf11fc71,0x3f4f91f479,0x3fcf91fc79,0x3fcfd1fc7d]))))))))
    let code := pg[k]?.getD 0
    ((List.range 8).foldl (fun (st : Nat × Nat) _ =>
      if st.1 == 0 then st else (st.1 >>> 10, st.2 ||| (1 <<< ((st.1 &&& 1023) - 1)))) (code, 0)).2)

theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e, pack_bit]
  intro e; obtain ⟨v, h⟩ := recover x b; rw [← h] at e ⊢; simp only [pack_bit] at e; rw [e]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg0 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 0 ≤ i) (hhi : i < 16) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pinC 0 0 (by decide))
  · exact (m.pinC 0 1 (by decide))
  · exact (m.upC 0 0 [1, 2] (by decide))
  · exact (m.upC 0 0 [1, 4] (by decide))
  · exact (m.upC 0 0 [1, 8] (by decide))
  · exact (m.upC 0 0 [1, 16] (by decide))
  · exact (m.upC 0 0 [1, 32] (by decide))
  · exact (m.upC 0 0 [2, 4] (by decide))
  · exact (m.upC 0 0 [2, 8] (by decide))
  · exact (m.upC 0 0 [2, 16] (by decide))
  · exact (m.upC 0 0 [2, 32] (by decide))
  · exact (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  · exact (m.upC 0 1 [1, 2] (by decide))
  · exact (m.upC 0 1 [1, 4] (by decide))
  · exact (m.upC 0 1 [1, 8] (by decide))
  · exact (m.upC 0 1 [1, 16] (by decide))

theorem pg1 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 16 ≤ i) (hhi : i < 32) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 0 1 [1, 32] (by decide))
  · exact (m.upC 0 1 [2, 4] (by decide))
  · exact (m.upC 0 1 [2, 8] (by decide))
  · exact (m.upC 0 1 [2, 16] (by decide))
  · exact (m.upC 0 1 [2, 32] (by decide))
  · exact (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  · exact (m.sepC 1 (by decide))
  · exact (m.upC 1 0 [0, 3, 5] (by decide))
  · exact (m.upC 1 0 [0, 3, 9] (by decide))
  · exact (m.upC 1 0 [0, 3, 17] (by decide))
  · exact (m.upC 1 0 [0, 3, 33] (by decide))
  · exact (m.upC 1 0 [0, 5, 9] (by decide))
  · exact (m.upC 1 0 [0, 5, 17] (by decide))
  · exact (m.upC 1 0 [0, 5, 33] (by decide))
  · exact (m.upC 1 0 [0, 9, 17] (by decide))
  · exact (m.upC 1 0 [0, 9, 33] (by decide))

theorem pg2 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 32 ≤ i) (hhi : i < 48) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 1 0 [0, 17, 33] (by decide))
  · exact (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  · exact (m.upC 1 1 [0, 3, 5] (by decide))
  · exact (m.upC 1 1 [0, 3, 9] (by decide))
  · exact (m.upC 1 1 [0, 3, 17] (by decide))
  · exact (m.upC 1 1 [0, 3, 33] (by decide))
  · exact (m.upC 1 1 [0, 5, 9] (by decide))
  · exact (m.upC 1 1 [0, 5, 17] (by decide))
  · exact (m.upC 1 1 [0, 5, 33] (by decide))
  · exact (m.upC 1 1 [0, 9, 17] (by decide))
  · exact (m.upC 1 1 [0, 9, 33] (by decide))
  · exact (m.upC 1 1 [0, 17, 33] (by decide))
  · exact (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  · exact (m.sepC 2 (by decide))
  · exact (m.upC 2 0 [3, 0, 6] (by decide))
  · exact (m.upC 2 0 [3, 0, 10] (by decide))

theorem pg3 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 48 ≤ i) (hhi : i < 64) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 2 0 [3, 0, 18] (by decide))
  · exact (m.upC 2 0 [3, 0, 34] (by decide))
  · exact (m.upC 2 0 [0, 6, 10] (by decide))
  · exact (m.upC 2 0 [0, 6, 18] (by decide))
  · exact (m.upC 2 0 [0, 6, 34] (by decide))
  · exact (m.upC 2 0 [0, 10, 18] (by decide))
  · exact (m.upC 2 0 [0, 10, 34] (by decide))
  · exact (m.upC 2 0 [0, 18, 34] (by decide))
  · exact (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  · exact (m.upC 2 1 [3, 0, 6] (by decide))
  · exact (m.upC 2 1 [3, 0, 10] (by decide))
  · exact (m.upC 2 1 [3, 0, 18] (by decide))
  · exact (m.upC 2 1 [3, 0, 34] (by decide))
  · exact (m.upC 2 1 [0, 6, 10] (by decide))
  · exact (m.upC 2 1 [0, 6, 18] (by decide))
  · exact (m.upC 2 1 [0, 6, 34] (by decide))

theorem pg4 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 64 ≤ i) (hhi : i < 80) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 2 1 [0, 10, 18] (by decide))
  · exact (m.upC 2 1 [0, 10, 34] (by decide))
  · exact (m.upC 2 1 [0, 18, 34] (by decide))
  · exact (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  · exact (m.sepC 3 (by decide))
  · exact (m.upC 3 0 [2, 7, 11] (by decide))
  · exact (m.upC 3 0 [2, 7, 19] (by decide))
  · exact (m.upC 3 0 [2, 7, 35] (by decide))
  · exact (m.upC 3 0 [2, 11, 19] (by decide))
  · exact (m.upC 3 0 [2, 11, 35] (by decide))
  · exact (m.upC 3 0 [2, 19, 35] (by decide))
  · exact (m.upC 3 0 [1, 7, 11] (by decide))
  · exact (m.upC 3 0 [1, 7, 19] (by decide))
  · exact (m.upC 3 0 [1, 7, 35] (by decide))
  · exact (m.upC 3 0 [1, 11, 19] (by decide))
  · exact (m.upC 3 0 [1, 11, 35] (by decide))

theorem pg5 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 80 ≤ i) (hhi : i < 96) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 3 0 [1, 19, 35] (by decide))
  · exact (m.upC 3 0 [7, 11, 19] (by decide))
  · exact (m.upC 3 0 [7, 11, 35] (by decide))
  · exact (m.upC 3 0 [7, 19, 35] (by decide))
  · exact (m.upC 3 0 [11, 19, 35] (by decide))
  · exact (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  · exact (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  · exact (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  · exact (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  · exact (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  · exact (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  · exact (m.upC 3 1 [2, 7, 11] (by decide))
  · exact (m.upC 3 1 [2, 7, 35] (by decide))
  · exact (m.upC 3 1 [2, 11, 35] (by decide))
  · exact (m.upC 3 1 [1, 7, 11] (by decide))
  · exact (m.upC 3 1 [1, 7, 35] (by decide))

theorem pg6 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 96 ≤ i) (hhi : i < 112) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 3 1 [1, 11, 35] (by decide))
  · exact (m.upC 3 1 [7, 11, 35] (by decide))
  · exact (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  · exact (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  · exact (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  · exact (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  · exact (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  · exact (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  · exact (m.sepC 4 (by decide))
  · exact (m.upC 4 0 [5, 0, 12] (by decide))
  · exact (m.upC 4 0 [6, 0, 12] (by decide))
  · exact (m.upC 4 0 [0, 12, 20] (by decide))
  · exact (m.upC 4 0 [0, 12, 36] (by decide))
  · exact (m.upC 4 1 [5, 0, 12] (by decide))
  · exact (m.upC 4 1 [6, 0, 12] (by decide))
  · exact (m.upC 4 1 [0, 12, 20] (by decide))

theorem pg7 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 112 ≤ i) (hhi : i < 128) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 4 1 [0, 12, 36] (by decide))
  · exact (m.sepC 5 (by decide))
  · exact (m.upC 5 0 [7, 1, 13] (by decide))
  · exact (m.upC 5 0 [7, 1, 21] (by decide))
  · exact (m.upC 5 0 [7, 1, 37] (by decide))
  · exact (m.upC 5 0 [7, 13, 21] (by decide))
  · exact (m.upC 5 0 [7, 13, 37] (by decide))
  · exact (m.upC 5 0 [7, 21, 37] (by decide))
  · exact (m.upC 5 0 [1, 13, 21] (by decide))
  · exact (m.upC 5 0 [1, 13, 37] (by decide))
  · exact (m.upC 5 0 [1, 21, 37] (by decide))
  · exact (m.upC 5 0 [13, 21, 37] (by decide))
  · exact (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  · exact (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  · exact (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  · exact (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))

theorem pg8 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 128 ≤ i) (hhi : i < 144) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  · exact (m.upC 5 1 [7, 1, 13] (by decide))
  · exact (m.upC 5 1 [7, 1, 21] (by decide))
  · exact (m.upC 5 1 [7, 1, 37] (by decide))
  · exact (m.upC 5 1 [7, 13, 21] (by decide))
  · exact (m.upC 5 1 [7, 13, 37] (by decide))
  · exact (m.upC 5 1 [7, 21, 37] (by decide))
  · exact (m.upC 5 1 [1, 13, 21] (by decide))
  · exact (m.upC 5 1 [1, 13, 37] (by decide))
  · exact (m.upC 5 1 [1, 21, 37] (by decide))
  · exact (m.upC 5 1 [13, 21, 37] (by decide))
  · exact (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  · exact (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  · exact (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  · exact (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  · exact (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))

theorem pg9 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 144 ≤ i) (hhi : i < 160) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 6 (by decide))
  · exact (m.upC 6 0 [7, 2, 14] (by decide))
  · exact (m.upC 6 0 [7, 2, 22] (by decide))
  · exact (m.upC 6 0 [7, 2, 38] (by decide))
  · exact (m.upC 6 0 [7, 14, 22] (by decide))
  · exact (m.upC 6 0 [7, 14, 38] (by decide))
  · exact (m.upC 6 0 [7, 22, 38] (by decide))
  · exact (m.upC 6 0 [2, 14, 22] (by decide))
  · exact (m.upC 6 0 [2, 14, 38] (by decide))
  · exact (m.upC 6 0 [2, 22, 38] (by decide))
  · exact (m.upC 6 0 [14, 22, 38] (by decide))
  · exact (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  · exact (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  · exact (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  · exact (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  · exact (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))

theorem pg10 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 160 ≤ i) (hhi : i < 176) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 6 1 [7, 2, 14] (by decide))
  · exact (m.upC 6 1 [7, 2, 22] (by decide))
  · exact (m.upC 6 1 [7, 2, 38] (by decide))
  · exact (m.upC 6 1 [7, 14, 22] (by decide))
  · exact (m.upC 6 1 [7, 14, 38] (by decide))
  · exact (m.upC 6 1 [7, 22, 38] (by decide))
  · exact (m.upC 6 1 [2, 14, 22] (by decide))
  · exact (m.upC 6 1 [2, 14, 38] (by decide))
  · exact (m.upC 6 1 [2, 22, 38] (by decide))
  · exact (m.upC 6 1 [14, 22, 38] (by decide))
  · exact (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  · exact (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  · exact (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  · exact (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  · exact (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  · exact (m.sepC 7 (by decide))

theorem pg11 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 176 ≤ i) (hhi : i < 192) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 7 0 [6, 5, 3] (by decide))
  · exact (m.upC 7 0 [6, 5, 23] (by decide))
  · exact (m.upC 7 0 [6, 5, 39] (by decide))
  · exact (m.upC 7 0 [6, 3, 23] (by decide))
  · exact (m.upC 7 0 [6, 3, 39] (by decide))
  · exact (m.upC 7 0 [6, 23, 39] (by decide))
  · exact (m.upC 7 0 [5, 3, 23] (by decide))
  · exact (m.upC 7 0 [5, 3, 39] (by decide))
  · exact (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  · exact (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  · exact (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  · exact (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  · exact (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  · exact (m.upC 7 1 [6, 5, 3] (by decide))
  · exact (m.upC 7 1 [6, 5, 39] (by decide))
  · exact (m.upC 7 1 [6, 3, 39] (by decide))

theorem pg12 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 192 ≤ i) (hhi : i < 208) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  · exact (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  · exact (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  · exact (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  · exact (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  · exact (m.sepC 8 (by decide))
  · exact (m.upC 8 0 [9, 12, 0] (by decide))
  · exact (m.upC 8 0 [10, 12, 0] (by decide))
  · exact (m.upC 8 0 [12, 0, 24] (by decide))
  · exact (m.upC 8 0 [12, 0, 40] (by decide))
  · exact (m.upC 8 1 [9, 12, 0] (by decide))
  · exact (m.upC 8 1 [10, 12, 0] (by decide))
  · exact (m.upC 8 1 [12, 0, 24] (by decide))
  · exact (m.upC 8 1 [12, 0, 40] (by decide))
  · exact (m.sepC 9 (by decide))
  · exact (m.upC 9 0 [11, 13, 1] (by decide))

theorem pg13 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 208 ≤ i) (hhi : i < 224) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 9 0 [11, 13, 25] (by decide))
  · exact (m.upC 9 0 [11, 13, 41] (by decide))
  · exact (m.upC 9 0 [11, 1, 25] (by decide))
  · exact (m.upC 9 0 [11, 1, 41] (by decide))
  · exact (m.upC 9 0 [11, 25, 41] (by decide))
  · exact (m.upC 9 0 [13, 1, 25] (by decide))
  · exact (m.upC 9 0 [13, 1, 41] (by decide))
  · exact (m.upC 9 0 [13, 25, 41] (by decide))
  · exact (m.upC 9 0 [1, 25, 41] (by decide))
  · exact (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  · exact (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  · exact (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  · exact (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  · exact (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  · exact (m.upC 9 1 [11, 13, 1] (by decide))
  · exact (m.upC 9 1 [11, 13, 25] (by decide))

theorem pg14 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 224 ≤ i) (hhi : i < 240) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 9 1 [11, 13, 41] (by decide))
  · exact (m.upC 9 1 [11, 1, 25] (by decide))
  · exact (m.upC 9 1 [11, 1, 41] (by decide))
  · exact (m.upC 9 1 [11, 25, 41] (by decide))
  · exact (m.upC 9 1 [13, 1, 25] (by decide))
  · exact (m.upC 9 1 [13, 1, 41] (by decide))
  · exact (m.upC 9 1 [13, 25, 41] (by decide))
  · exact (m.upC 9 1 [1, 25, 41] (by decide))
  · exact (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  · exact (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  · exact (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  · exact (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  · exact (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  · exact (m.sepC 10 (by decide))
  · exact (m.upC 10 0 [11, 14, 2] (by decide))
  · exact (m.upC 10 0 [11, 14, 26] (by decide))

theorem pg15 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 240 ≤ i) (hhi : i < 256) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 ∨ i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 10 0 [11, 14, 42] (by decide))
  · exact (m.upC 10 0 [11, 2, 26] (by decide))
  · exact (m.upC 10 0 [11, 2, 42] (by decide))
  · exact (m.upC 10 0 [11, 26, 42] (by decide))
  · exact (m.upC 10 0 [14, 2, 26] (by decide))
  · exact (m.upC 10 0 [14, 2, 42] (by decide))
  · exact (m.upC 10 0 [14, 26, 42] (by decide))
  · exact (m.upC 10 0 [2, 26, 42] (by decide))
  · exact (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  · exact (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  · exact (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  · exact (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  · exact (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  · exact (m.upC 10 1 [11, 14, 2] (by decide))
  · exact (m.upC 10 1 [11, 14, 26] (by decide))
  · exact (m.upC 10 1 [11, 14, 42] (by decide))

theorem pg16 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 256 ≤ i) (hhi : i < 272) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 10 1 [11, 2, 26] (by decide))
  · exact (m.upC 10 1 [11, 2, 42] (by decide))
  · exact (m.upC 10 1 [11, 26, 42] (by decide))
  · exact (m.upC 10 1 [14, 2, 26] (by decide))
  · exact (m.upC 10 1 [14, 2, 42] (by decide))
  · exact (m.upC 10 1 [14, 26, 42] (by decide))
  · exact (m.upC 10 1 [2, 26, 42] (by decide))
  · exact (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  · exact (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  · exact (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  · exact (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  · exact (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  · exact (m.sepC 11 (by decide))
  · exact (m.upC 11 0 [10, 9, 3] (by decide))
  · exact (m.upC 11 0 [10, 9, 27] (by decide))
  · exact (m.upC 11 0 [10, 9, 43] (by decide))

theorem pg17 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 272 ≤ i) (hhi : i < 288) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 11 0 [10, 3, 43] (by decide))
  · exact (m.upC 11 0 [10, 27, 43] (by decide))
  · exact (m.upC 11 0 [9, 3, 27] (by decide))
  · exact (m.upC 11 0 [9, 3, 43] (by decide))
  · exact (m.upC 11 0 [3, 27, 43] (by decide))
  · exact (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  · exact (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  · exact (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  · exact (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  · exact (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  · exact (m.upC 11 1 [10, 9, 3] (by decide))
  · exact (m.upC 11 1 [10, 9, 27] (by decide))
  · exact (m.upC 11 1 [10, 9, 43] (by decide))
  · exact (m.upC 11 1 [10, 3, 27] (by decide))
  · exact (m.upC 11 1 [10, 3, 43] (by decide))
  · exact (m.upC 11 1 [9, 3, 27] (by decide))

theorem pg18 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 288 ≤ i) (hhi : i < 304) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 11 1 [9, 3, 43] (by decide))
  · exact (m.upC 11 1 [3, 27, 43] (by decide))
  · exact (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  · exact (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  · exact (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  · exact (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  · exact (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  · exact (m.pinC 12 0 (by decide))
  · exact (m.pinC 12 1 (by decide))
  · exact (m.upC 12 0 [13, 14] (by decide))
  · exact (m.upC 12 0 [13, 8] (by decide))
  · exact (m.upC 12 0 [13, 4] (by decide))
  · exact (m.upC 12 0 [13, 28] (by decide))
  · exact (m.upC 12 0 [13, 44] (by decide))
  · exact (m.upC 12 0 [14, 8] (by decide))
  · exact (m.upC 12 0 [14, 4] (by decide))

theorem pg19 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 304 ≤ i) (hhi : i < 320) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 12 0 [14, 28] (by decide))
  · exact (m.upC 12 0 [14, 44] (by decide))
  · exact (m.upC 12 0 [8, 28] (by decide))
  · exact (m.upC 12 0 [8, 44] (by decide))
  · exact (m.upC 12 0 [4, 28] (by decide))
  · exact (m.upC 12 0 [4, 44] (by decide))
  · exact (m.upC 12 0 [28, 44] (by decide))
  · exact (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))
  · exact (m.upC 12 1 [13, 14] (by decide))
  · exact (m.upC 12 1 [13, 8] (by decide))
  · exact (m.upC 12 1 [13, 4] (by decide))
  · exact (m.upC 12 1 [13, 28] (by decide))
  · exact (m.upC 12 1 [13, 44] (by decide))
  · exact (m.upC 12 1 [14, 8] (by decide))
  · exact (m.upC 12 1 [14, 4] (by decide))
  · exact (m.upC 12 1 [14, 28] (by decide))

theorem pg20 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 320 ≤ i) (hhi : i < 336) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 320 ∨ i = 321 ∨ i = 322 ∨ i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 ∨ i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 12 1 [14, 44] (by decide))
  · exact (m.upC 12 1 [8, 28] (by decide))
  · exact (m.upC 12 1 [8, 44] (by decide))
  · exact (m.upC 12 1 [4, 28] (by decide))
  · exact (m.upC 12 1 [4, 44] (by decide))
  · exact (m.upC 12 1 [28, 44] (by decide))
  · exact (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))
  · exact (m.sepC 13 (by decide))
  · exact (m.upC 13 0 [12, 9, 5] (by decide))
  · exact (m.upC 13 0 [12, 9, 29] (by decide))
  · exact (m.upC 13 0 [12, 9, 45] (by decide))
  · exact (m.upC 13 0 [12, 5, 29] (by decide))
  · exact (m.upC 13 0 [12, 5, 45] (by decide))
  · exact (m.upC 13 0 [12, 29, 45] (by decide))
  · exact (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  · exact (m.upC 13 1 [12, 9, 5] (by decide))

theorem pg21 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 336 ≤ i) (hhi : i < 352) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 ∨ i = 340 ∨ i = 341 ∨ i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 ∨ i = 350 ∨ i = 351 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 13 1 [12, 9, 29] (by decide))
  · exact (m.upC 13 1 [12, 9, 45] (by decide))
  · exact (m.upC 13 1 [12, 5, 29] (by decide))
  · exact (m.upC 13 1 [12, 5, 45] (by decide))
  · exact (m.upC 13 1 [12, 29, 45] (by decide))
  · exact (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  · exact (m.sepC 14 (by decide))
  · exact (m.upC 14 0 [12, 10, 6] (by decide))
  · exact (m.upC 14 0 [12, 10, 30] (by decide))
  · exact (m.upC 14 0 [12, 10, 46] (by decide))
  · exact (m.upC 14 0 [12, 6, 30] (by decide))
  · exact (m.upC 14 0 [12, 6, 46] (by decide))
  · exact (m.upC 14 0 [12, 30, 46] (by decide))
  · exact (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  · exact (m.upC 14 1 [12, 10, 6] (by decide))
  · exact (m.upC 14 1 [12, 10, 30] (by decide))

theorem pg22 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 352 ≤ i) (hhi : i < 368) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 ∨ i = 360 ∨ i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 14 1 [12, 10, 46] (by decide))
  · exact (m.upC 14 1 [12, 6, 30] (by decide))
  · exact (m.upC 14 1 [12, 6, 46] (by decide))
  · exact (m.upC 14 1 [12, 30, 46] (by decide))
  · exact (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  · exact (m.sepC 15 (by decide))
  · exact (m.upC 15 0 [14, 31, 47] (by decide))
  · exact (m.upC 15 0 [13, 31, 47] (by decide))
  · exact (m.upC 15 0 [11, 31, 47] (by decide))
  · exact (m.upC 15 0 [7, 31, 47] (by decide))
  · exact (m.upC 15 1 [14, 31, 47] (by decide))
  · exact (m.upC 15 1 [13, 31, 47] (by decide))
  · exact (m.upC 15 1 [11, 31, 47] (by decide))
  · exact (m.upC 15 1 [7, 31, 47] (by decide))
  · exact (m.sepC 16 (by decide))
  · exact (m.upC 16 0 [17, 0, 48] (by decide))

theorem pg23 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 368 ≤ i) (hhi : i < 384) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 368 ∨ i = 369 ∨ i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 ∨ i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 16 0 [18, 0, 48] (by decide))
  · exact (m.upC 16 0 [20, 0, 48] (by decide))
  · exact (m.upC 16 0 [24, 0, 48] (by decide))
  · exact (m.upC 16 1 [17, 0, 48] (by decide))
  · exact (m.upC 16 1 [18, 0, 48] (by decide))
  · exact (m.upC 16 1 [20, 0, 48] (by decide))
  · exact (m.upC 16 1 [24, 0, 48] (by decide))
  · exact (m.sepC 17 (by decide))
  · exact (m.upC 17 0 [19, 21, 25] (by decide))
  · exact (m.upC 17 0 [19, 21, 1] (by decide))
  · exact (m.upC 17 0 [19, 21, 49] (by decide))
  · exact (m.upC 17 0 [19, 25, 1] (by decide))
  · exact (m.upC 17 0 [19, 25, 49] (by decide))
  · exact (m.upC 17 0 [19, 1, 49] (by decide))
  · exact (m.upC 17 0 [21, 25, 1] (by decide))
  · exact (m.upC 17 0 [21, 25, 49] (by decide))

theorem pg24 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 384 ≤ i) (hhi : i < 400) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 ∨ i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 ∨ i = 399 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 17 0 [21, 1, 49] (by decide))
  · exact (m.upC 17 0 [25, 1, 49] (by decide))
  · exact (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  · exact (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  · exact (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  · exact (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  · exact (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  · exact (m.upC 17 1 [21, 25, 1] (by decide))
  · exact (m.upC 17 1 [21, 25, 49] (by decide))
  · exact (m.upC 17 1 [21, 1, 49] (by decide))
  · exact (m.upC 17 1 [25, 1, 49] (by decide))
  · exact (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  · exact (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  · exact (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  · exact (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  · exact (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))

theorem pg25 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 400 ≤ i) (hhi : i < 416) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 ∨ i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 18 (by decide))
  · exact (m.upC 18 0 [19, 22, 26] (by decide))
  · exact (m.upC 18 0 [19, 22, 2] (by decide))
  · exact (m.upC 18 0 [19, 22, 50] (by decide))
  · exact (m.upC 18 0 [19, 26, 2] (by decide))
  · exact (m.upC 18 0 [19, 26, 50] (by decide))
  · exact (m.upC 18 0 [19, 2, 50] (by decide))
  · exact (m.upC 18 0 [22, 26, 2] (by decide))
  · exact (m.upC 18 0 [22, 26, 50] (by decide))
  · exact (m.upC 18 0 [22, 2, 50] (by decide))
  · exact (m.upC 18 0 [26, 2, 50] (by decide))
  · exact (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  · exact (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  · exact (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  · exact (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  · exact (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))

theorem pg26 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 416 ≤ i) (hhi : i < 432) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 416 ∨ i = 417 ∨ i = 418 ∨ i = 419 ∨ i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 ∨ i = 430 ∨ i = 431 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 18 1 [22, 26, 2] (by decide))
  · exact (m.upC 18 1 [22, 26, 50] (by decide))
  · exact (m.upC 18 1 [22, 2, 50] (by decide))
  · exact (m.upC 18 1 [26, 2, 50] (by decide))
  · exact (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  · exact (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  · exact (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  · exact (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  · exact (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  · exact (m.upC 19 0 [18, 17, 23] (by decide))
  · exact (m.upC 19 0 [18, 17, 27] (by decide))
  · exact (m.upC 19 0 [18, 17, 3] (by decide))
  · exact (m.upC 19 0 [18, 17, 51] (by decide))
  · exact (m.upC 19 0 [18, 23, 3] (by decide))
  · exact (m.upC 19 0 [18, 23, 51] (by decide))
  · exact (m.upC 19 0 [18, 27, 3] (by decide))

theorem pg27 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 432 ≤ i) (hhi : i < 448) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 ∨ i = 437 ∨ i = 438 ∨ i = 439 ∨ i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 19 0 [18, 27, 51] (by decide))
  · exact (m.upC 19 0 [18, 3, 51] (by decide))
  · exact (m.upC 19 0 [17, 23, 3] (by decide))
  · exact (m.upC 19 0 [17, 23, 51] (by decide))
  · exact (m.upC 19 0 [17, 27, 3] (by decide))
  · exact (m.upC 19 0 [17, 27, 51] (by decide))
  · exact (m.upC 19 0 [17, 3, 51] (by decide))
  · exact (m.upC 19 0 [23, 3, 51] (by decide))
  · exact (m.upC 19 0 [27, 3, 51] (by decide))
  · exact (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  · exact (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  · exact (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  · exact (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  · exact (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  · exact (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  · exact (m.sepC 20 (by decide))

theorem pg28 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 448 ≤ i) (hhi : i < 464) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 448 ∨ i = 449 ∨ i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 ∨ i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 ∨ i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 20 0 [21, 22, 28] (by decide))
  · exact (m.upC 20 0 [21, 22, 52] (by decide))
  · exact (m.upC 20 0 [21, 28, 52] (by decide))
  · exact (m.upC 20 0 [22, 28, 52] (by decide))
  · exact (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  · exact (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  · exact (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  · exact (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  · exact (m.upC 20 1 [21, 22, 28] (by decide))
  · exact (m.upC 20 1 [21, 22, 52] (by decide))
  · exact (m.upC 20 1 [21, 28, 52] (by decide))
  · exact (m.upC 20 1 [22, 28, 52] (by decide))
  · exact (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  · exact (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  · exact (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  · exact (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))

theorem pg29 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 464 ≤ i) (hhi : i < 480) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 ∨ i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 ∨ i = 475 ∨ i = 476 ∨ i = 477 ∨ i = 478 ∨ i = 479 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 21 (by decide))
  · exact (m.upC 21 0 [20, 23, 17] (by decide))
  · exact (m.upC 21 0 [20, 23, 5] (by decide))
  · exact (m.upC 21 0 [20, 17, 29] (by decide))
  · exact (m.upC 21 0 [20, 17, 5] (by decide))
  · exact (m.upC 21 0 [20, 17, 53] (by decide))
  · exact (m.upC 21 0 [20, 29, 5] (by decide))
  · exact (m.upC 21 0 [20, 29, 53] (by decide))
  · exact (m.upC 21 0 [20, 5, 53] (by decide))
  · exact (m.upC 21 0 [23, 17, 5] (by decide))
  · exact (m.upC 21 0 [23, 17, 53] (by decide))
  · exact (m.upC 21 0 [23, 5, 53] (by decide))
  · exact (m.upC 21 0 [17, 29, 5] (by decide))
  · exact (m.upC 21 0 [17, 29, 53] (by decide))
  · exact (m.upC 21 0 [17, 5, 53] (by decide))
  · exact (m.upC 21 0 [29, 5, 53] (by decide))

theorem pg30 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 480 ≤ i) (hhi : i < 496) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 480 ∨ i = 481 ∨ i = 482 ∨ i = 483 ∨ i = 484 ∨ i = 485 ∨ i = 486 ∨ i = 487 ∨ i = 488 ∨ i = 489 ∨ i = 490 ∨ i = 491 ∨ i = 492 ∨ i = 493 ∨ i = 494 ∨ i = 495 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  · exact (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  · exact (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  · exact (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  · exact (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  · exact (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  · exact (m.upC 21 1 [20, 17, 29] (by decide))
  · exact (m.upC 21 1 [20, 17, 5] (by decide))
  · exact (m.upC 21 1 [20, 17, 53] (by decide))
  · exact (m.upC 21 1 [20, 29, 5] (by decide))
  · exact (m.upC 21 1 [20, 29, 53] (by decide))
  · exact (m.upC 21 1 [20, 5, 53] (by decide))
  · exact (m.upC 21 1 [17, 29, 5] (by decide))
  · exact (m.upC 21 1 [17, 29, 53] (by decide))
  · exact (m.upC 21 1 [17, 5, 53] (by decide))
  · exact (m.upC 21 1 [29, 5, 53] (by decide))

theorem pg31 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 496 ≤ i) (hhi : i < 512) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 496 ∨ i = 497 ∨ i = 498 ∨ i = 499 ∨ i = 500 ∨ i = 501 ∨ i = 502 ∨ i = 503 ∨ i = 504 ∨ i = 505 ∨ i = 506 ∨ i = 507 ∨ i = 508 ∨ i = 509 ∨ i = 510 ∨ i = 511 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  · exact (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  · exact (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  · exact (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  · exact (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  · exact (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  · exact (m.sepC 22 (by decide))
  · exact (m.upC 22 0 [23, 20, 18] (by decide))
  · exact (m.upC 22 0 [23, 20, 6] (by decide))
  · exact (m.upC 22 0 [23, 20, 54] (by decide))
  · exact (m.upC 22 0 [23, 18, 6] (by decide))
  · exact (m.upC 22 0 [23, 18, 54] (by decide))
  · exact (m.upC 22 0 [23, 6, 54] (by decide))
  · exact (m.upC 22 0 [20, 18, 30] (by decide))
  · exact (m.upC 22 0 [20, 18, 6] (by decide))
  · exact (m.upC 22 0 [20, 18, 54] (by decide))

theorem pg32 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 512 ≤ i) (hhi : i < 528) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 512 ∨ i = 513 ∨ i = 514 ∨ i = 515 ∨ i = 516 ∨ i = 517 ∨ i = 518 ∨ i = 519 ∨ i = 520 ∨ i = 521 ∨ i = 522 ∨ i = 523 ∨ i = 524 ∨ i = 525 ∨ i = 526 ∨ i = 527 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 22 0 [20, 30, 6] (by decide))
  · exact (m.upC 22 0 [20, 30, 54] (by decide))
  · exact (m.upC 22 0 [20, 6, 54] (by decide))
  · exact (m.upC 22 0 [18, 30, 6] (by decide))
  · exact (m.upC 22 0 [18, 30, 54] (by decide))
  · exact (m.upC 22 0 [18, 6, 54] (by decide))
  · exact (m.upC 22 0 [30, 6, 54] (by decide))
  · exact (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  · exact (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  · exact (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  · exact (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  · exact (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  · exact (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  · exact (m.upC 22 1 [20, 18, 30] (by decide))
  · exact (m.upC 22 1 [20, 18, 6] (by decide))
  · exact (m.upC 22 1 [20, 18, 54] (by decide))

theorem pg33 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 528 ≤ i) (hhi : i < 544) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 528 ∨ i = 529 ∨ i = 530 ∨ i = 531 ∨ i = 532 ∨ i = 533 ∨ i = 534 ∨ i = 535 ∨ i = 536 ∨ i = 537 ∨ i = 538 ∨ i = 539 ∨ i = 540 ∨ i = 541 ∨ i = 542 ∨ i = 543 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 22 1 [20, 30, 6] (by decide))
  · exact (m.upC 22 1 [20, 30, 54] (by decide))
  · exact (m.upC 22 1 [20, 6, 54] (by decide))
  · exact (m.upC 22 1 [18, 30, 6] (by decide))
  · exact (m.upC 22 1 [18, 30, 54] (by decide))
  · exact (m.upC 22 1 [18, 6, 54] (by decide))
  · exact (m.upC 22 1 [30, 6, 54] (by decide))
  · exact (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  · exact (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  · exact (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  · exact (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  · exact (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  · exact (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  · exact (m.upC 23 0 [22, 21, 31] (by decide))
  · exact (m.upC 23 0 [22, 19, 31] (by decide))
  · exact (m.upC 23 0 [22, 31, 7] (by decide))

theorem pg34 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 544 ≤ i) (hhi : i < 560) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 544 ∨ i = 545 ∨ i = 546 ∨ i = 547 ∨ i = 548 ∨ i = 549 ∨ i = 550 ∨ i = 551 ∨ i = 552 ∨ i = 553 ∨ i = 554 ∨ i = 555 ∨ i = 556 ∨ i = 557 ∨ i = 558 ∨ i = 559 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 23 0 [22, 31, 55] (by decide))
  · exact (m.upC 23 0 [21, 19, 31] (by decide))
  · exact (m.upC 23 0 [21, 31, 7] (by decide))
  · exact (m.upC 23 0 [21, 31, 55] (by decide))
  · exact (m.upC 23 0 [19, 31, 7] (by decide))
  · exact (m.upC 23 0 [19, 31, 55] (by decide))
  · exact (m.upC 23 0 [31, 7, 55] (by decide))
  · exact (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  · exact (m.sepC 24 (by decide))
  · exact (m.upC 24 0 [25, 26, 28] (by decide))
  · exact (m.upC 24 0 [25, 26, 56] (by decide))
  · exact (m.upC 24 0 [25, 28, 56] (by decide))
  · exact (m.upC 24 0 [26, 28, 56] (by decide))
  · exact (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  · exact (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  · exact (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))

theorem pg35 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 560 ≤ i) (hhi : i < 576) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 560 ∨ i = 561 ∨ i = 562 ∨ i = 563 ∨ i = 564 ∨ i = 565 ∨ i = 566 ∨ i = 567 ∨ i = 568 ∨ i = 569 ∨ i = 570 ∨ i = 571 ∨ i = 572 ∨ i = 573 ∨ i = 574 ∨ i = 575 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  · exact (m.upC 24 1 [25, 26, 28] (by decide))
  · exact (m.upC 24 1 [25, 26, 56] (by decide))
  · exact (m.upC 24 1 [25, 28, 56] (by decide))
  · exact (m.upC 24 1 [26, 28, 56] (by decide))
  · exact (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  · exact (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  · exact (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  · exact (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  · exact (m.sepC 25 (by decide))
  · exact (m.upC 25 0 [24, 27, 57] (by decide))
  · exact (m.upC 25 0 [24, 29, 17] (by decide))
  · exact (m.upC 25 0 [24, 29, 9] (by decide))
  · exact (m.upC 25 0 [24, 29, 57] (by decide))
  · exact (m.upC 25 0 [24, 17, 9] (by decide))
  · exact (m.upC 25 0 [24, 17, 57] (by decide))

theorem pg36 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 576 ≤ i) (hhi : i < 592) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 576 ∨ i = 577 ∨ i = 578 ∨ i = 579 ∨ i = 580 ∨ i = 581 ∨ i = 582 ∨ i = 583 ∨ i = 584 ∨ i = 585 ∨ i = 586 ∨ i = 587 ∨ i = 588 ∨ i = 589 ∨ i = 590 ∨ i = 591 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 25 0 [24, 9, 57] (by decide))
  · exact (m.upC 25 0 [27, 17, 9] (by decide))
  · exact (m.upC 25 0 [27, 17, 57] (by decide))
  · exact (m.upC 25 0 [27, 9, 57] (by decide))
  · exact (m.upC 25 0 [29, 17, 9] (by decide))
  · exact (m.upC 25 0 [29, 17, 57] (by decide))
  · exact (m.upC 25 0 [29, 9, 57] (by decide))
  · exact (m.upC 25 0 [17, 9, 57] (by decide))
  · exact (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  · exact (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  · exact (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  · exact (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  · exact (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  · exact (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  · exact (m.upC 25 1 [24, 27, 17] (by decide))
  · exact (m.upC 25 1 [24, 27, 9] (by decide))

theorem pg37 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 592 ≤ i) (hhi : i < 608) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 592 ∨ i = 593 ∨ i = 594 ∨ i = 595 ∨ i = 596 ∨ i = 597 ∨ i = 598 ∨ i = 599 ∨ i = 600 ∨ i = 601 ∨ i = 602 ∨ i = 603 ∨ i = 604 ∨ i = 605 ∨ i = 606 ∨ i = 607 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 25 1 [24, 27, 57] (by decide))
  · exact (m.upC 25 1 [24, 29, 17] (by decide))
  · exact (m.upC 25 1 [24, 29, 9] (by decide))
  · exact (m.upC 25 1 [24, 29, 57] (by decide))
  · exact (m.upC 25 1 [24, 17, 9] (by decide))
  · exact (m.upC 25 1 [24, 17, 57] (by decide))
  · exact (m.upC 25 1 [24, 9, 57] (by decide))
  · exact (m.upC 25 1 [27, 17, 9] (by decide))
  · exact (m.upC 25 1 [27, 17, 57] (by decide))
  · exact (m.upC 25 1 [27, 9, 57] (by decide))
  · exact (m.upC 25 1 [29, 17, 9] (by decide))
  · exact (m.upC 25 1 [29, 17, 57] (by decide))
  · exact (m.upC 25 1 [29, 9, 57] (by decide))
  · exact (m.upC 25 1 [17, 9, 57] (by decide))
  · exact (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  · exact (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))

theorem pg38 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 608 ≤ i) (hhi : i < 624) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 608 ∨ i = 609 ∨ i = 610 ∨ i = 611 ∨ i = 612 ∨ i = 613 ∨ i = 614 ∨ i = 615 ∨ i = 616 ∨ i = 617 ∨ i = 618 ∨ i = 619 ∨ i = 620 ∨ i = 621 ∨ i = 622 ∨ i = 623 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  · exact (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  · exact (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  · exact (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  · exact (m.sepC 26 (by decide))
  · exact (m.upC 26 0 [27, 18, 10] (by decide))
  · exact (m.upC 26 0 [27, 18, 58] (by decide))
  · exact (m.upC 26 0 [27, 10, 58] (by decide))
  · exact (m.upC 26 0 [24, 30, 18] (by decide))
  · exact (m.upC 26 0 [24, 30, 10] (by decide))
  · exact (m.upC 26 0 [24, 30, 58] (by decide))
  · exact (m.upC 26 0 [24, 18, 10] (by decide))
  · exact (m.upC 26 0 [24, 18, 58] (by decide))
  · exact (m.upC 26 0 [24, 10, 58] (by decide))
  · exact (m.upC 26 0 [30, 18, 10] (by decide))
  · exact (m.upC 26 0 [30, 18, 58] (by decide))

theorem pg39 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 624 ≤ i) (hhi : i < 640) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 624 ∨ i = 625 ∨ i = 626 ∨ i = 627 ∨ i = 628 ∨ i = 629 ∨ i = 630 ∨ i = 631 ∨ i = 632 ∨ i = 633 ∨ i = 634 ∨ i = 635 ∨ i = 636 ∨ i = 637 ∨ i = 638 ∨ i = 639 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 26 0 [30, 10, 58] (by decide))
  · exact (m.upC 26 0 [18, 10, 58] (by decide))
  · exact (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  · exact (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  · exact (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  · exact (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  · exact (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  · exact (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  · exact (m.upC 26 1 [27, 24, 18] (by decide))
  · exact (m.upC 26 1 [27, 24, 10] (by decide))
  · exact (m.upC 26 1 [27, 24, 58] (by decide))
  · exact (m.upC 26 1 [27, 18, 10] (by decide))
  · exact (m.upC 26 1 [27, 18, 58] (by decide))
  · exact (m.upC 26 1 [27, 10, 58] (by decide))
  · exact (m.upC 26 1 [24, 30, 18] (by decide))
  · exact (m.upC 26 1 [24, 30, 10] (by decide))

theorem pg40 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 640 ≤ i) (hhi : i < 656) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 ∨ i = 645 ∨ i = 646 ∨ i = 647 ∨ i = 648 ∨ i = 649 ∨ i = 650 ∨ i = 651 ∨ i = 652 ∨ i = 653 ∨ i = 654 ∨ i = 655 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 26 1 [24, 30, 58] (by decide))
  · exact (m.upC 26 1 [24, 18, 10] (by decide))
  · exact (m.upC 26 1 [24, 18, 58] (by decide))
  · exact (m.upC 26 1 [24, 10, 58] (by decide))
  · exact (m.upC 26 1 [30, 18, 58] (by decide))
  · exact (m.upC 26 1 [30, 10, 58] (by decide))
  · exact (m.upC 26 1 [18, 10, 58] (by decide))
  · exact (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  · exact (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  · exact (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  · exact (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  · exact (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  · exact (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  · exact (m.sepC 27 (by decide))
  · exact (m.upC 27 0 [26, 25, 31] (by decide))
  · exact (m.upC 27 0 [26, 31, 19] (by decide))

theorem pg41 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 656 ≤ i) (hhi : i < 672) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 656 ∨ i = 657 ∨ i = 658 ∨ i = 659 ∨ i = 660 ∨ i = 661 ∨ i = 662 ∨ i = 663 ∨ i = 664 ∨ i = 665 ∨ i = 666 ∨ i = 667 ∨ i = 668 ∨ i = 669 ∨ i = 670 ∨ i = 671 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 27 0 [26, 31, 11] (by decide))
  · exact (m.upC 27 0 [26, 31, 59] (by decide))
  · exact (m.upC 27 0 [25, 31, 19] (by decide))
  · exact (m.upC 27 0 [25, 31, 11] (by decide))
  · exact (m.upC 27 0 [25, 31, 59] (by decide))
  · exact (m.upC 27 0 [31, 19, 11] (by decide))
  · exact (m.upC 27 0 [31, 19, 59] (by decide))
  · exact (m.upC 27 0 [31, 11, 59] (by decide))
  · exact (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  · exact (m.upC 27 1 [26, 25, 31] (by decide))
  · exact (m.upC 27 1 [26, 31, 11] (by decide))
  · exact (m.upC 27 1 [26, 31, 59] (by decide))
  · exact (m.upC 27 1 [25, 31, 11] (by decide))
  · exact (m.upC 27 1 [25, 31, 59] (by decide))
  · exact (m.upC 27 1 [31, 11, 59] (by decide))
  · exact (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))

theorem pg42 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 672 ≤ i) (hhi : i < 688) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 672 ∨ i = 673 ∨ i = 674 ∨ i = 675 ∨ i = 676 ∨ i = 677 ∨ i = 678 ∨ i = 679 ∨ i = 680 ∨ i = 681 ∨ i = 682 ∨ i = 683 ∨ i = 684 ∨ i = 685 ∨ i = 686 ∨ i = 687 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 28 (by decide))
  · exact (m.upC 28 0 [29, 24, 12] (by decide))
  · exact (m.upC 28 0 [29, 20, 12] (by decide))
  · exact (m.upC 28 0 [29, 12, 60] (by decide))
  · exact (m.upC 28 0 [30, 24, 12] (by decide))
  · exact (m.upC 28 0 [30, 20, 12] (by decide))
  · exact (m.upC 28 0 [30, 12, 60] (by decide))
  · exact (m.upC 28 0 [24, 20, 12] (by decide))
  · exact (m.upC 28 0 [24, 12, 60] (by decide))
  · exact (m.upC 28 0 [20, 12, 60] (by decide))
  · exact (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  · exact (m.upC 28 1 [29, 24, 12] (by decide))
  · exact (m.upC 28 1 [29, 20, 12] (by decide))
  · exact (m.upC 28 1 [29, 12, 60] (by decide))
  · exact (m.upC 28 1 [30, 24, 12] (by decide))
  · exact (m.upC 28 1 [30, 20, 12] (by decide))

theorem pg43 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 688 ≤ i) (hhi : i < 704) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 688 ∨ i = 689 ∨ i = 690 ∨ i = 691 ∨ i = 692 ∨ i = 693 ∨ i = 694 ∨ i = 695 ∨ i = 696 ∨ i = 697 ∨ i = 698 ∨ i = 699 ∨ i = 700 ∨ i = 701 ∨ i = 702 ∨ i = 703 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 28 1 [30, 12, 60] (by decide))
  · exact (m.upC 28 1 [24, 20, 12] (by decide))
  · exact (m.upC 28 1 [24, 12, 60] (by decide))
  · exact (m.upC 28 1 [20, 12, 60] (by decide))
  · exact (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  · exact (m.sepC 29 (by decide))
  · exact (m.upC 29 0 [28, 31, 25] (by decide))
  · exact (m.upC 29 0 [28, 31, 21] (by decide))
  · exact (m.upC 29 0 [28, 31, 61] (by decide))
  · exact (m.upC 29 0 [31, 25, 21] (by decide))
  · exact (m.upC 29 0 [31, 25, 13] (by decide))
  · exact (m.upC 29 0 [31, 25, 61] (by decide))
  · exact (m.upC 29 0 [31, 21, 13] (by decide))
  · exact (m.upC 29 0 [31, 21, 61] (by decide))
  · exact (m.upC 29 0 [31, 13, 61] (by decide))
  · exact (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))

theorem pg44 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 704 ≤ i) (hhi : i < 720) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 704 ∨ i = 705 ∨ i = 706 ∨ i = 707 ∨ i = 708 ∨ i = 709 ∨ i = 710 ∨ i = 711 ∨ i = 712 ∨ i = 713 ∨ i = 714 ∨ i = 715 ∨ i = 716 ∨ i = 717 ∨ i = 718 ∨ i = 719 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 29 1 [28, 31, 25] (by decide))
  · exact (m.upC 29 1 [28, 31, 21] (by decide))
  · exact (m.upC 29 1 [28, 31, 61] (by decide))
  · exact (m.upC 29 1 [31, 25, 21] (by decide))
  · exact (m.upC 29 1 [31, 25, 13] (by decide))
  · exact (m.upC 29 1 [31, 25, 61] (by decide))
  · exact (m.upC 29 1 [31, 21, 13] (by decide))
  · exact (m.upC 29 1 [31, 21, 61] (by decide))
  · exact (m.upC 29 1 [31, 13, 61] (by decide))
  · exact (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  · exact (m.sepC 30 (by decide))
  · exact (m.upC 30 0 [31, 28, 26] (by decide))
  · exact (m.upC 30 0 [31, 28, 22] (by decide))
  · exact (m.upC 30 0 [31, 28, 62] (by decide))
  · exact (m.upC 30 0 [31, 26, 22] (by decide))
  · exact (m.upC 30 0 [31, 26, 14] (by decide))

theorem pg45 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 720 ≤ i) (hhi : i < 736) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 720 ∨ i = 721 ∨ i = 722 ∨ i = 723 ∨ i = 724 ∨ i = 725 ∨ i = 726 ∨ i = 727 ∨ i = 728 ∨ i = 729 ∨ i = 730 ∨ i = 731 ∨ i = 732 ∨ i = 733 ∨ i = 734 ∨ i = 735 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 30 0 [31, 26, 62] (by decide))
  · exact (m.upC 30 0 [31, 22, 14] (by decide))
  · exact (m.upC 30 0 [31, 22, 62] (by decide))
  · exact (m.upC 30 0 [31, 14, 62] (by decide))
  · exact (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  · exact (m.upC 30 1 [31, 28, 26] (by decide))
  · exact (m.upC 30 1 [31, 28, 22] (by decide))
  · exact (m.upC 30 1 [31, 28, 62] (by decide))
  · exact (m.upC 30 1 [31, 26, 22] (by decide))
  · exact (m.upC 30 1 [31, 26, 14] (by decide))
  · exact (m.upC 30 1 [31, 26, 62] (by decide))
  · exact (m.upC 30 1 [31, 22, 14] (by decide))
  · exact (m.upC 30 1 [31, 22, 62] (by decide))
  · exact (m.upC 30 1 [31, 14, 62] (by decide))
  · exact (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  · exact (m.pinC 31 0 (by decide))

theorem pg46 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 736 ≤ i) (hhi : i < 752) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 736 ∨ i = 737 ∨ i = 738 ∨ i = 739 ∨ i = 740 ∨ i = 741 ∨ i = 742 ∨ i = 743 ∨ i = 744 ∨ i = 745 ∨ i = 746 ∨ i = 747 ∨ i = 748 ∨ i = 749 ∨ i = 750 ∨ i = 751 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pinC 31 1 (by decide))
  · exact (m.upC 31 0 [30, 29] (by decide))
  · exact (m.upC 31 0 [30, 27] (by decide))
  · exact (m.upC 31 0 [30, 23] (by decide))
  · exact (m.upC 31 0 [30, 15] (by decide))
  · exact (m.upC 31 0 [30, 63] (by decide))
  · exact (m.upC 31 0 [29, 27] (by decide))
  · exact (m.upC 31 0 [29, 23] (by decide))
  · exact (m.upC 31 0 [29, 15] (by decide))
  · exact (m.upC 31 0 [29, 63] (by decide))
  · exact (m.upC 31 0 [27, 23] (by decide))
  · exact (m.upC 31 0 [27, 15] (by decide))
  · exact (m.upC 31 0 [27, 63] (by decide))
  · exact (m.upC 31 0 [23, 15] (by decide))
  · exact (m.upC 31 0 [23, 63] (by decide))
  · exact (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))

theorem pg47 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 752 ≤ i) (hhi : i < 768) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 752 ∨ i = 753 ∨ i = 754 ∨ i = 755 ∨ i = 756 ∨ i = 757 ∨ i = 758 ∨ i = 759 ∨ i = 760 ∨ i = 761 ∨ i = 762 ∨ i = 763 ∨ i = 764 ∨ i = 765 ∨ i = 766 ∨ i = 767 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 31 1 [30, 29] (by decide))
  · exact (m.upC 31 1 [30, 27] (by decide))
  · exact (m.upC 31 1 [30, 15] (by decide))
  · exact (m.upC 31 1 [30, 63] (by decide))
  · exact (m.upC 31 1 [29, 27] (by decide))
  · exact (m.upC 31 1 [29, 15] (by decide))
  · exact (m.upC 31 1 [29, 63] (by decide))
  · exact (m.upC 31 1 [27, 15] (by decide))
  · exact (m.upC 31 1 [27, 63] (by decide))
  · exact (m.upC 31 1 [15, 63] (by decide))
  · exact (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  · exact (m.sepC 32 (by decide))
  · exact (m.upC 32 0 [33, 48, 0] (by decide))
  · exact (m.upC 32 0 [34, 48, 0] (by decide))
  · exact (m.upC 32 0 [36, 48, 0] (by decide))
  · exact (m.upC 32 0 [40, 48, 0] (by decide))

theorem pg48 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 768 ≤ i) (hhi : i < 784) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 768 ∨ i = 769 ∨ i = 770 ∨ i = 771 ∨ i = 772 ∨ i = 773 ∨ i = 774 ∨ i = 775 ∨ i = 776 ∨ i = 777 ∨ i = 778 ∨ i = 779 ∨ i = 780 ∨ i = 781 ∨ i = 782 ∨ i = 783 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 32 1 [33, 48, 0] (by decide))
  · exact (m.upC 32 1 [34, 48, 0] (by decide))
  · exact (m.upC 32 1 [36, 48, 0] (by decide))
  · exact (m.upC 32 1 [40, 48, 0] (by decide))
  · exact (m.sepC 33 (by decide))
  · exact (m.upC 33 0 [35, 37, 41] (by decide))
  · exact (m.upC 33 0 [35, 37, 49] (by decide))
  · exact (m.upC 33 0 [35, 37, 1] (by decide))
  · exact (m.upC 33 0 [35, 41, 49] (by decide))
  · exact (m.upC 33 0 [35, 41, 1] (by decide))
  · exact (m.upC 33 0 [35, 49, 1] (by decide))
  · exact (m.upC 33 0 [37, 41, 49] (by decide))
  · exact (m.upC 33 0 [37, 41, 1] (by decide))
  · exact (m.upC 33 0 [37, 49, 1] (by decide))
  · exact (m.upC 33 0 [41, 49, 1] (by decide))
  · exact (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))

theorem pg49 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 784 ≤ i) (hhi : i < 800) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 784 ∨ i = 785 ∨ i = 786 ∨ i = 787 ∨ i = 788 ∨ i = 789 ∨ i = 790 ∨ i = 791 ∨ i = 792 ∨ i = 793 ∨ i = 794 ∨ i = 795 ∨ i = 796 ∨ i = 797 ∨ i = 798 ∨ i = 799 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  · exact (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  · exact (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  · exact (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  · exact (m.upC 33 1 [35, 37, 41] (by decide))
  · exact (m.upC 33 1 [35, 37, 49] (by decide))
  · exact (m.upC 33 1 [35, 37, 1] (by decide))
  · exact (m.upC 33 1 [35, 41, 49] (by decide))
  · exact (m.upC 33 1 [35, 41, 1] (by decide))
  · exact (m.upC 33 1 [35, 49, 1] (by decide))
  · exact (m.upC 33 1 [37, 41, 49] (by decide))
  · exact (m.upC 33 1 [37, 41, 1] (by decide))
  · exact (m.upC 33 1 [37, 49, 1] (by decide))
  · exact (m.upC 33 1 [41, 49, 1] (by decide))
  · exact (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  · exact (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))

theorem pg50 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 800 ≤ i) (hhi : i < 816) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 800 ∨ i = 801 ∨ i = 802 ∨ i = 803 ∨ i = 804 ∨ i = 805 ∨ i = 806 ∨ i = 807 ∨ i = 808 ∨ i = 809 ∨ i = 810 ∨ i = 811 ∨ i = 812 ∨ i = 813 ∨ i = 814 ∨ i = 815 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  · exact (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  · exact (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  · exact (m.sepC 34 (by decide))
  · exact (m.upC 34 0 [35, 38, 42] (by decide))
  · exact (m.upC 34 0 [35, 38, 50] (by decide))
  · exact (m.upC 34 0 [35, 38, 2] (by decide))
  · exact (m.upC 34 0 [35, 42, 50] (by decide))
  · exact (m.upC 34 0 [35, 42, 2] (by decide))
  · exact (m.upC 34 0 [35, 50, 2] (by decide))
  · exact (m.upC 34 0 [38, 42, 50] (by decide))
  · exact (m.upC 34 0 [38, 42, 2] (by decide))
  · exact (m.upC 34 0 [38, 50, 2] (by decide))
  · exact (m.upC 34 0 [42, 50, 2] (by decide))
  · exact (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  · exact (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))

theorem pg51 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 816 ≤ i) (hhi : i < 832) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 816 ∨ i = 817 ∨ i = 818 ∨ i = 819 ∨ i = 820 ∨ i = 821 ∨ i = 822 ∨ i = 823 ∨ i = 824 ∨ i = 825 ∨ i = 826 ∨ i = 827 ∨ i = 828 ∨ i = 829 ∨ i = 830 ∨ i = 831 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  · exact (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  · exact (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  · exact (m.upC 34 1 [35, 38, 42] (by decide))
  · exact (m.upC 34 1 [35, 38, 50] (by decide))
  · exact (m.upC 34 1 [35, 38, 2] (by decide))
  · exact (m.upC 34 1 [35, 42, 50] (by decide))
  · exact (m.upC 34 1 [35, 42, 2] (by decide))
  · exact (m.upC 34 1 [35, 50, 2] (by decide))
  · exact (m.upC 34 1 [38, 42, 50] (by decide))
  · exact (m.upC 34 1 [38, 42, 2] (by decide))
  · exact (m.upC 34 1 [38, 50, 2] (by decide))
  · exact (m.upC 34 1 [42, 50, 2] (by decide))
  · exact (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  · exact (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  · exact (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))

theorem pg52 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 832 ≤ i) (hhi : i < 848) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 832 ∨ i = 833 ∨ i = 834 ∨ i = 835 ∨ i = 836 ∨ i = 837 ∨ i = 838 ∨ i = 839 ∨ i = 840 ∨ i = 841 ∨ i = 842 ∨ i = 843 ∨ i = 844 ∨ i = 845 ∨ i = 846 ∨ i = 847 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  · exact (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  · exact (m.sepC 35 (by decide))
  · exact (m.upC 35 0 [34, 33, 39] (by decide))
  · exact (m.upC 35 0 [34, 33, 43] (by decide))
  · exact (m.upC 35 0 [34, 33, 51] (by decide))
  · exact (m.upC 35 0 [34, 33, 3] (by decide))
  · exact (m.upC 35 0 [34, 39, 51] (by decide))
  · exact (m.upC 35 0 [34, 39, 3] (by decide))
  · exact (m.upC 35 0 [34, 43, 51] (by decide))
  · exact (m.upC 35 0 [34, 43, 3] (by decide))
  · exact (m.upC 35 0 [34, 51, 3] (by decide))
  · exact (m.upC 35 0 [33, 39, 51] (by decide))
  · exact (m.upC 35 0 [33, 39, 3] (by decide))
  · exact (m.upC 35 0 [33, 43, 51] (by decide))
  · exact (m.upC 35 0 [33, 43, 3] (by decide))

theorem pg53 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 848 ≤ i) (hhi : i < 864) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 848 ∨ i = 849 ∨ i = 850 ∨ i = 851 ∨ i = 852 ∨ i = 853 ∨ i = 854 ∨ i = 855 ∨ i = 856 ∨ i = 857 ∨ i = 858 ∨ i = 859 ∨ i = 860 ∨ i = 861 ∨ i = 862 ∨ i = 863 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 35 0 [33, 51, 3] (by decide))
  · exact (m.upC 35 0 [39, 51, 3] (by decide))
  · exact (m.upC 35 0 [43, 51, 3] (by decide))
  · exact (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  · exact (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  · exact (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  · exact (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  · exact (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  · exact (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  · exact (m.upC 35 1 [34, 33, 39] (by decide))
  · exact (m.upC 35 1 [34, 33, 43] (by decide))
  · exact (m.upC 35 1 [34, 33, 51] (by decide))
  · exact (m.upC 35 1 [34, 33, 3] (by decide))
  · exact (m.upC 35 1 [34, 39, 51] (by decide))
  · exact (m.upC 35 1 [34, 39, 3] (by decide))
  · exact (m.upC 35 1 [34, 43, 51] (by decide))

theorem pg54 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 864 ≤ i) (hhi : i < 880) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 864 ∨ i = 865 ∨ i = 866 ∨ i = 867 ∨ i = 868 ∨ i = 869 ∨ i = 870 ∨ i = 871 ∨ i = 872 ∨ i = 873 ∨ i = 874 ∨ i = 875 ∨ i = 876 ∨ i = 877 ∨ i = 878 ∨ i = 879 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 35 1 [34, 43, 3] (by decide))
  · exact (m.upC 35 1 [34, 51, 3] (by decide))
  · exact (m.upC 35 1 [33, 39, 51] (by decide))
  · exact (m.upC 35 1 [33, 39, 3] (by decide))
  · exact (m.upC 35 1 [33, 43, 51] (by decide))
  · exact (m.upC 35 1 [33, 43, 3] (by decide))
  · exact (m.upC 35 1 [33, 51, 3] (by decide))
  · exact (m.upC 35 1 [39, 51, 3] (by decide))
  · exact (m.upC 35 1 [43, 51, 3] (by decide))
  · exact (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  · exact (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  · exact (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  · exact (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  · exact (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  · exact (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  · exact (m.sepC 36 (by decide))

theorem pg55 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 880 ≤ i) (hhi : i < 896) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 880 ∨ i = 881 ∨ i = 882 ∨ i = 883 ∨ i = 884 ∨ i = 885 ∨ i = 886 ∨ i = 887 ∨ i = 888 ∨ i = 889 ∨ i = 890 ∨ i = 891 ∨ i = 892 ∨ i = 893 ∨ i = 894 ∨ i = 895 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 36 0 [37, 38, 44] (by decide))
  · exact (m.upC 36 0 [37, 38, 52] (by decide))
  · exact (m.upC 36 0 [37, 44, 52] (by decide))
  · exact (m.upC 36 0 [38, 44, 52] (by decide))
  · exact (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  · exact (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  · exact (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  · exact (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  · exact (m.upC 36 1 [37, 38, 44] (by decide))
  · exact (m.upC 36 1 [37, 38, 52] (by decide))
  · exact (m.upC 36 1 [37, 44, 52] (by decide))
  · exact (m.upC 36 1 [38, 44, 52] (by decide))
  · exact (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  · exact (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  · exact (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  · exact (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))

theorem pg56 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 896 ≤ i) (hhi : i < 912) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 896 ∨ i = 897 ∨ i = 898 ∨ i = 899 ∨ i = 900 ∨ i = 901 ∨ i = 902 ∨ i = 903 ∨ i = 904 ∨ i = 905 ∨ i = 906 ∨ i = 907 ∨ i = 908 ∨ i = 909 ∨ i = 910 ∨ i = 911 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 37 (by decide))
  · exact (m.upC 37 0 [36, 39, 5] (by decide))
  · exact (m.upC 37 0 [36, 33, 45] (by decide))
  · exact (m.upC 37 0 [36, 33, 53] (by decide))
  · exact (m.upC 37 0 [36, 33, 5] (by decide))
  · exact (m.upC 37 0 [36, 45, 53] (by decide))
  · exact (m.upC 37 0 [36, 45, 5] (by decide))
  · exact (m.upC 37 0 [36, 53, 5] (by decide))
  · exact (m.upC 37 0 [39, 33, 53] (by decide))
  · exact (m.upC 37 0 [39, 33, 5] (by decide))
  · exact (m.upC 37 0 [39, 53, 5] (by decide))
  · exact (m.upC 37 0 [33, 45, 53] (by decide))
  · exact (m.upC 37 0 [33, 45, 5] (by decide))
  · exact (m.upC 37 0 [33, 53, 5] (by decide))
  · exact (m.upC 37 0 [45, 53, 5] (by decide))
  · exact (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))

theorem pg57 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 912 ≤ i) (hhi : i < 928) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 912 ∨ i = 913 ∨ i = 914 ∨ i = 915 ∨ i = 916 ∨ i = 917 ∨ i = 918 ∨ i = 919 ∨ i = 920 ∨ i = 921 ∨ i = 922 ∨ i = 923 ∨ i = 924 ∨ i = 925 ∨ i = 926 ∨ i = 927 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  · exact (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  · exact (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  · exact (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  · exact (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  · exact (m.upC 37 1 [36, 33, 45] (by decide))
  · exact (m.upC 37 1 [36, 33, 53] (by decide))
  · exact (m.upC 37 1 [36, 33, 5] (by decide))
  · exact (m.upC 37 1 [36, 45, 53] (by decide))
  · exact (m.upC 37 1 [36, 45, 5] (by decide))
  · exact (m.upC 37 1 [36, 53, 5] (by decide))
  · exact (m.upC 37 1 [39, 33, 53] (by decide))
  · exact (m.upC 37 1 [39, 33, 5] (by decide))
  · exact (m.upC 37 1 [33, 45, 53] (by decide))
  · exact (m.upC 37 1 [33, 45, 5] (by decide))
  · exact (m.upC 37 1 [33, 53, 5] (by decide))

theorem pg58 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 928 ≤ i) (hhi : i < 944) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 928 ∨ i = 929 ∨ i = 930 ∨ i = 931 ∨ i = 932 ∨ i = 933 ∨ i = 934 ∨ i = 935 ∨ i = 936 ∨ i = 937 ∨ i = 938 ∨ i = 939 ∨ i = 940 ∨ i = 941 ∨ i = 942 ∨ i = 943 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 37 1 [45, 53, 5] (by decide))
  · exact (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  · exact (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  · exact (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  · exact (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  · exact (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  · exact (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  · exact (m.sepC 38 (by decide))
  · exact (m.upC 38 0 [39, 36, 34] (by decide))
  · exact (m.upC 38 0 [39, 36, 54] (by decide))
  · exact (m.upC 38 0 [39, 36, 6] (by decide))
  · exact (m.upC 38 0 [39, 34, 54] (by decide))
  · exact (m.upC 38 0 [39, 34, 6] (by decide))
  · exact (m.upC 38 0 [39, 54, 6] (by decide))
  · exact (m.upC 38 0 [36, 34, 46] (by decide))
  · exact (m.upC 38 0 [36, 34, 54] (by decide))

theorem pg59 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 944 ≤ i) (hhi : i < 960) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 944 ∨ i = 945 ∨ i = 946 ∨ i = 947 ∨ i = 948 ∨ i = 949 ∨ i = 950 ∨ i = 951 ∨ i = 952 ∨ i = 953 ∨ i = 954 ∨ i = 955 ∨ i = 956 ∨ i = 957 ∨ i = 958 ∨ i = 959 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 38 0 [36, 34, 6] (by decide))
  · exact (m.upC 38 0 [36, 46, 54] (by decide))
  · exact (m.upC 38 0 [36, 46, 6] (by decide))
  · exact (m.upC 38 0 [36, 54, 6] (by decide))
  · exact (m.upC 38 0 [34, 46, 54] (by decide))
  · exact (m.upC 38 0 [34, 46, 6] (by decide))
  · exact (m.upC 38 0 [34, 54, 6] (by decide))
  · exact (m.upC 38 0 [46, 54, 6] (by decide))
  · exact (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  · exact (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  · exact (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  · exact (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  · exact (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  · exact (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  · exact (m.upC 38 1 [39, 34, 6] (by decide))
  · exact (m.upC 38 1 [36, 34, 46] (by decide))

theorem pg60 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 960 ≤ i) (hhi : i < 976) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 960 ∨ i = 961 ∨ i = 962 ∨ i = 963 ∨ i = 964 ∨ i = 965 ∨ i = 966 ∨ i = 967 ∨ i = 968 ∨ i = 969 ∨ i = 970 ∨ i = 971 ∨ i = 972 ∨ i = 973 ∨ i = 974 ∨ i = 975 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 38 1 [36, 34, 54] (by decide))
  · exact (m.upC 38 1 [36, 34, 6] (by decide))
  · exact (m.upC 38 1 [36, 46, 54] (by decide))
  · exact (m.upC 38 1 [36, 46, 6] (by decide))
  · exact (m.upC 38 1 [36, 54, 6] (by decide))
  · exact (m.upC 38 1 [34, 46, 54] (by decide))
  · exact (m.upC 38 1 [34, 46, 6] (by decide))
  · exact (m.upC 38 1 [34, 54, 6] (by decide))
  · exact (m.upC 38 1 [46, 54, 6] (by decide))
  · exact (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  · exact (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  · exact (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  · exact (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  · exact (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  · exact (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  · exact (m.sepC 39 (by decide))

theorem pg61 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 976 ≤ i) (hhi : i < 992) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 976 ∨ i = 977 ∨ i = 978 ∨ i = 979 ∨ i = 980 ∨ i = 981 ∨ i = 982 ∨ i = 983 ∨ i = 984 ∨ i = 985 ∨ i = 986 ∨ i = 987 ∨ i = 988 ∨ i = 989 ∨ i = 990 ∨ i = 991 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 39 0 [38, 37, 47] (by decide))
  · exact (m.upC 39 0 [38, 35, 47] (by decide))
  · exact (m.upC 39 0 [38, 47, 55] (by decide))
  · exact (m.upC 39 0 [38, 47, 7] (by decide))
  · exact (m.upC 39 0 [37, 35, 47] (by decide))
  · exact (m.upC 39 0 [37, 47, 55] (by decide))
  · exact (m.upC 39 0 [37, 47, 7] (by decide))
  · exact (m.upC 39 0 [35, 47, 55] (by decide))
  · exact (m.upC 39 0 [35, 47, 7] (by decide))
  · exact (m.upC 39 0 [47, 55, 7] (by decide))
  · exact (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  · exact (m.upC 39 1 [38, 37, 47] (by decide))
  · exact (m.upC 39 1 [38, 35, 47] (by decide))
  · exact (m.upC 39 1 [38, 47, 55] (by decide))
  · exact (m.upC 39 1 [38, 47, 7] (by decide))
  · exact (m.upC 39 1 [37, 35, 47] (by decide))

theorem pg62 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 992 ≤ i) (hhi : i < 1008) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 992 ∨ i = 993 ∨ i = 994 ∨ i = 995 ∨ i = 996 ∨ i = 997 ∨ i = 998 ∨ i = 999 ∨ i = 1000 ∨ i = 1001 ∨ i = 1002 ∨ i = 1003 ∨ i = 1004 ∨ i = 1005 ∨ i = 1006 ∨ i = 1007 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 39 1 [37, 47, 55] (by decide))
  · exact (m.upC 39 1 [37, 47, 7] (by decide))
  · exact (m.upC 39 1 [35, 47, 55] (by decide))
  · exact (m.upC 39 1 [35, 47, 7] (by decide))
  · exact (m.upC 39 1 [47, 55, 7] (by decide))
  · exact (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  · exact (m.sepC 40 (by decide))
  · exact (m.upC 40 0 [41, 42, 44] (by decide))
  · exact (m.upC 40 0 [41, 42, 56] (by decide))
  · exact (m.upC 40 0 [41, 44, 56] (by decide))
  · exact (m.upC 40 0 [42, 44, 56] (by decide))
  · exact (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  · exact (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  · exact (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  · exact (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  · exact (m.upC 40 1 [41, 42, 44] (by decide))

theorem pg63 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1008 ≤ i) (hhi : i < 1024) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1008 ∨ i = 1009 ∨ i = 1010 ∨ i = 1011 ∨ i = 1012 ∨ i = 1013 ∨ i = 1014 ∨ i = 1015 ∨ i = 1016 ∨ i = 1017 ∨ i = 1018 ∨ i = 1019 ∨ i = 1020 ∨ i = 1021 ∨ i = 1022 ∨ i = 1023 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 40 1 [41, 42, 56] (by decide))
  · exact (m.upC 40 1 [41, 44, 56] (by decide))
  · exact (m.upC 40 1 [42, 44, 56] (by decide))
  · exact (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  · exact (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  · exact (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  · exact (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  · exact (m.sepC 41 (by decide))
  · exact (m.upC 41 0 [40, 43, 57] (by decide))
  · exact (m.upC 41 0 [40, 43, 9] (by decide))
  · exact (m.upC 41 0 [40, 45, 33] (by decide))
  · exact (m.upC 41 0 [40, 45, 57] (by decide))
  · exact (m.upC 41 0 [40, 45, 9] (by decide))
  · exact (m.upC 41 0 [40, 33, 57] (by decide))
  · exact (m.upC 41 0 [40, 33, 9] (by decide))
  · exact (m.upC 41 0 [40, 57, 9] (by decide))

theorem pg64 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1024 ≤ i) (hhi : i < 1040) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1024 ∨ i = 1025 ∨ i = 1026 ∨ i = 1027 ∨ i = 1028 ∨ i = 1029 ∨ i = 1030 ∨ i = 1031 ∨ i = 1032 ∨ i = 1033 ∨ i = 1034 ∨ i = 1035 ∨ i = 1036 ∨ i = 1037 ∨ i = 1038 ∨ i = 1039 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 41 0 [43, 33, 57] (by decide))
  · exact (m.upC 41 0 [43, 33, 9] (by decide))
  · exact (m.upC 41 0 [43, 57, 9] (by decide))
  · exact (m.upC 41 0 [45, 33, 57] (by decide))
  · exact (m.upC 41 0 [45, 33, 9] (by decide))
  · exact (m.upC 41 0 [45, 57, 9] (by decide))
  · exact (m.upC 41 0 [33, 57, 9] (by decide))
  · exact (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  · exact (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  · exact (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  · exact (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  · exact (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  · exact (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  · exact (m.upC 41 1 [40, 45, 33] (by decide))
  · exact (m.upC 41 1 [40, 45, 57] (by decide))
  · exact (m.upC 41 1 [40, 45, 9] (by decide))

theorem pg65 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1040 ≤ i) (hhi : i < 1056) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1040 ∨ i = 1041 ∨ i = 1042 ∨ i = 1043 ∨ i = 1044 ∨ i = 1045 ∨ i = 1046 ∨ i = 1047 ∨ i = 1048 ∨ i = 1049 ∨ i = 1050 ∨ i = 1051 ∨ i = 1052 ∨ i = 1053 ∨ i = 1054 ∨ i = 1055 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 41 1 [40, 33, 57] (by decide))
  · exact (m.upC 41 1 [40, 33, 9] (by decide))
  · exact (m.upC 41 1 [40, 57, 9] (by decide))
  · exact (m.upC 41 1 [43, 33, 57] (by decide))
  · exact (m.upC 41 1 [43, 33, 9] (by decide))
  · exact (m.upC 41 1 [45, 33, 57] (by decide))
  · exact (m.upC 41 1 [45, 33, 9] (by decide))
  · exact (m.upC 41 1 [45, 57, 9] (by decide))
  · exact (m.upC 41 1 [33, 57, 9] (by decide))
  · exact (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  · exact (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  · exact (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  · exact (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  · exact (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  · exact (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  · exact (m.sepC 42 (by decide))

theorem pg66 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1056 ≤ i) (hhi : i < 1072) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1056 ∨ i = 1057 ∨ i = 1058 ∨ i = 1059 ∨ i = 1060 ∨ i = 1061 ∨ i = 1062 ∨ i = 1063 ∨ i = 1064 ∨ i = 1065 ∨ i = 1066 ∨ i = 1067 ∨ i = 1068 ∨ i = 1069 ∨ i = 1070 ∨ i = 1071 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 42 0 [43, 40, 34] (by decide))
  · exact (m.upC 42 0 [43, 40, 58] (by decide))
  · exact (m.upC 42 0 [43, 40, 10] (by decide))
  · exact (m.upC 42 0 [43, 34, 58] (by decide))
  · exact (m.upC 42 0 [43, 34, 10] (by decide))
  · exact (m.upC 42 0 [43, 58, 10] (by decide))
  · exact (m.upC 42 0 [40, 46, 34] (by decide))
  · exact (m.upC 42 0 [40, 46, 58] (by decide))
  · exact (m.upC 42 0 [40, 46, 10] (by decide))
  · exact (m.upC 42 0 [40, 34, 58] (by decide))
  · exact (m.upC 42 0 [40, 34, 10] (by decide))
  · exact (m.upC 42 0 [40, 58, 10] (by decide))
  · exact (m.upC 42 0 [46, 34, 58] (by decide))
  · exact (m.upC 42 0 [46, 34, 10] (by decide))
  · exact (m.upC 42 0 [46, 58, 10] (by decide))
  · exact (m.upC 42 0 [34, 58, 10] (by decide))

theorem pg67 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1072 ≤ i) (hhi : i < 1088) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1072 ∨ i = 1073 ∨ i = 1074 ∨ i = 1075 ∨ i = 1076 ∨ i = 1077 ∨ i = 1078 ∨ i = 1079 ∨ i = 1080 ∨ i = 1081 ∨ i = 1082 ∨ i = 1083 ∨ i = 1084 ∨ i = 1085 ∨ i = 1086 ∨ i = 1087 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  · exact (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  · exact (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  · exact (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  · exact (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  · exact (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  · exact (m.upC 42 1 [43, 40, 34] (by decide))
  · exact (m.upC 42 1 [43, 34, 58] (by decide))
  · exact (m.upC 42 1 [43, 58, 10] (by decide))
  · exact (m.upC 42 1 [40, 46, 34] (by decide))
  · exact (m.upC 42 1 [40, 46, 58] (by decide))
  · exact (m.upC 42 1 [40, 46, 10] (by decide))
  · exact (m.upC 42 1 [40, 34, 58] (by decide))
  · exact (m.upC 42 1 [40, 34, 10] (by decide))
  · exact (m.upC 42 1 [40, 58, 10] (by decide))
  · exact (m.upC 42 1 [46, 34, 58] (by decide))

theorem pg68 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1088 ≤ i) (hhi : i < 1104) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1088 ∨ i = 1089 ∨ i = 1090 ∨ i = 1091 ∨ i = 1092 ∨ i = 1093 ∨ i = 1094 ∨ i = 1095 ∨ i = 1096 ∨ i = 1097 ∨ i = 1098 ∨ i = 1099 ∨ i = 1100 ∨ i = 1101 ∨ i = 1102 ∨ i = 1103 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 42 1 [46, 34, 10] (by decide))
  · exact (m.upC 42 1 [46, 58, 10] (by decide))
  · exact (m.upC 42 1 [34, 58, 10] (by decide))
  · exact (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  · exact (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  · exact (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  · exact (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  · exact (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  · exact (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  · exact (m.sepC 43 (by decide))
  · exact (m.upC 43 0 [42, 41, 47] (by decide))
  · exact (m.upC 43 0 [42, 47, 35] (by decide))
  · exact (m.upC 43 0 [42, 47, 59] (by decide))
  · exact (m.upC 43 0 [42, 47, 11] (by decide))
  · exact (m.upC 43 0 [41, 47, 35] (by decide))
  · exact (m.upC 43 0 [41, 47, 59] (by decide))

theorem pg69 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1104 ≤ i) (hhi : i < 1120) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1104 ∨ i = 1105 ∨ i = 1106 ∨ i = 1107 ∨ i = 1108 ∨ i = 1109 ∨ i = 1110 ∨ i = 1111 ∨ i = 1112 ∨ i = 1113 ∨ i = 1114 ∨ i = 1115 ∨ i = 1116 ∨ i = 1117 ∨ i = 1118 ∨ i = 1119 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 43 0 [41, 47, 11] (by decide))
  · exact (m.upC 43 0 [47, 35, 59] (by decide))
  · exact (m.upC 43 0 [47, 35, 11] (by decide))
  · exact (m.upC 43 0 [47, 59, 11] (by decide))
  · exact (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  · exact (m.upC 43 1 [42, 41, 47] (by decide))
  · exact (m.upC 43 1 [42, 47, 35] (by decide))
  · exact (m.upC 43 1 [42, 47, 59] (by decide))
  · exact (m.upC 43 1 [42, 47, 11] (by decide))
  · exact (m.upC 43 1 [41, 47, 35] (by decide))
  · exact (m.upC 43 1 [41, 47, 59] (by decide))
  · exact (m.upC 43 1 [41, 47, 11] (by decide))
  · exact (m.upC 43 1 [47, 35, 59] (by decide))
  · exact (m.upC 43 1 [47, 35, 11] (by decide))
  · exact (m.upC 43 1 [47, 59, 11] (by decide))
  · exact (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))

theorem pg70 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1120 ≤ i) (hhi : i < 1136) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1120 ∨ i = 1121 ∨ i = 1122 ∨ i = 1123 ∨ i = 1124 ∨ i = 1125 ∨ i = 1126 ∨ i = 1127 ∨ i = 1128 ∨ i = 1129 ∨ i = 1130 ∨ i = 1131 ∨ i = 1132 ∨ i = 1133 ∨ i = 1134 ∨ i = 1135 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 44 (by decide))
  · exact (m.upC 44 0 [45, 40, 12] (by decide))
  · exact (m.upC 44 0 [45, 36, 12] (by decide))
  · exact (m.upC 44 0 [45, 60, 12] (by decide))
  · exact (m.upC 44 0 [46, 40, 12] (by decide))
  · exact (m.upC 44 0 [46, 36, 12] (by decide))
  · exact (m.upC 44 0 [46, 60, 12] (by decide))
  · exact (m.upC 44 0 [40, 36, 12] (by decide))
  · exact (m.upC 44 0 [40, 60, 12] (by decide))
  · exact (m.upC 44 0 [36, 60, 12] (by decide))
  · exact (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  · exact (m.upC 44 1 [45, 40, 12] (by decide))
  · exact (m.upC 44 1 [45, 36, 12] (by decide))
  · exact (m.upC 44 1 [45, 60, 12] (by decide))
  · exact (m.upC 44 1 [46, 40, 12] (by decide))
  · exact (m.upC 44 1 [46, 36, 12] (by decide))

theorem pg71 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1136 ≤ i) (hhi : i < 1152) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1136 ∨ i = 1137 ∨ i = 1138 ∨ i = 1139 ∨ i = 1140 ∨ i = 1141 ∨ i = 1142 ∨ i = 1143 ∨ i = 1144 ∨ i = 1145 ∨ i = 1146 ∨ i = 1147 ∨ i = 1148 ∨ i = 1149 ∨ i = 1150 ∨ i = 1151 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 44 1 [46, 60, 12] (by decide))
  · exact (m.upC 44 1 [40, 36, 12] (by decide))
  · exact (m.upC 44 1 [40, 60, 12] (by decide))
  · exact (m.upC 44 1 [36, 60, 12] (by decide))
  · exact (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  · exact (m.sepC 45 (by decide))
  · exact (m.upC 45 0 [44, 47, 41] (by decide))
  · exact (m.upC 45 0 [44, 47, 37] (by decide))
  · exact (m.upC 45 0 [44, 47, 61] (by decide))
  · exact (m.upC 45 0 [47, 41, 37] (by decide))
  · exact (m.upC 45 0 [47, 41, 61] (by decide))
  · exact (m.upC 45 0 [47, 41, 13] (by decide))
  · exact (m.upC 45 0 [47, 37, 61] (by decide))
  · exact (m.upC 45 0 [47, 37, 13] (by decide))
  · exact (m.upC 45 0 [47, 61, 13] (by decide))
  · exact (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))

theorem pg72 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1152 ≤ i) (hhi : i < 1168) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1152 ∨ i = 1153 ∨ i = 1154 ∨ i = 1155 ∨ i = 1156 ∨ i = 1157 ∨ i = 1158 ∨ i = 1159 ∨ i = 1160 ∨ i = 1161 ∨ i = 1162 ∨ i = 1163 ∨ i = 1164 ∨ i = 1165 ∨ i = 1166 ∨ i = 1167 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 45 1 [44, 47, 41] (by decide))
  · exact (m.upC 45 1 [44, 47, 37] (by decide))
  · exact (m.upC 45 1 [44, 47, 61] (by decide))
  · exact (m.upC 45 1 [47, 41, 37] (by decide))
  · exact (m.upC 45 1 [47, 41, 61] (by decide))
  · exact (m.upC 45 1 [47, 41, 13] (by decide))
  · exact (m.upC 45 1 [47, 37, 61] (by decide))
  · exact (m.upC 45 1 [47, 37, 13] (by decide))
  · exact (m.upC 45 1 [47, 61, 13] (by decide))
  · exact (m.upC 45 1 [41, 37, 61] (by decide))
  · exact (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  · exact (m.sepC 46 (by decide))
  · exact (m.upC 46 0 [47, 44, 42] (by decide))
  · exact (m.upC 46 0 [47, 44, 38] (by decide))
  · exact (m.upC 46 0 [47, 44, 62] (by decide))
  · exact (m.upC 46 0 [47, 42, 38] (by decide))

theorem pg73 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1168 ≤ i) (hhi : i < 1184) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1168 ∨ i = 1169 ∨ i = 1170 ∨ i = 1171 ∨ i = 1172 ∨ i = 1173 ∨ i = 1174 ∨ i = 1175 ∨ i = 1176 ∨ i = 1177 ∨ i = 1178 ∨ i = 1179 ∨ i = 1180 ∨ i = 1181 ∨ i = 1182 ∨ i = 1183 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 46 0 [47, 42, 62] (by decide))
  · exact (m.upC 46 0 [47, 42, 14] (by decide))
  · exact (m.upC 46 0 [47, 38, 62] (by decide))
  · exact (m.upC 46 0 [47, 38, 14] (by decide))
  · exact (m.upC 46 0 [47, 62, 14] (by decide))
  · exact (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  · exact (m.upC 46 1 [47, 44, 42] (by decide))
  · exact (m.upC 46 1 [47, 44, 38] (by decide))
  · exact (m.upC 46 1 [47, 44, 62] (by decide))
  · exact (m.upC 46 1 [47, 42, 38] (by decide))
  · exact (m.upC 46 1 [47, 42, 62] (by decide))
  · exact (m.upC 46 1 [47, 42, 14] (by decide))
  · exact (m.upC 46 1 [47, 38, 62] (by decide))
  · exact (m.upC 46 1 [47, 38, 14] (by decide))
  · exact (m.upC 46 1 [47, 62, 14] (by decide))
  · exact (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))

theorem pg74 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1184 ≤ i) (hhi : i < 1200) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1184 ∨ i = 1185 ∨ i = 1186 ∨ i = 1187 ∨ i = 1188 ∨ i = 1189 ∨ i = 1190 ∨ i = 1191 ∨ i = 1192 ∨ i = 1193 ∨ i = 1194 ∨ i = 1195 ∨ i = 1196 ∨ i = 1197 ∨ i = 1198 ∨ i = 1199 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pinC 47 0 (by decide))
  · exact (m.pinC 47 1 (by decide))
  · exact (m.upC 47 0 [46, 45] (by decide))
  · exact (m.upC 47 0 [46, 43] (by decide))
  · exact (m.upC 47 0 [46, 39] (by decide))
  · exact (m.upC 47 0 [46, 63] (by decide))
  · exact (m.upC 47 0 [46, 15] (by decide))
  · exact (m.upC 47 0 [45, 43] (by decide))
  · exact (m.upC 47 0 [45, 39] (by decide))
  · exact (m.upC 47 0 [45, 63] (by decide))
  · exact (m.upC 47 0 [45, 15] (by decide))
  · exact (m.upC 47 0 [43, 39] (by decide))
  · exact (m.upC 47 0 [43, 63] (by decide))
  · exact (m.upC 47 0 [43, 15] (by decide))
  · exact (m.upC 47 0 [39, 63] (by decide))
  · exact (m.upC 47 0 [39, 15] (by decide))

theorem pg75 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1200 ≤ i) (hhi : i < 1216) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1200 ∨ i = 1201 ∨ i = 1202 ∨ i = 1203 ∨ i = 1204 ∨ i = 1205 ∨ i = 1206 ∨ i = 1207 ∨ i = 1208 ∨ i = 1209 ∨ i = 1210 ∨ i = 1211 ∨ i = 1212 ∨ i = 1213 ∨ i = 1214 ∨ i = 1215 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 47 0 [63, 15] (by decide))
  · exact (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  · exact (m.upC 47 1 [46, 45] (by decide))
  · exact (m.upC 47 1 [46, 43] (by decide))
  · exact (m.upC 47 1 [46, 39] (by decide))
  · exact (m.upC 47 1 [46, 63] (by decide))
  · exact (m.upC 47 1 [46, 15] (by decide))
  · exact (m.upC 47 1 [45, 43] (by decide))
  · exact (m.upC 47 1 [45, 39] (by decide))
  · exact (m.upC 47 1 [45, 63] (by decide))
  · exact (m.upC 47 1 [45, 15] (by decide))
  · exact (m.upC 47 1 [43, 39] (by decide))
  · exact (m.upC 47 1 [43, 63] (by decide))
  · exact (m.upC 47 1 [43, 15] (by decide))
  · exact (m.upC 47 1 [39, 63] (by decide))
  · exact (m.upC 47 1 [39, 15] (by decide))

theorem pg76 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1216 ≤ i) (hhi : i < 1232) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1216 ∨ i = 1217 ∨ i = 1218 ∨ i = 1219 ∨ i = 1220 ∨ i = 1221 ∨ i = 1222 ∨ i = 1223 ∨ i = 1224 ∨ i = 1225 ∨ i = 1226 ∨ i = 1227 ∨ i = 1228 ∨ i = 1229 ∨ i = 1230 ∨ i = 1231 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  · exact (m.pinC 48 0 (by decide))
  · exact (m.pinC 48 1 (by decide))
  · exact (m.upC 48 0 [49, 50] (by decide))
  · exact (m.upC 48 0 [49, 52] (by decide))
  · exact (m.upC 48 0 [49, 56] (by decide))
  · exact (m.upC 48 0 [49, 32] (by decide))
  · exact (m.upC 48 0 [49, 16] (by decide))
  · exact (m.upC 48 0 [50, 52] (by decide))
  · exact (m.upC 48 0 [50, 56] (by decide))
  · exact (m.upC 48 0 [50, 32] (by decide))
  · exact (m.upC 48 0 [50, 16] (by decide))
  · exact (m.upC 48 0 [52, 56] (by decide))
  · exact (m.upC 48 0 [52, 32] (by decide))
  · exact (m.upC 48 0 [52, 16] (by decide))
  · exact (m.upC 48 0 [56, 32] (by decide))

theorem pg77 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1232 ≤ i) (hhi : i < 1248) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1232 ∨ i = 1233 ∨ i = 1234 ∨ i = 1235 ∨ i = 1236 ∨ i = 1237 ∨ i = 1238 ∨ i = 1239 ∨ i = 1240 ∨ i = 1241 ∨ i = 1242 ∨ i = 1243 ∨ i = 1244 ∨ i = 1245 ∨ i = 1246 ∨ i = 1247 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 48 0 [56, 16] (by decide))
  · exact (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  · exact (m.upC 48 1 [49, 50] (by decide))
  · exact (m.upC 48 1 [49, 52] (by decide))
  · exact (m.upC 48 1 [49, 56] (by decide))
  · exact (m.upC 48 1 [49, 32] (by decide))
  · exact (m.upC 48 1 [49, 16] (by decide))
  · exact (m.upC 48 1 [50, 52] (by decide))
  · exact (m.upC 48 1 [50, 56] (by decide))
  · exact (m.upC 48 1 [50, 32] (by decide))
  · exact (m.upC 48 1 [50, 16] (by decide))
  · exact (m.upC 48 1 [52, 56] (by decide))
  · exact (m.upC 48 1 [52, 32] (by decide))
  · exact (m.upC 48 1 [52, 16] (by decide))
  · exact (m.upC 48 1 [56, 32] (by decide))
  · exact (m.upC 48 1 [56, 16] (by decide))

theorem pg78 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1248 ≤ i) (hhi : i < 1264) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1248 ∨ i = 1249 ∨ i = 1250 ∨ i = 1251 ∨ i = 1252 ∨ i = 1253 ∨ i = 1254 ∨ i = 1255 ∨ i = 1256 ∨ i = 1257 ∨ i = 1258 ∨ i = 1259 ∨ i = 1260 ∨ i = 1261 ∨ i = 1262 ∨ i = 1263 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  · exact (m.sepC 49 (by decide))
  · exact (m.upC 49 0 [48, 51, 53] (by decide))
  · exact (m.upC 49 0 [48, 51, 57] (by decide))
  · exact (m.upC 49 0 [48, 51, 33] (by decide))
  · exact (m.upC 49 0 [48, 51, 17] (by decide))
  · exact (m.upC 49 0 [48, 53, 57] (by decide))
  · exact (m.upC 49 0 [48, 53, 33] (by decide))
  · exact (m.upC 49 0 [48, 53, 17] (by decide))
  · exact (m.upC 49 0 [48, 57, 33] (by decide))
  · exact (m.upC 49 0 [48, 57, 17] (by decide))
  · exact (m.upC 49 0 [48, 33, 17] (by decide))
  · exact (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  · exact (m.upC 49 1 [48, 51, 53] (by decide))
  · exact (m.upC 49 1 [48, 51, 57] (by decide))
  · exact (m.upC 49 1 [48, 51, 33] (by decide))

theorem pg79 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1264 ≤ i) (hhi : i < 1280) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1264 ∨ i = 1265 ∨ i = 1266 ∨ i = 1267 ∨ i = 1268 ∨ i = 1269 ∨ i = 1270 ∨ i = 1271 ∨ i = 1272 ∨ i = 1273 ∨ i = 1274 ∨ i = 1275 ∨ i = 1276 ∨ i = 1277 ∨ i = 1278 ∨ i = 1279 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 49 1 [48, 51, 17] (by decide))
  · exact (m.upC 49 1 [48, 53, 57] (by decide))
  · exact (m.upC 49 1 [48, 53, 33] (by decide))
  · exact (m.upC 49 1 [48, 53, 17] (by decide))
  · exact (m.upC 49 1 [48, 57, 33] (by decide))
  · exact (m.upC 49 1 [48, 57, 17] (by decide))
  · exact (m.upC 49 1 [48, 33, 17] (by decide))
  · exact (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  · exact (m.sepC 50 (by decide))
  · exact (m.upC 50 0 [51, 48, 54] (by decide))
  · exact (m.upC 50 0 [51, 48, 58] (by decide))
  · exact (m.upC 50 0 [51, 48, 34] (by decide))
  · exact (m.upC 50 0 [51, 48, 18] (by decide))
  · exact (m.upC 50 0 [48, 54, 58] (by decide))
  · exact (m.upC 50 0 [48, 54, 34] (by decide))
  · exact (m.upC 50 0 [48, 54, 18] (by decide))

theorem pg80 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1280 ≤ i) (hhi : i < 1296) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1280 ∨ i = 1281 ∨ i = 1282 ∨ i = 1283 ∨ i = 1284 ∨ i = 1285 ∨ i = 1286 ∨ i = 1287 ∨ i = 1288 ∨ i = 1289 ∨ i = 1290 ∨ i = 1291 ∨ i = 1292 ∨ i = 1293 ∨ i = 1294 ∨ i = 1295 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 50 0 [48, 58, 34] (by decide))
  · exact (m.upC 50 0 [48, 58, 18] (by decide))
  · exact (m.upC 50 0 [48, 34, 18] (by decide))
  · exact (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  · exact (m.upC 50 1 [51, 48, 54] (by decide))
  · exact (m.upC 50 1 [51, 48, 58] (by decide))
  · exact (m.upC 50 1 [51, 48, 34] (by decide))
  · exact (m.upC 50 1 [51, 48, 18] (by decide))
  · exact (m.upC 50 1 [48, 54, 58] (by decide))
  · exact (m.upC 50 1 [48, 54, 34] (by decide))
  · exact (m.upC 50 1 [48, 54, 18] (by decide))
  · exact (m.upC 50 1 [48, 58, 34] (by decide))
  · exact (m.upC 50 1 [48, 58, 18] (by decide))
  · exact (m.upC 50 1 [48, 34, 18] (by decide))
  · exact (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  · exact (m.sepC 51 (by decide))

theorem pg81 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1296 ≤ i) (hhi : i < 1312) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1296 ∨ i = 1297 ∨ i = 1298 ∨ i = 1299 ∨ i = 1300 ∨ i = 1301 ∨ i = 1302 ∨ i = 1303 ∨ i = 1304 ∨ i = 1305 ∨ i = 1306 ∨ i = 1307 ∨ i = 1308 ∨ i = 1309 ∨ i = 1310 ∨ i = 1311 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 51 0 [50, 55, 59] (by decide))
  · exact (m.upC 51 0 [50, 55, 35] (by decide))
  · exact (m.upC 51 0 [50, 55, 19] (by decide))
  · exact (m.upC 51 0 [50, 59, 35] (by decide))
  · exact (m.upC 51 0 [50, 59, 19] (by decide))
  · exact (m.upC 51 0 [50, 35, 19] (by decide))
  · exact (m.upC 51 0 [49, 55, 59] (by decide))
  · exact (m.upC 51 0 [49, 55, 35] (by decide))
  · exact (m.upC 51 0 [49, 55, 19] (by decide))
  · exact (m.upC 51 0 [49, 59, 35] (by decide))
  · exact (m.upC 51 0 [49, 59, 19] (by decide))
  · exact (m.upC 51 0 [49, 35, 19] (by decide))
  · exact (m.upC 51 0 [55, 59, 35] (by decide))
  · exact (m.upC 51 0 [55, 59, 19] (by decide))
  · exact (m.upC 51 0 [55, 35, 19] (by decide))
  · exact (m.upC 51 0 [59, 35, 19] (by decide))

theorem pg82 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1312 ≤ i) (hhi : i < 1328) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1312 ∨ i = 1313 ∨ i = 1314 ∨ i = 1315 ∨ i = 1316 ∨ i = 1317 ∨ i = 1318 ∨ i = 1319 ∨ i = 1320 ∨ i = 1321 ∨ i = 1322 ∨ i = 1323 ∨ i = 1324 ∨ i = 1325 ∨ i = 1326 ∨ i = 1327 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  · exact (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  · exact (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  · exact (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  · exact (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  · exact (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  · exact (m.upC 51 1 [50, 55, 59] (by decide))
  · exact (m.upC 51 1 [50, 55, 35] (by decide))
  · exact (m.upC 51 1 [50, 59, 35] (by decide))
  · exact (m.upC 51 1 [49, 55, 59] (by decide))
  · exact (m.upC 51 1 [49, 55, 35] (by decide))
  · exact (m.upC 51 1 [49, 59, 35] (by decide))
  · exact (m.upC 51 1 [55, 59, 35] (by decide))
  · exact (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  · exact (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  · exact (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))

theorem pg83 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1328 ≤ i) (hhi : i < 1344) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1328 ∨ i = 1329 ∨ i = 1330 ∨ i = 1331 ∨ i = 1332 ∨ i = 1333 ∨ i = 1334 ∨ i = 1335 ∨ i = 1336 ∨ i = 1337 ∨ i = 1338 ∨ i = 1339 ∨ i = 1340 ∨ i = 1341 ∨ i = 1342 ∨ i = 1343 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  · exact (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  · exact (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  · exact (m.sepC 52 (by decide))
  · exact (m.upC 52 0 [53, 54, 48] (by decide))
  · exact (m.upC 52 0 [53, 48, 60] (by decide))
  · exact (m.upC 52 0 [53, 48, 36] (by decide))
  · exact (m.upC 52 0 [53, 48, 20] (by decide))
  · exact (m.upC 52 0 [54, 48, 60] (by decide))
  · exact (m.upC 52 0 [54, 48, 36] (by decide))
  · exact (m.upC 52 0 [54, 48, 20] (by decide))
  · exact (m.upC 52 0 [48, 60, 36] (by decide))
  · exact (m.upC 52 0 [48, 60, 20] (by decide))
  · exact (m.upC 52 0 [48, 36, 20] (by decide))
  · exact (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  · exact (m.upC 52 1 [53, 54, 48] (by decide))

theorem pg84 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1344 ≤ i) (hhi : i < 1360) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1344 ∨ i = 1345 ∨ i = 1346 ∨ i = 1347 ∨ i = 1348 ∨ i = 1349 ∨ i = 1350 ∨ i = 1351 ∨ i = 1352 ∨ i = 1353 ∨ i = 1354 ∨ i = 1355 ∨ i = 1356 ∨ i = 1357 ∨ i = 1358 ∨ i = 1359 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 52 1 [53, 48, 60] (by decide))
  · exact (m.upC 52 1 [53, 48, 36] (by decide))
  · exact (m.upC 52 1 [53, 48, 20] (by decide))
  · exact (m.upC 52 1 [54, 48, 60] (by decide))
  · exact (m.upC 52 1 [54, 48, 36] (by decide))
  · exact (m.upC 52 1 [54, 48, 20] (by decide))
  · exact (m.upC 52 1 [48, 60, 36] (by decide))
  · exact (m.upC 52 1 [48, 60, 20] (by decide))
  · exact (m.upC 52 1 [48, 36, 20] (by decide))
  · exact (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  · exact (m.sepC 53 (by decide))
  · exact (m.upC 53 0 [52, 55, 61] (by decide))
  · exact (m.upC 53 0 [52, 55, 37] (by decide))
  · exact (m.upC 53 0 [52, 55, 21] (by decide))
  · exact (m.upC 53 0 [52, 61, 37] (by decide))
  · exact (m.upC 53 0 [52, 61, 21] (by decide))

theorem pg85 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1360 ≤ i) (hhi : i < 1376) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1360 ∨ i = 1361 ∨ i = 1362 ∨ i = 1363 ∨ i = 1364 ∨ i = 1365 ∨ i = 1366 ∨ i = 1367 ∨ i = 1368 ∨ i = 1369 ∨ i = 1370 ∨ i = 1371 ∨ i = 1372 ∨ i = 1373 ∨ i = 1374 ∨ i = 1375 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 53 0 [52, 37, 21] (by decide))
  · exact (m.upC 53 0 [55, 49, 61] (by decide))
  · exact (m.upC 53 0 [55, 49, 37] (by decide))
  · exact (m.upC 53 0 [55, 49, 21] (by decide))
  · exact (m.upC 53 0 [55, 61, 37] (by decide))
  · exact (m.upC 53 0 [55, 61, 21] (by decide))
  · exact (m.upC 53 0 [55, 37, 21] (by decide))
  · exact (m.upC 53 0 [49, 61, 37] (by decide))
  · exact (m.upC 53 0 [49, 61, 21] (by decide))
  · exact (m.upC 53 0 [49, 37, 21] (by decide))
  · exact (m.upC 53 0 [61, 37, 21] (by decide))
  · exact (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  · exact (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  · exact (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  · exact (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  · exact (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))

theorem pg86 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1376 ≤ i) (hhi : i < 1392) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1376 ∨ i = 1377 ∨ i = 1378 ∨ i = 1379 ∨ i = 1380 ∨ i = 1381 ∨ i = 1382 ∨ i = 1383 ∨ i = 1384 ∨ i = 1385 ∨ i = 1386 ∨ i = 1387 ∨ i = 1388 ∨ i = 1389 ∨ i = 1390 ∨ i = 1391 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  · exact (m.upC 53 1 [52, 55, 61] (by decide))
  · exact (m.upC 53 1 [52, 55, 37] (by decide))
  · exact (m.upC 53 1 [52, 55, 21] (by decide))
  · exact (m.upC 53 1 [52, 61, 37] (by decide))
  · exact (m.upC 53 1 [52, 61, 21] (by decide))
  · exact (m.upC 53 1 [52, 37, 21] (by decide))
  · exact (m.upC 53 1 [55, 49, 61] (by decide))
  · exact (m.upC 53 1 [55, 49, 37] (by decide))
  · exact (m.upC 53 1 [55, 49, 21] (by decide))
  · exact (m.upC 53 1 [55, 61, 37] (by decide))
  · exact (m.upC 53 1 [55, 61, 21] (by decide))
  · exact (m.upC 53 1 [55, 37, 21] (by decide))
  · exact (m.upC 53 1 [49, 61, 37] (by decide))
  · exact (m.upC 53 1 [49, 61, 21] (by decide))
  · exact (m.upC 53 1 [49, 37, 21] (by decide))

theorem pg87 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1392 ≤ i) (hhi : i < 1408) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1392 ∨ i = 1393 ∨ i = 1394 ∨ i = 1395 ∨ i = 1396 ∨ i = 1397 ∨ i = 1398 ∨ i = 1399 ∨ i = 1400 ∨ i = 1401 ∨ i = 1402 ∨ i = 1403 ∨ i = 1404 ∨ i = 1405 ∨ i = 1406 ∨ i = 1407 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 53 1 [61, 37, 21] (by decide))
  · exact (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  · exact (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  · exact (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  · exact (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  · exact (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  · exact (m.sepC 54 (by decide))
  · exact (m.upC 54 0 [55, 52, 62] (by decide))
  · exact (m.upC 54 0 [55, 52, 38] (by decide))
  · exact (m.upC 54 0 [55, 52, 22] (by decide))
  · exact (m.upC 54 0 [55, 50, 62] (by decide))
  · exact (m.upC 54 0 [55, 50, 38] (by decide))
  · exact (m.upC 54 0 [55, 50, 22] (by decide))
  · exact (m.upC 54 0 [55, 62, 38] (by decide))
  · exact (m.upC 54 0 [55, 62, 22] (by decide))
  · exact (m.upC 54 0 [55, 38, 22] (by decide))

theorem pg88 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1408 ≤ i) (hhi : i < 1424) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1408 ∨ i = 1409 ∨ i = 1410 ∨ i = 1411 ∨ i = 1412 ∨ i = 1413 ∨ i = 1414 ∨ i = 1415 ∨ i = 1416 ∨ i = 1417 ∨ i = 1418 ∨ i = 1419 ∨ i = 1420 ∨ i = 1421 ∨ i = 1422 ∨ i = 1423 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 54 0 [52, 62, 38] (by decide))
  · exact (m.upC 54 0 [52, 62, 22] (by decide))
  · exact (m.upC 54 0 [52, 38, 22] (by decide))
  · exact (m.upC 54 0 [50, 62, 38] (by decide))
  · exact (m.upC 54 0 [50, 62, 22] (by decide))
  · exact (m.upC 54 0 [50, 38, 22] (by decide))
  · exact (m.upC 54 0 [62, 38, 22] (by decide))
  · exact (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  · exact (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  · exact (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  · exact (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  · exact (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  · exact (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  · exact (m.upC 54 1 [55, 52, 62] (by decide))
  · exact (m.upC 54 1 [55, 52, 38] (by decide))
  · exact (m.upC 54 1 [55, 52, 22] (by decide))

theorem pg89 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1424 ≤ i) (hhi : i < 1440) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1424 ∨ i = 1425 ∨ i = 1426 ∨ i = 1427 ∨ i = 1428 ∨ i = 1429 ∨ i = 1430 ∨ i = 1431 ∨ i = 1432 ∨ i = 1433 ∨ i = 1434 ∨ i = 1435 ∨ i = 1436 ∨ i = 1437 ∨ i = 1438 ∨ i = 1439 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 54 1 [55, 50, 62] (by decide))
  · exact (m.upC 54 1 [55, 50, 38] (by decide))
  · exact (m.upC 54 1 [55, 50, 22] (by decide))
  · exact (m.upC 54 1 [55, 62, 38] (by decide))
  · exact (m.upC 54 1 [55, 62, 22] (by decide))
  · exact (m.upC 54 1 [55, 38, 22] (by decide))
  · exact (m.upC 54 1 [52, 62, 38] (by decide))
  · exact (m.upC 54 1 [52, 62, 22] (by decide))
  · exact (m.upC 54 1 [52, 38, 22] (by decide))
  · exact (m.upC 54 1 [50, 62, 38] (by decide))
  · exact (m.upC 54 1 [50, 62, 22] (by decide))
  · exact (m.upC 54 1 [50, 38, 22] (by decide))
  · exact (m.upC 54 1 [62, 38, 22] (by decide))
  · exact (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  · exact (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  · exact (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))

theorem pg90 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1440 ≤ i) (hhi : i < 1456) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1440 ∨ i = 1441 ∨ i = 1442 ∨ i = 1443 ∨ i = 1444 ∨ i = 1445 ∨ i = 1446 ∨ i = 1447 ∨ i = 1448 ∨ i = 1449 ∨ i = 1450 ∨ i = 1451 ∨ i = 1452 ∨ i = 1453 ∨ i = 1454 ∨ i = 1455 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  · exact (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  · exact (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  · exact (m.sepC 55 (by decide))
  · exact (m.upC 55 0 [54, 53, 51] (by decide))
  · exact (m.upC 55 0 [54, 53, 39] (by decide))
  · exact (m.upC 55 0 [54, 53, 23] (by decide))
  · exact (m.upC 55 0 [54, 51, 39] (by decide))
  · exact (m.upC 55 0 [54, 51, 23] (by decide))
  · exact (m.upC 55 0 [53, 51, 39] (by decide))
  · exact (m.upC 55 0 [53, 51, 23] (by decide))
  · exact (m.upC 55 0 [53, 39, 23] (by decide))
  · exact (m.upC 55 0 [51, 39, 23] (by decide))
  · exact (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  · exact (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  · exact (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))

theorem pg91 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1456 ≤ i) (hhi : i < 1472) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1456 ∨ i = 1457 ∨ i = 1458 ∨ i = 1459 ∨ i = 1460 ∨ i = 1461 ∨ i = 1462 ∨ i = 1463 ∨ i = 1464 ∨ i = 1465 ∨ i = 1466 ∨ i = 1467 ∨ i = 1468 ∨ i = 1469 ∨ i = 1470 ∨ i = 1471 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  · exact (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  · exact (m.upC 55 1 [54, 53, 51] (by decide))
  · exact (m.upC 55 1 [54, 53, 39] (by decide))
  · exact (m.upC 55 1 [54, 51, 39] (by decide))
  · exact (m.upC 55 1 [53, 51, 39] (by decide))
  · exact (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  · exact (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  · exact (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  · exact (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  · exact (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  · exact (m.sepC 56 (by decide))
  · exact (m.upC 56 0 [57, 58, 48] (by decide))
  · exact (m.upC 56 0 [57, 60, 48] (by decide))
  · exact (m.upC 56 0 [57, 48, 40] (by decide))
  · exact (m.upC 56 0 [57, 48, 24] (by decide))

theorem pg92 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1472 ≤ i) (hhi : i < 1488) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1472 ∨ i = 1473 ∨ i = 1474 ∨ i = 1475 ∨ i = 1476 ∨ i = 1477 ∨ i = 1478 ∨ i = 1479 ∨ i = 1480 ∨ i = 1481 ∨ i = 1482 ∨ i = 1483 ∨ i = 1484 ∨ i = 1485 ∨ i = 1486 ∨ i = 1487 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 56 0 [58, 60, 48] (by decide))
  · exact (m.upC 56 0 [58, 48, 40] (by decide))
  · exact (m.upC 56 0 [58, 48, 24] (by decide))
  · exact (m.upC 56 0 [60, 48, 40] (by decide))
  · exact (m.upC 56 0 [60, 48, 24] (by decide))
  · exact (m.upC 56 0 [48, 40, 24] (by decide))
  · exact (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  · exact (m.upC 56 1 [57, 58, 48] (by decide))
  · exact (m.upC 56 1 [57, 60, 48] (by decide))
  · exact (m.upC 56 1 [57, 48, 40] (by decide))
  · exact (m.upC 56 1 [57, 48, 24] (by decide))
  · exact (m.upC 56 1 [58, 60, 48] (by decide))
  · exact (m.upC 56 1 [58, 48, 40] (by decide))
  · exact (m.upC 56 1 [58, 48, 24] (by decide))
  · exact (m.upC 56 1 [60, 48, 40] (by decide))
  · exact (m.upC 56 1 [60, 48, 24] (by decide))

theorem pg93 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1488 ≤ i) (hhi : i < 1504) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1488 ∨ i = 1489 ∨ i = 1490 ∨ i = 1491 ∨ i = 1492 ∨ i = 1493 ∨ i = 1494 ∨ i = 1495 ∨ i = 1496 ∨ i = 1497 ∨ i = 1498 ∨ i = 1499 ∨ i = 1500 ∨ i = 1501 ∨ i = 1502 ∨ i = 1503 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 56 1 [48, 40, 24] (by decide))
  · exact (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  · exact (m.sepC 57 (by decide))
  · exact (m.upC 57 0 [56, 59, 61] (by decide))
  · exact (m.upC 57 0 [56, 59, 41] (by decide))
  · exact (m.upC 57 0 [56, 59, 25] (by decide))
  · exact (m.upC 57 0 [56, 61, 41] (by decide))
  · exact (m.upC 57 0 [56, 61, 25] (by decide))
  · exact (m.upC 57 0 [56, 41, 25] (by decide))
  · exact (m.upC 57 0 [59, 61, 49] (by decide))
  · exact (m.upC 57 0 [59, 61, 41] (by decide))
  · exact (m.upC 57 0 [59, 61, 25] (by decide))
  · exact (m.upC 57 0 [59, 49, 41] (by decide))
  · exact (m.upC 57 0 [59, 49, 25] (by decide))
  · exact (m.upC 57 0 [59, 41, 25] (by decide))
  · exact (m.upC 57 0 [61, 49, 41] (by decide))

theorem pg94 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1504 ≤ i) (hhi : i < 1520) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1504 ∨ i = 1505 ∨ i = 1506 ∨ i = 1507 ∨ i = 1508 ∨ i = 1509 ∨ i = 1510 ∨ i = 1511 ∨ i = 1512 ∨ i = 1513 ∨ i = 1514 ∨ i = 1515 ∨ i = 1516 ∨ i = 1517 ∨ i = 1518 ∨ i = 1519 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 57 0 [61, 49, 25] (by decide))
  · exact (m.upC 57 0 [61, 41, 25] (by decide))
  · exact (m.upC 57 0 [49, 41, 25] (by decide))
  · exact (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  · exact (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  · exact (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  · exact (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  · exact (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  · exact (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  · exact (m.upC 57 1 [56, 59, 61] (by decide))
  · exact (m.upC 57 1 [56, 59, 41] (by decide))
  · exact (m.upC 57 1 [56, 59, 25] (by decide))
  · exact (m.upC 57 1 [56, 61, 41] (by decide))
  · exact (m.upC 57 1 [56, 61, 25] (by decide))
  · exact (m.upC 57 1 [56, 41, 25] (by decide))
  · exact (m.upC 57 1 [59, 61, 49] (by decide))

theorem pg95 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1520 ≤ i) (hhi : i < 1536) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1520 ∨ i = 1521 ∨ i = 1522 ∨ i = 1523 ∨ i = 1524 ∨ i = 1525 ∨ i = 1526 ∨ i = 1527 ∨ i = 1528 ∨ i = 1529 ∨ i = 1530 ∨ i = 1531 ∨ i = 1532 ∨ i = 1533 ∨ i = 1534 ∨ i = 1535 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 57 1 [59, 61, 41] (by decide))
  · exact (m.upC 57 1 [59, 61, 25] (by decide))
  · exact (m.upC 57 1 [59, 49, 41] (by decide))
  · exact (m.upC 57 1 [59, 49, 25] (by decide))
  · exact (m.upC 57 1 [59, 41, 25] (by decide))
  · exact (m.upC 57 1 [61, 49, 41] (by decide))
  · exact (m.upC 57 1 [61, 49, 25] (by decide))
  · exact (m.upC 57 1 [61, 41, 25] (by decide))
  · exact (m.upC 57 1 [49, 41, 25] (by decide))
  · exact (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  · exact (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  · exact (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  · exact (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  · exact (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  · exact (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  · exact (m.sepC 58 (by decide))

theorem pg96 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1536 ≤ i) (hhi : i < 1552) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1536 ∨ i = 1537 ∨ i = 1538 ∨ i = 1539 ∨ i = 1540 ∨ i = 1541 ∨ i = 1542 ∨ i = 1543 ∨ i = 1544 ∨ i = 1545 ∨ i = 1546 ∨ i = 1547 ∨ i = 1548 ∨ i = 1549 ∨ i = 1550 ∨ i = 1551 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 58 0 [59, 56, 62] (by decide))
  · exact (m.upC 58 0 [59, 56, 42] (by decide))
  · exact (m.upC 58 0 [59, 56, 26] (by decide))
  · exact (m.upC 58 0 [59, 62, 50] (by decide))
  · exact (m.upC 58 0 [59, 62, 42] (by decide))
  · exact (m.upC 58 0 [59, 62, 26] (by decide))
  · exact (m.upC 58 0 [59, 50, 42] (by decide))
  · exact (m.upC 58 0 [59, 50, 26] (by decide))
  · exact (m.upC 58 0 [59, 42, 26] (by decide))
  · exact (m.upC 58 0 [56, 62, 42] (by decide))
  · exact (m.upC 58 0 [56, 62, 26] (by decide))
  · exact (m.upC 58 0 [56, 42, 26] (by decide))
  · exact (m.upC 58 0 [62, 50, 42] (by decide))
  · exact (m.upC 58 0 [62, 50, 26] (by decide))
  · exact (m.upC 58 0 [62, 42, 26] (by decide))
  · exact (m.upC 58 0 [50, 42, 26] (by decide))

theorem pg97 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1552 ≤ i) (hhi : i < 1568) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1552 ∨ i = 1553 ∨ i = 1554 ∨ i = 1555 ∨ i = 1556 ∨ i = 1557 ∨ i = 1558 ∨ i = 1559 ∨ i = 1560 ∨ i = 1561 ∨ i = 1562 ∨ i = 1563 ∨ i = 1564 ∨ i = 1565 ∨ i = 1566 ∨ i = 1567 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  · exact (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  · exact (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  · exact (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  · exact (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  · exact (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  · exact (m.upC 58 1 [59, 56, 62] (by decide))
  · exact (m.upC 58 1 [59, 56, 42] (by decide))
  · exact (m.upC 58 1 [59, 56, 26] (by decide))
  · exact (m.upC 58 1 [59, 62, 50] (by decide))
  · exact (m.upC 58 1 [59, 62, 42] (by decide))
  · exact (m.upC 58 1 [59, 62, 26] (by decide))
  · exact (m.upC 58 1 [59, 50, 42] (by decide))
  · exact (m.upC 58 1 [59, 50, 26] (by decide))
  · exact (m.upC 58 1 [59, 42, 26] (by decide))
  · exact (m.upC 58 1 [56, 62, 42] (by decide))

theorem pg98 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1568 ≤ i) (hhi : i < 1584) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1568 ∨ i = 1569 ∨ i = 1570 ∨ i = 1571 ∨ i = 1572 ∨ i = 1573 ∨ i = 1574 ∨ i = 1575 ∨ i = 1576 ∨ i = 1577 ∨ i = 1578 ∨ i = 1579 ∨ i = 1580 ∨ i = 1581 ∨ i = 1582 ∨ i = 1583 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 58 1 [56, 62, 26] (by decide))
  · exact (m.upC 58 1 [56, 42, 26] (by decide))
  · exact (m.upC 58 1 [62, 50, 42] (by decide))
  · exact (m.upC 58 1 [62, 50, 26] (by decide))
  · exact (m.upC 58 1 [62, 42, 26] (by decide))
  · exact (m.upC 58 1 [50, 42, 26] (by decide))
  · exact (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  · exact (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  · exact (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  · exact (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  · exact (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  · exact (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  · exact (m.sepC 59 (by decide))
  · exact (m.upC 59 0 [58, 57, 51] (by decide))
  · exact (m.upC 59 0 [58, 57, 43] (by decide))
  · exact (m.upC 59 0 [58, 57, 27] (by decide))

theorem pg99 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1584 ≤ i) (hhi : i < 1600) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1584 ∨ i = 1585 ∨ i = 1586 ∨ i = 1587 ∨ i = 1588 ∨ i = 1589 ∨ i = 1590 ∨ i = 1591 ∨ i = 1592 ∨ i = 1593 ∨ i = 1594 ∨ i = 1595 ∨ i = 1596 ∨ i = 1597 ∨ i = 1598 ∨ i = 1599 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 59 0 [58, 51, 43] (by decide))
  · exact (m.upC 59 0 [58, 51, 27] (by decide))
  · exact (m.upC 59 0 [58, 43, 27] (by decide))
  · exact (m.upC 59 0 [57, 51, 43] (by decide))
  · exact (m.upC 59 0 [57, 51, 27] (by decide))
  · exact (m.upC 59 0 [57, 43, 27] (by decide))
  · exact (m.upC 59 0 [51, 43, 27] (by decide))
  · exact (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  · exact (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  · exact (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  · exact (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  · exact (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  · exact (m.upC 59 1 [58, 57, 51] (by decide))
  · exact (m.upC 59 1 [58, 57, 43] (by decide))
  · exact (m.upC 59 1 [58, 57, 27] (by decide))
  · exact (m.upC 59 1 [58, 51, 43] (by decide))

theorem pg100 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1600 ≤ i) (hhi : i < 1616) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1600 ∨ i = 1601 ∨ i = 1602 ∨ i = 1603 ∨ i = 1604 ∨ i = 1605 ∨ i = 1606 ∨ i = 1607 ∨ i = 1608 ∨ i = 1609 ∨ i = 1610 ∨ i = 1611 ∨ i = 1612 ∨ i = 1613 ∨ i = 1614 ∨ i = 1615 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 59 1 [58, 51, 27] (by decide))
  · exact (m.upC 59 1 [58, 43, 27] (by decide))
  · exact (m.upC 59 1 [57, 51, 43] (by decide))
  · exact (m.upC 59 1 [57, 51, 27] (by decide))
  · exact (m.upC 59 1 [57, 43, 27] (by decide))
  · exact (m.upC 59 1 [51, 43, 27] (by decide))
  · exact (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  · exact (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  · exact (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  · exact (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  · exact (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  · exact (m.sepC 60 (by decide))
  · exact (m.upC 60 0 [61, 62, 56] (by decide))
  · exact (m.upC 60 0 [61, 62, 52] (by decide))
  · exact (m.upC 60 0 [61, 62, 44] (by decide))
  · exact (m.upC 60 0 [61, 62, 28] (by decide))

theorem pg101 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1616 ≤ i) (hhi : i < 1632) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1616 ∨ i = 1617 ∨ i = 1618 ∨ i = 1619 ∨ i = 1620 ∨ i = 1621 ∨ i = 1622 ∨ i = 1623 ∨ i = 1624 ∨ i = 1625 ∨ i = 1626 ∨ i = 1627 ∨ i = 1628 ∨ i = 1629 ∨ i = 1630 ∨ i = 1631 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 60 0 [61, 56, 44] (by decide))
  · exact (m.upC 60 0 [61, 56, 28] (by decide))
  · exact (m.upC 60 0 [61, 52, 44] (by decide))
  · exact (m.upC 60 0 [61, 52, 28] (by decide))
  · exact (m.upC 60 0 [62, 56, 44] (by decide))
  · exact (m.upC 60 0 [62, 56, 28] (by decide))
  · exact (m.upC 60 0 [62, 52, 44] (by decide))
  · exact (m.upC 60 0 [62, 52, 28] (by decide))
  · exact (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  · exact (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  · exact (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  · exact (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  · exact (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  · exact (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  · exact (m.upC 60 1 [61, 62, 56] (by decide))
  · exact (m.upC 60 1 [61, 62, 52] (by decide))

theorem pg102 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1632 ≤ i) (hhi : i < 1648) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1632 ∨ i = 1633 ∨ i = 1634 ∨ i = 1635 ∨ i = 1636 ∨ i = 1637 ∨ i = 1638 ∨ i = 1639 ∨ i = 1640 ∨ i = 1641 ∨ i = 1642 ∨ i = 1643 ∨ i = 1644 ∨ i = 1645 ∨ i = 1646 ∨ i = 1647 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 60 1 [61, 62, 44] (by decide))
  · exact (m.upC 60 1 [61, 62, 28] (by decide))
  · exact (m.upC 60 1 [61, 56, 44] (by decide))
  · exact (m.upC 60 1 [61, 56, 28] (by decide))
  · exact (m.upC 60 1 [61, 52, 44] (by decide))
  · exact (m.upC 60 1 [61, 52, 28] (by decide))
  · exact (m.upC 60 1 [62, 56, 44] (by decide))
  · exact (m.upC 60 1 [62, 56, 28] (by decide))
  · exact (m.upC 60 1 [62, 52, 44] (by decide))
  · exact (m.upC 60 1 [62, 52, 28] (by decide))
  · exact (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  · exact (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  · exact (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  · exact (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  · exact (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  · exact (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))

theorem pg103 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1648 ≤ i) (hhi : i < 1664) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1648 ∨ i = 1649 ∨ i = 1650 ∨ i = 1651 ∨ i = 1652 ∨ i = 1653 ∨ i = 1654 ∨ i = 1655 ∨ i = 1656 ∨ i = 1657 ∨ i = 1658 ∨ i = 1659 ∨ i = 1660 ∨ i = 1661 ∨ i = 1662 ∨ i = 1663 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 61 (by decide))
  · exact (m.upC 61 0 [60, 57, 53] (by decide))
  · exact (m.upC 61 0 [60, 57, 45] (by decide))
  · exact (m.upC 61 0 [60, 57, 29] (by decide))
  · exact (m.upC 61 0 [60, 53, 45] (by decide))
  · exact (m.upC 61 0 [60, 53, 29] (by decide))
  · exact (m.upC 61 0 [60, 45, 29] (by decide))
  · exact (m.upC 61 0 [57, 53, 45] (by decide))
  · exact (m.upC 61 0 [57, 53, 29] (by decide))
  · exact (m.upC 61 0 [57, 45, 29] (by decide))
  · exact (m.upC 61 0 [53, 45, 29] (by decide))
  · exact (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  · exact (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  · exact (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  · exact (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  · exact (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))

theorem pg104 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1664 ≤ i) (hhi : i < 1680) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1664 ∨ i = 1665 ∨ i = 1666 ∨ i = 1667 ∨ i = 1668 ∨ i = 1669 ∨ i = 1670 ∨ i = 1671 ∨ i = 1672 ∨ i = 1673 ∨ i = 1674 ∨ i = 1675 ∨ i = 1676 ∨ i = 1677 ∨ i = 1678 ∨ i = 1679 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 61 1 [60, 57, 53] (by decide))
  · exact (m.upC 61 1 [60, 57, 45] (by decide))
  · exact (m.upC 61 1 [60, 57, 29] (by decide))
  · exact (m.upC 61 1 [60, 53, 45] (by decide))
  · exact (m.upC 61 1 [60, 53, 29] (by decide))
  · exact (m.upC 61 1 [60, 45, 29] (by decide))
  · exact (m.upC 61 1 [57, 53, 45] (by decide))
  · exact (m.upC 61 1 [57, 53, 29] (by decide))
  · exact (m.upC 61 1 [57, 45, 29] (by decide))
  · exact (m.upC 61 1 [53, 45, 29] (by decide))
  · exact (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  · exact (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  · exact (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  · exact (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  · exact (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  · exact (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))

theorem pg105 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1680 ≤ i) (hhi : i < 1696) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1680 ∨ i = 1681 ∨ i = 1682 ∨ i = 1683 ∨ i = 1684 ∨ i = 1685 ∨ i = 1686 ∨ i = 1687 ∨ i = 1688 ∨ i = 1689 ∨ i = 1690 ∨ i = 1691 ∨ i = 1692 ∨ i = 1693 ∨ i = 1694 ∨ i = 1695 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.sepC 62 (by decide))
  · exact (m.upC 62 0 [60, 58, 54] (by decide))
  · exact (m.upC 62 0 [60, 58, 46] (by decide))
  · exact (m.upC 62 0 [60, 58, 30] (by decide))
  · exact (m.upC 62 0 [60, 54, 46] (by decide))
  · exact (m.upC 62 0 [60, 54, 30] (by decide))
  · exact (m.upC 62 0 [60, 46, 30] (by decide))
  · exact (m.upC 62 0 [58, 54, 46] (by decide))
  · exact (m.upC 62 0 [58, 54, 30] (by decide))
  · exact (m.upC 62 0 [58, 46, 30] (by decide))
  · exact (m.upC 62 0 [54, 46, 30] (by decide))
  · exact (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  · exact (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  · exact (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  · exact (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  · exact (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))

theorem pg106 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1696 ≤ i) (hhi : i < 1712) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1696 ∨ i = 1697 ∨ i = 1698 ∨ i = 1699 ∨ i = 1700 ∨ i = 1701 ∨ i = 1702 ∨ i = 1703 ∨ i = 1704 ∨ i = 1705 ∨ i = 1706 ∨ i = 1707 ∨ i = 1708 ∨ i = 1709 ∨ i = 1710 ∨ i = 1711 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 62 1 [60, 58, 54] (by decide))
  · exact (m.upC 62 1 [60, 58, 46] (by decide))
  · exact (m.upC 62 1 [60, 58, 30] (by decide))
  · exact (m.upC 62 1 [60, 54, 46] (by decide))
  · exact (m.upC 62 1 [60, 54, 30] (by decide))
  · exact (m.upC 62 1 [60, 46, 30] (by decide))
  · exact (m.upC 62 1 [58, 54, 46] (by decide))
  · exact (m.upC 62 1 [58, 54, 30] (by decide))
  · exact (m.upC 62 1 [58, 46, 30] (by decide))
  · exact (m.upC 62 1 [54, 46, 30] (by decide))
  · exact (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  · exact (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  · exact (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  · exact (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  · exact (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  · exact (m.sepC 63 (by decide))

theorem pg107 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1712 ≤ i) (hhi : i < 1728) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1712 ∨ i = 1713 ∨ i = 1714 ∨ i = 1715 ∨ i = 1716 ∨ i = 1717 ∨ i = 1718 ∨ i = 1719 ∨ i = 1720 ∨ i = 1721 ∨ i = 1722 ∨ i = 1723 ∨ i = 1724 ∨ i = 1725 ∨ i = 1726 ∨ i = 1727 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.upC 63 0 [62, 47, 31] (by decide))
  · exact (m.upC 63 0 [61, 47, 31] (by decide))
  · exact (m.upC 63 0 [59, 47, 31] (by decide))
  · exact (m.upC 63 0 [55, 47, 31] (by decide))
  · exact (m.upC 63 1 [62, 47, 31] (by decide))
  · exact (m.upC 63 1 [61, 47, 31] (by decide))
  · exact (m.upC 63 1 [59, 47, 31] (by decide))
  · exact (m.upC 63 1 [55, 47, 31] (by decide))
  · exact (m.bitC 0 0 0 (by decide))
  · exact (m.conC 0 (by decide))
  · exact (m.bitC 0 0 1 (by decide))
  · exact (m.conC 1 (by decide))
  · exact (m.bitC 0 0 2 (by decide))
  · exact (m.conC 2 (by decide))
  · exact (m.bitC 0 0 3 (by decide))
  · exact (m.conC 3 (by decide))

theorem pg108 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1728 ≤ i) (hhi : i < 1744) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1728 ∨ i = 1729 ∨ i = 1730 ∨ i = 1731 ∨ i = 1732 ∨ i = 1733 ∨ i = 1734 ∨ i = 1735 ∨ i = 1736 ∨ i = 1737 ∨ i = 1738 ∨ i = 1739 ∨ i = 1740 ∨ i = 1741 ∨ i = 1742 ∨ i = 1743 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 0 0 4 (by decide))
  · exact (m.conC 4 (by decide))
  · exact (m.bitC 0 0 5 (by decide))
  · exact (m.conC 5 (by decide))
  · exact (m.bitC 1 0 0 (by decide))
  · exact (m.bitC 1 0 1 (by decide))
  · exact (m.bitC 1 0 2 (by decide))
  · exact (m.bitC 1 0 3 (by decide))
  · exact (m.bitC 1 0 4 (by decide))
  · exact (m.bitC 1 0 5 (by decide))
  · exact (m.bitC 2 0 0 (by decide))
  · exact (m.bitC 2 0 1 (by decide))
  · exact (m.bitC 2 0 2 (by decide))
  · exact (m.bitC 2 0 3 (by decide))
  · exact (m.bitC 2 0 4 (by decide))
  · exact (m.bitC 2 0 5 (by decide))

theorem pg109 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1744 ≤ i) (hhi : i < 1760) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1744 ∨ i = 1745 ∨ i = 1746 ∨ i = 1747 ∨ i = 1748 ∨ i = 1749 ∨ i = 1750 ∨ i = 1751 ∨ i = 1752 ∨ i = 1753 ∨ i = 1754 ∨ i = 1755 ∨ i = 1756 ∨ i = 1757 ∨ i = 1758 ∨ i = 1759 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 3 0 0 (by decide))
  · exact (m.bitC 3 0 1 (by decide))
  · exact (m.bitC 3 0 2 (by decide))
  · exact (m.bitC 3 0 3 (by decide))
  · exact (m.bitC 3 0 4 (by decide))
  · exact (m.bitC 3 0 5 (by decide))
  · exact (m.bitC 5 0 0 (by decide))
  · exact (m.bitC 5 0 1 (by decide))
  · exact (m.bitC 5 0 2 (by decide))
  · exact (m.bitC 5 0 3 (by decide))
  · exact (m.bitC 5 0 4 (by decide))
  · exact (m.bitC 5 0 5 (by decide))
  · exact (m.bitC 6 0 0 (by decide))
  · exact (m.bitC 6 0 1 (by decide))
  · exact (m.bitC 6 0 2 (by decide))
  · exact (m.bitC 6 0 3 (by decide))

theorem pg110 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1760 ≤ i) (hhi : i < 1776) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1760 ∨ i = 1761 ∨ i = 1762 ∨ i = 1763 ∨ i = 1764 ∨ i = 1765 ∨ i = 1766 ∨ i = 1767 ∨ i = 1768 ∨ i = 1769 ∨ i = 1770 ∨ i = 1771 ∨ i = 1772 ∨ i = 1773 ∨ i = 1774 ∨ i = 1775 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 6 0 4 (by decide))
  · exact (m.bitC 6 0 5 (by decide))
  · exact (m.bitC 7 0 0 (by decide))
  · exact (m.bitC 7 0 1 (by decide))
  · exact (m.bitC 7 0 2 (by decide))
  · exact (m.bitC 7 0 3 (by decide))
  · exact (m.bitC 7 0 4 (by decide))
  · exact (m.bitC 7 0 5 (by decide))
  · exact (m.bitC 9 0 0 (by decide))
  · exact (m.bitC 9 0 1 (by decide))
  · exact (m.bitC 9 0 2 (by decide))
  · exact (m.bitC 9 0 3 (by decide))
  · exact (m.bitC 9 0 4 (by decide))
  · exact (m.bitC 9 0 5 (by decide))
  · exact (m.bitC 10 0 0 (by decide))
  · exact (m.bitC 10 0 1 (by decide))

theorem pg111 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1776 ≤ i) (hhi : i < 1792) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1776 ∨ i = 1777 ∨ i = 1778 ∨ i = 1779 ∨ i = 1780 ∨ i = 1781 ∨ i = 1782 ∨ i = 1783 ∨ i = 1784 ∨ i = 1785 ∨ i = 1786 ∨ i = 1787 ∨ i = 1788 ∨ i = 1789 ∨ i = 1790 ∨ i = 1791 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 10 0 2 (by decide))
  · exact (m.bitC 10 0 3 (by decide))
  · exact (m.bitC 10 0 4 (by decide))
  · exact (m.bitC 10 0 5 (by decide))
  · exact (m.bitC 11 0 0 (by decide))
  · exact (m.bitC 11 0 1 (by decide))
  · exact (m.bitC 11 0 2 (by decide))
  · exact (m.bitC 11 0 3 (by decide))
  · exact (m.bitC 11 0 4 (by decide))
  · exact (m.bitC 11 0 5 (by decide))
  · exact (m.bitC 12 0 0 (by decide))
  · exact (m.bitC 12 0 1 (by decide))
  · exact (m.bitC 12 0 2 (by decide))
  · exact (m.bitC 12 0 3 (by decide))
  · exact (m.bitC 12 0 4 (by decide))
  · exact (m.bitC 12 0 5 (by decide))

theorem pg112 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1792 ≤ i) (hhi : i < 1808) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1792 ∨ i = 1793 ∨ i = 1794 ∨ i = 1795 ∨ i = 1796 ∨ i = 1797 ∨ i = 1798 ∨ i = 1799 ∨ i = 1800 ∨ i = 1801 ∨ i = 1802 ∨ i = 1803 ∨ i = 1804 ∨ i = 1805 ∨ i = 1806 ∨ i = 1807 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 13 0 0 (by decide))
  · exact (m.bitC 13 0 1 (by decide))
  · exact (m.bitC 13 0 2 (by decide))
  · exact (m.bitC 13 0 3 (by decide))
  · exact (m.bitC 13 0 4 (by decide))
  · exact (m.bitC 13 0 5 (by decide))
  · exact (m.bitC 14 0 0 (by decide))
  · exact (m.bitC 14 0 1 (by decide))
  · exact (m.bitC 14 0 2 (by decide))
  · exact (m.bitC 14 0 3 (by decide))
  · exact (m.bitC 14 0 4 (by decide))
  · exact (m.bitC 14 0 5 (by decide))
  · exact (m.bitC 17 0 0 (by decide))
  · exact (m.bitC 17 0 1 (by decide))
  · exact (m.bitC 17 0 2 (by decide))
  · exact (m.bitC 17 0 3 (by decide))

theorem pg113 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1808 ≤ i) (hhi : i < 1824) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1808 ∨ i = 1809 ∨ i = 1810 ∨ i = 1811 ∨ i = 1812 ∨ i = 1813 ∨ i = 1814 ∨ i = 1815 ∨ i = 1816 ∨ i = 1817 ∨ i = 1818 ∨ i = 1819 ∨ i = 1820 ∨ i = 1821 ∨ i = 1822 ∨ i = 1823 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 17 0 4 (by decide))
  · exact (m.bitC 17 0 5 (by decide))
  · exact (m.bitC 18 0 0 (by decide))
  · exact (m.bitC 18 0 1 (by decide))
  · exact (m.bitC 18 0 2 (by decide))
  · exact (m.bitC 18 0 3 (by decide))
  · exact (m.bitC 18 0 4 (by decide))
  · exact (m.bitC 18 0 5 (by decide))
  · exact (m.bitC 19 0 0 (by decide))
  · exact (m.bitC 19 0 1 (by decide))
  · exact (m.bitC 19 0 2 (by decide))
  · exact (m.bitC 19 0 3 (by decide))
  · exact (m.bitC 19 0 4 (by decide))
  · exact (m.bitC 19 0 5 (by decide))
  · exact (m.bitC 20 0 0 (by decide))
  · exact (m.bitC 20 0 1 (by decide))

theorem pg114 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1824 ≤ i) (hhi : i < 1840) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1824 ∨ i = 1825 ∨ i = 1826 ∨ i = 1827 ∨ i = 1828 ∨ i = 1829 ∨ i = 1830 ∨ i = 1831 ∨ i = 1832 ∨ i = 1833 ∨ i = 1834 ∨ i = 1835 ∨ i = 1836 ∨ i = 1837 ∨ i = 1838 ∨ i = 1839 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 20 0 2 (by decide))
  · exact (m.bitC 20 0 3 (by decide))
  · exact (m.bitC 20 0 4 (by decide))
  · exact (m.bitC 20 0 5 (by decide))
  · exact (m.bitC 21 0 0 (by decide))
  · exact (m.bitC 21 0 1 (by decide))
  · exact (m.bitC 21 0 2 (by decide))
  · exact (m.bitC 21 0 3 (by decide))
  · exact (m.bitC 21 0 4 (by decide))
  · exact (m.bitC 21 0 5 (by decide))
  · exact (m.bitC 22 0 0 (by decide))
  · exact (m.bitC 22 0 1 (by decide))
  · exact (m.bitC 22 0 2 (by decide))
  · exact (m.bitC 22 0 3 (by decide))
  · exact (m.bitC 22 0 4 (by decide))
  · exact (m.bitC 22 0 5 (by decide))

theorem pg115 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1840 ≤ i) (hhi : i < 1856) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1840 ∨ i = 1841 ∨ i = 1842 ∨ i = 1843 ∨ i = 1844 ∨ i = 1845 ∨ i = 1846 ∨ i = 1847 ∨ i = 1848 ∨ i = 1849 ∨ i = 1850 ∨ i = 1851 ∨ i = 1852 ∨ i = 1853 ∨ i = 1854 ∨ i = 1855 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 23 0 0 (by decide))
  · exact (m.bitC 23 0 1 (by decide))
  · exact (m.bitC 23 0 2 (by decide))
  · exact (m.bitC 23 0 3 (by decide))
  · exact (m.bitC 23 0 4 (by decide))
  · exact (m.bitC 23 0 5 (by decide))
  · exact (m.bitC 24 0 0 (by decide))
  · exact (m.bitC 24 0 1 (by decide))
  · exact (m.bitC 24 0 2 (by decide))
  · exact (m.bitC 24 0 3 (by decide))
  · exact (m.bitC 24 0 4 (by decide))
  · exact (m.bitC 24 0 5 (by decide))
  · exact (m.bitC 25 0 0 (by decide))
  · exact (m.bitC 25 0 1 (by decide))
  · exact (m.bitC 25 0 2 (by decide))
  · exact (m.bitC 25 0 3 (by decide))

theorem pg116 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1856 ≤ i) (hhi : i < 1872) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1856 ∨ i = 1857 ∨ i = 1858 ∨ i = 1859 ∨ i = 1860 ∨ i = 1861 ∨ i = 1862 ∨ i = 1863 ∨ i = 1864 ∨ i = 1865 ∨ i = 1866 ∨ i = 1867 ∨ i = 1868 ∨ i = 1869 ∨ i = 1870 ∨ i = 1871 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 25 0 4 (by decide))
  · exact (m.bitC 25 0 5 (by decide))
  · exact (m.bitC 26 0 0 (by decide))
  · exact (m.bitC 26 0 1 (by decide))
  · exact (m.bitC 26 0 2 (by decide))
  · exact (m.bitC 26 0 3 (by decide))
  · exact (m.bitC 26 0 4 (by decide))
  · exact (m.bitC 26 0 5 (by decide))
  · exact (m.bitC 27 0 0 (by decide))
  · exact (m.bitC 27 0 2 (by decide))
  · exact (m.bitC 27 0 3 (by decide))
  · exact (m.bitC 27 0 4 (by decide))
  · exact (m.bitC 27 0 5 (by decide))
  · exact (m.bitC 28 0 0 (by decide))
  · exact (m.bitC 28 0 1 (by decide))
  · exact (m.bitC 28 0 2 (by decide))

theorem pg117 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1872 ≤ i) (hhi : i < 1888) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1872 ∨ i = 1873 ∨ i = 1874 ∨ i = 1875 ∨ i = 1876 ∨ i = 1877 ∨ i = 1878 ∨ i = 1879 ∨ i = 1880 ∨ i = 1881 ∨ i = 1882 ∨ i = 1883 ∨ i = 1884 ∨ i = 1885 ∨ i = 1886 ∨ i = 1887 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 28 0 3 (by decide))
  · exact (m.bitC 28 0 4 (by decide))
  · exact (m.bitC 28 0 5 (by decide))
  · exact (m.bitC 29 0 0 (by decide))
  · exact (m.bitC 29 0 1 (by decide))
  · exact (m.bitC 29 0 2 (by decide))
  · exact (m.bitC 29 0 3 (by decide))
  · exact (m.bitC 29 0 4 (by decide))
  · exact (m.bitC 29 0 5 (by decide))
  · exact (m.bitC 30 0 0 (by decide))
  · exact (m.bitC 30 0 1 (by decide))
  · exact (m.bitC 30 0 2 (by decide))
  · exact (m.bitC 30 0 3 (by decide))
  · exact (m.bitC 30 0 4 (by decide))
  · exact (m.bitC 30 0 5 (by decide))
  · exact (m.bitC 31 0 0 (by decide))

theorem pg118 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1888 ≤ i) (hhi : i < 1904) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1888 ∨ i = 1889 ∨ i = 1890 ∨ i = 1891 ∨ i = 1892 ∨ i = 1893 ∨ i = 1894 ∨ i = 1895 ∨ i = 1896 ∨ i = 1897 ∨ i = 1898 ∨ i = 1899 ∨ i = 1900 ∨ i = 1901 ∨ i = 1902 ∨ i = 1903 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 31 0 1 (by decide))
  · exact (m.bitC 31 0 2 (by decide))
  · exact (m.bitC 31 0 3 (by decide))
  · exact (m.bitC 31 0 4 (by decide))
  · exact (m.bitC 31 0 5 (by decide))
  · exact (m.bitC 33 0 0 (by decide))
  · exact (m.bitC 33 0 1 (by decide))
  · exact (m.bitC 33 0 2 (by decide))
  · exact (m.bitC 33 0 3 (by decide))
  · exact (m.bitC 33 0 4 (by decide))
  · exact (m.bitC 33 0 5 (by decide))
  · exact (m.bitC 34 0 0 (by decide))
  · exact (m.bitC 34 0 1 (by decide))
  · exact (m.bitC 34 0 2 (by decide))
  · exact (m.bitC 34 0 3 (by decide))
  · exact (m.bitC 34 0 4 (by decide))

theorem pg119 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1904 ≤ i) (hhi : i < 1920) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1904 ∨ i = 1905 ∨ i = 1906 ∨ i = 1907 ∨ i = 1908 ∨ i = 1909 ∨ i = 1910 ∨ i = 1911 ∨ i = 1912 ∨ i = 1913 ∨ i = 1914 ∨ i = 1915 ∨ i = 1916 ∨ i = 1917 ∨ i = 1918 ∨ i = 1919 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 34 0 5 (by decide))
  · exact (m.bitC 35 0 0 (by decide))
  · exact (m.bitC 35 0 1 (by decide))
  · exact (m.bitC 35 0 2 (by decide))
  · exact (m.bitC 35 0 3 (by decide))
  · exact (m.bitC 35 0 4 (by decide))
  · exact (m.bitC 35 0 5 (by decide))
  · exact (m.bitC 36 0 0 (by decide))
  · exact (m.bitC 36 0 1 (by decide))
  · exact (m.bitC 36 0 2 (by decide))
  · exact (m.bitC 36 0 3 (by decide))
  · exact (m.bitC 36 0 4 (by decide))
  · exact (m.bitC 36 0 5 (by decide))
  · exact (m.bitC 37 0 0 (by decide))
  · exact (m.bitC 37 0 1 (by decide))
  · exact (m.bitC 37 0 2 (by decide))

theorem pg120 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1920 ≤ i) (hhi : i < 1936) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1920 ∨ i = 1921 ∨ i = 1922 ∨ i = 1923 ∨ i = 1924 ∨ i = 1925 ∨ i = 1926 ∨ i = 1927 ∨ i = 1928 ∨ i = 1929 ∨ i = 1930 ∨ i = 1931 ∨ i = 1932 ∨ i = 1933 ∨ i = 1934 ∨ i = 1935 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 37 0 3 (by decide))
  · exact (m.bitC 37 0 4 (by decide))
  · exact (m.bitC 37 0 5 (by decide))
  · exact (m.bitC 38 0 0 (by decide))
  · exact (m.bitC 38 0 1 (by decide))
  · exact (m.bitC 38 0 2 (by decide))
  · exact (m.bitC 38 0 3 (by decide))
  · exact (m.bitC 38 0 4 (by decide))
  · exact (m.bitC 38 0 5 (by decide))
  · exact (m.bitC 39 0 0 (by decide))
  · exact (m.bitC 39 0 1 (by decide))
  · exact (m.bitC 39 0 2 (by decide))
  · exact (m.bitC 39 0 4 (by decide))
  · exact (m.bitC 39 0 5 (by decide))
  · exact (m.bitC 40 0 0 (by decide))
  · exact (m.bitC 40 0 1 (by decide))

theorem pg121 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1936 ≤ i) (hhi : i < 1952) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1936 ∨ i = 1937 ∨ i = 1938 ∨ i = 1939 ∨ i = 1940 ∨ i = 1941 ∨ i = 1942 ∨ i = 1943 ∨ i = 1944 ∨ i = 1945 ∨ i = 1946 ∨ i = 1947 ∨ i = 1948 ∨ i = 1949 ∨ i = 1950 ∨ i = 1951 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 40 0 2 (by decide))
  · exact (m.bitC 40 0 3 (by decide))
  · exact (m.bitC 40 0 4 (by decide))
  · exact (m.bitC 40 0 5 (by decide))
  · exact (m.bitC 41 0 0 (by decide))
  · exact (m.bitC 41 0 1 (by decide))
  · exact (m.bitC 41 0 2 (by decide))
  · exact (m.bitC 41 0 3 (by decide))
  · exact (m.bitC 41 0 4 (by decide))
  · exact (m.bitC 41 0 5 (by decide))
  · exact (m.bitC 42 0 0 (by decide))
  · exact (m.bitC 42 0 1 (by decide))
  · exact (m.bitC 42 0 2 (by decide))
  · exact (m.bitC 42 0 3 (by decide))
  · exact (m.bitC 42 0 4 (by decide))
  · exact (m.bitC 42 0 5 (by decide))

theorem pg122 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1952 ≤ i) (hhi : i < 1968) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1952 ∨ i = 1953 ∨ i = 1954 ∨ i = 1955 ∨ i = 1956 ∨ i = 1957 ∨ i = 1958 ∨ i = 1959 ∨ i = 1960 ∨ i = 1961 ∨ i = 1962 ∨ i = 1963 ∨ i = 1964 ∨ i = 1965 ∨ i = 1966 ∨ i = 1967 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 43 0 0 (by decide))
  · exact (m.bitC 43 0 1 (by decide))
  · exact (m.bitC 43 0 2 (by decide))
  · exact (m.bitC 43 0 3 (by decide))
  · exact (m.bitC 43 0 4 (by decide))
  · exact (m.bitC 43 0 5 (by decide))
  · exact (m.bitC 44 0 0 (by decide))
  · exact (m.bitC 44 0 1 (by decide))
  · exact (m.bitC 44 0 2 (by decide))
  · exact (m.bitC 44 0 3 (by decide))
  · exact (m.bitC 44 0 4 (by decide))
  · exact (m.bitC 44 0 5 (by decide))
  · exact (m.bitC 45 0 0 (by decide))
  · exact (m.bitC 45 0 1 (by decide))
  · exact (m.bitC 45 0 2 (by decide))
  · exact (m.bitC 45 0 3 (by decide))

theorem pg123 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1968 ≤ i) (hhi : i < 1984) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1968 ∨ i = 1969 ∨ i = 1970 ∨ i = 1971 ∨ i = 1972 ∨ i = 1973 ∨ i = 1974 ∨ i = 1975 ∨ i = 1976 ∨ i = 1977 ∨ i = 1978 ∨ i = 1979 ∨ i = 1980 ∨ i = 1981 ∨ i = 1982 ∨ i = 1983 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 45 0 4 (by decide))
  · exact (m.bitC 45 0 5 (by decide))
  · exact (m.bitC 46 0 0 (by decide))
  · exact (m.bitC 46 0 1 (by decide))
  · exact (m.bitC 46 0 2 (by decide))
  · exact (m.bitC 46 0 3 (by decide))
  · exact (m.bitC 46 0 4 (by decide))
  · exact (m.bitC 46 0 5 (by decide))
  · exact (m.bitC 47 0 0 (by decide))
  · exact (m.bitC 47 0 1 (by decide))
  · exact (m.bitC 47 0 2 (by decide))
  · exact (m.bitC 47 0 3 (by decide))
  · exact (m.bitC 47 0 4 (by decide))
  · exact (m.bitC 47 0 5 (by decide))
  · exact (m.bitC 48 0 0 (by decide))
  · exact (m.bitC 48 0 1 (by decide))

theorem pg124 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 1984 ≤ i) (hhi : i < 2000) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 1984 ∨ i = 1985 ∨ i = 1986 ∨ i = 1987 ∨ i = 1988 ∨ i = 1989 ∨ i = 1990 ∨ i = 1991 ∨ i = 1992 ∨ i = 1993 ∨ i = 1994 ∨ i = 1995 ∨ i = 1996 ∨ i = 1997 ∨ i = 1998 ∨ i = 1999 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 48 0 2 (by decide))
  · exact (m.bitC 48 0 3 (by decide))
  · exact (m.bitC 48 0 4 (by decide))
  · exact (m.bitC 48 0 5 (by decide))
  · exact (m.bitC 49 0 0 (by decide))
  · exact (m.bitC 49 0 1 (by decide))
  · exact (m.bitC 49 0 2 (by decide))
  · exact (m.bitC 49 0 3 (by decide))
  · exact (m.bitC 49 0 4 (by decide))
  · exact (m.bitC 49 0 5 (by decide))
  · exact (m.bitC 50 0 0 (by decide))
  · exact (m.bitC 50 0 1 (by decide))
  · exact (m.bitC 50 0 2 (by decide))
  · exact (m.bitC 50 0 3 (by decide))
  · exact (m.bitC 50 0 4 (by decide))
  · exact (m.bitC 50 0 5 (by decide))

theorem pg125 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2000 ≤ i) (hhi : i < 2016) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2000 ∨ i = 2001 ∨ i = 2002 ∨ i = 2003 ∨ i = 2004 ∨ i = 2005 ∨ i = 2006 ∨ i = 2007 ∨ i = 2008 ∨ i = 2009 ∨ i = 2010 ∨ i = 2011 ∨ i = 2012 ∨ i = 2013 ∨ i = 2014 ∨ i = 2015 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 51 0 0 (by decide))
  · exact (m.bitC 51 0 1 (by decide))
  · exact (m.bitC 51 0 2 (by decide))
  · exact (m.bitC 51 0 3 (by decide))
  · exact (m.bitC 51 0 4 (by decide))
  · exact (m.bitC 51 0 5 (by decide))
  · exact (m.bitC 52 0 0 (by decide))
  · exact (m.bitC 52 0 1 (by decide))
  · exact (m.bitC 52 0 2 (by decide))
  · exact (m.bitC 52 0 3 (by decide))
  · exact (m.bitC 52 0 4 (by decide))
  · exact (m.bitC 52 0 5 (by decide))
  · exact (m.bitC 53 0 0 (by decide))
  · exact (m.bitC 53 0 1 (by decide))
  · exact (m.bitC 53 0 2 (by decide))
  · exact (m.bitC 53 0 3 (by decide))

theorem pg126 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2016 ≤ i) (hhi : i < 2032) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2016 ∨ i = 2017 ∨ i = 2018 ∨ i = 2019 ∨ i = 2020 ∨ i = 2021 ∨ i = 2022 ∨ i = 2023 ∨ i = 2024 ∨ i = 2025 ∨ i = 2026 ∨ i = 2027 ∨ i = 2028 ∨ i = 2029 ∨ i = 2030 ∨ i = 2031 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 53 0 4 (by decide))
  · exact (m.bitC 53 0 5 (by decide))
  · exact (m.bitC 54 0 0 (by decide))
  · exact (m.bitC 54 0 1 (by decide))
  · exact (m.bitC 54 0 2 (by decide))
  · exact (m.bitC 54 0 3 (by decide))
  · exact (m.bitC 54 0 4 (by decide))
  · exact (m.bitC 54 0 5 (by decide))
  · exact (m.bitC 55 0 0 (by decide))
  · exact (m.bitC 55 0 1 (by decide))
  · exact (m.bitC 55 0 2 (by decide))
  · exact (m.bitC 55 0 3 (by decide))
  · exact (m.bitC 55 0 4 (by decide))
  · exact (m.bitC 55 0 5 (by decide))
  · exact (m.bitC 56 0 0 (by decide))
  · exact (m.bitC 56 0 1 (by decide))

theorem pg127 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2032 ≤ i) (hhi : i < 2048) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2032 ∨ i = 2033 ∨ i = 2034 ∨ i = 2035 ∨ i = 2036 ∨ i = 2037 ∨ i = 2038 ∨ i = 2039 ∨ i = 2040 ∨ i = 2041 ∨ i = 2042 ∨ i = 2043 ∨ i = 2044 ∨ i = 2045 ∨ i = 2046 ∨ i = 2047 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 56 0 2 (by decide))
  · exact (m.bitC 56 0 3 (by decide))
  · exact (m.bitC 56 0 4 (by decide))
  · exact (m.bitC 56 0 5 (by decide))
  · exact (m.bitC 57 0 0 (by decide))
  · exact (m.bitC 57 0 1 (by decide))
  · exact (m.bitC 57 0 2 (by decide))
  · exact (m.bitC 57 0 3 (by decide))
  · exact (m.bitC 57 0 4 (by decide))
  · exact (m.bitC 57 0 5 (by decide))
  · exact (m.bitC 58 0 0 (by decide))
  · exact (m.bitC 58 0 1 (by decide))
  · exact (m.bitC 58 0 2 (by decide))
  · exact (m.bitC 58 0 3 (by decide))
  · exact (m.bitC 58 0 4 (by decide))
  · exact (m.bitC 58 0 5 (by decide))

theorem pg128 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2048 ≤ i) (hhi : i < 2064) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2048 ∨ i = 2049 ∨ i = 2050 ∨ i = 2051 ∨ i = 2052 ∨ i = 2053 ∨ i = 2054 ∨ i = 2055 ∨ i = 2056 ∨ i = 2057 ∨ i = 2058 ∨ i = 2059 ∨ i = 2060 ∨ i = 2061 ∨ i = 2062 ∨ i = 2063 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 59 0 0 (by decide))
  · exact (m.bitC 59 0 1 (by decide))
  · exact (m.bitC 59 0 2 (by decide))
  · exact (m.bitC 59 0 3 (by decide))
  · exact (m.bitC 59 0 4 (by decide))
  · exact (m.bitC 59 0 5 (by decide))
  · exact (m.bitC 60 0 0 (by decide))
  · exact (m.bitC 60 0 1 (by decide))
  · exact (m.bitC 60 0 2 (by decide))
  · exact (m.bitC 60 0 3 (by decide))
  · exact (m.bitC 60 0 4 (by decide))
  · exact (m.bitC 60 0 5 (by decide))
  · exact (m.bitC 61 0 0 (by decide))
  · exact (m.bitC 61 0 1 (by decide))
  · exact (m.bitC 61 0 2 (by decide))
  · exact (m.bitC 61 0 3 (by decide))

theorem pg129 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2064 ≤ i) (hhi : i < 2080) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2064 ∨ i = 2065 ∨ i = 2066 ∨ i = 2067 ∨ i = 2068 ∨ i = 2069 ∨ i = 2070 ∨ i = 2071 ∨ i = 2072 ∨ i = 2073 ∨ i = 2074 ∨ i = 2075 ∨ i = 2076 ∨ i = 2077 ∨ i = 2078 ∨ i = 2079 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 61 0 4 (by decide))
  · exact (m.bitC 61 0 5 (by decide))
  · exact (m.bitC 62 0 0 (by decide))
  · exact (m.bitC 62 0 1 (by decide))
  · exact (m.bitC 62 0 2 (by decide))
  · exact (m.bitC 62 0 3 (by decide))
  · exact (m.bitC 62 0 4 (by decide))
  · exact (m.bitC 62 0 5 (by decide))
  · exact (m.bitC 0 1 0 (by decide))
  · exact (m.conC 6 (by decide))
  · exact (m.bitC 0 1 1 (by decide))
  · exact (m.conC 7 (by decide))
  · exact (m.bitC 0 1 2 (by decide))
  · exact (m.conC 8 (by decide))
  · exact (m.bitC 0 1 3 (by decide))
  · exact (m.conC 9 (by decide))

theorem pg130 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2080 ≤ i) (hhi : i < 2096) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2080 ∨ i = 2081 ∨ i = 2082 ∨ i = 2083 ∨ i = 2084 ∨ i = 2085 ∨ i = 2086 ∨ i = 2087 ∨ i = 2088 ∨ i = 2089 ∨ i = 2090 ∨ i = 2091 ∨ i = 2092 ∨ i = 2093 ∨ i = 2094 ∨ i = 2095 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 0 1 4 (by decide))
  · exact (m.conC 10 (by decide))
  · exact (m.bitC 0 1 5 (by decide))
  · exact (m.conC 11 (by decide))
  · exact (m.bitC 1 1 0 (by decide))
  · exact (m.bitC 1 1 1 (by decide))
  · exact (m.bitC 1 1 2 (by decide))
  · exact (m.bitC 1 1 3 (by decide))
  · exact (m.bitC 1 1 4 (by decide))
  · exact (m.bitC 1 1 5 (by decide))
  · exact (m.bitC 2 1 0 (by decide))
  · exact (m.bitC 2 1 1 (by decide))
  · exact (m.bitC 2 1 2 (by decide))
  · exact (m.bitC 2 1 3 (by decide))
  · exact (m.bitC 2 1 4 (by decide))
  · exact (m.bitC 2 1 5 (by decide))

theorem pg131 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2096 ≤ i) (hhi : i < 2112) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2096 ∨ i = 2097 ∨ i = 2098 ∨ i = 2099 ∨ i = 2100 ∨ i = 2101 ∨ i = 2102 ∨ i = 2103 ∨ i = 2104 ∨ i = 2105 ∨ i = 2106 ∨ i = 2107 ∨ i = 2108 ∨ i = 2109 ∨ i = 2110 ∨ i = 2111 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 3 1 0 (by decide))
  · exact (m.bitC 3 1 1 (by decide))
  · exact (m.bitC 3 1 2 (by decide))
  · exact (m.bitC 3 1 3 (by decide))
  · exact (m.bitC 3 1 4 (by decide))
  · exact (m.bitC 3 1 5 (by decide))
  · exact (m.bitC 5 1 0 (by decide))
  · exact (m.bitC 5 1 1 (by decide))
  · exact (m.bitC 5 1 2 (by decide))
  · exact (m.bitC 5 1 3 (by decide))
  · exact (m.bitC 5 1 4 (by decide))
  · exact (m.bitC 5 1 5 (by decide))
  · exact (m.bitC 6 1 0 (by decide))
  · exact (m.bitC 6 1 1 (by decide))
  · exact (m.bitC 6 1 2 (by decide))
  · exact (m.bitC 6 1 3 (by decide))

theorem pg132 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2112 ≤ i) (hhi : i < 2128) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2112 ∨ i = 2113 ∨ i = 2114 ∨ i = 2115 ∨ i = 2116 ∨ i = 2117 ∨ i = 2118 ∨ i = 2119 ∨ i = 2120 ∨ i = 2121 ∨ i = 2122 ∨ i = 2123 ∨ i = 2124 ∨ i = 2125 ∨ i = 2126 ∨ i = 2127 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 6 1 4 (by decide))
  · exact (m.bitC 6 1 5 (by decide))
  · exact (m.bitC 7 1 0 (by decide))
  · exact (m.bitC 7 1 1 (by decide))
  · exact (m.bitC 7 1 2 (by decide))
  · exact (m.bitC 7 1 3 (by decide))
  · exact (m.bitC 7 1 4 (by decide))
  · exact (m.bitC 7 1 5 (by decide))
  · exact (m.bitC 9 1 0 (by decide))
  · exact (m.bitC 9 1 1 (by decide))
  · exact (m.bitC 9 1 2 (by decide))
  · exact (m.bitC 9 1 3 (by decide))
  · exact (m.bitC 9 1 4 (by decide))
  · exact (m.bitC 9 1 5 (by decide))
  · exact (m.bitC 10 1 0 (by decide))
  · exact (m.bitC 10 1 1 (by decide))

theorem pg133 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2128 ≤ i) (hhi : i < 2144) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2128 ∨ i = 2129 ∨ i = 2130 ∨ i = 2131 ∨ i = 2132 ∨ i = 2133 ∨ i = 2134 ∨ i = 2135 ∨ i = 2136 ∨ i = 2137 ∨ i = 2138 ∨ i = 2139 ∨ i = 2140 ∨ i = 2141 ∨ i = 2142 ∨ i = 2143 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 10 1 2 (by decide))
  · exact (m.bitC 10 1 3 (by decide))
  · exact (m.bitC 10 1 4 (by decide))
  · exact (m.bitC 10 1 5 (by decide))
  · exact (m.bitC 11 1 0 (by decide))
  · exact (m.bitC 11 1 1 (by decide))
  · exact (m.bitC 11 1 2 (by decide))
  · exact (m.bitC 11 1 3 (by decide))
  · exact (m.bitC 11 1 4 (by decide))
  · exact (m.bitC 11 1 5 (by decide))
  · exact (m.bitC 12 1 0 (by decide))
  · exact (m.bitC 12 1 1 (by decide))
  · exact (m.bitC 12 1 2 (by decide))
  · exact (m.bitC 12 1 3 (by decide))
  · exact (m.bitC 12 1 4 (by decide))
  · exact (m.bitC 12 1 5 (by decide))

theorem pg134 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2144 ≤ i) (hhi : i < 2160) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2144 ∨ i = 2145 ∨ i = 2146 ∨ i = 2147 ∨ i = 2148 ∨ i = 2149 ∨ i = 2150 ∨ i = 2151 ∨ i = 2152 ∨ i = 2153 ∨ i = 2154 ∨ i = 2155 ∨ i = 2156 ∨ i = 2157 ∨ i = 2158 ∨ i = 2159 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 13 1 0 (by decide))
  · exact (m.bitC 13 1 1 (by decide))
  · exact (m.bitC 13 1 2 (by decide))
  · exact (m.bitC 13 1 3 (by decide))
  · exact (m.bitC 13 1 4 (by decide))
  · exact (m.bitC 13 1 5 (by decide))
  · exact (m.bitC 14 1 0 (by decide))
  · exact (m.bitC 14 1 1 (by decide))
  · exact (m.bitC 14 1 2 (by decide))
  · exact (m.bitC 14 1 3 (by decide))
  · exact (m.bitC 14 1 4 (by decide))
  · exact (m.bitC 14 1 5 (by decide))
  · exact (m.bitC 17 1 0 (by decide))
  · exact (m.bitC 17 1 1 (by decide))
  · exact (m.bitC 17 1 2 (by decide))
  · exact (m.bitC 17 1 3 (by decide))

theorem pg135 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2160 ≤ i) (hhi : i < 2176) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2160 ∨ i = 2161 ∨ i = 2162 ∨ i = 2163 ∨ i = 2164 ∨ i = 2165 ∨ i = 2166 ∨ i = 2167 ∨ i = 2168 ∨ i = 2169 ∨ i = 2170 ∨ i = 2171 ∨ i = 2172 ∨ i = 2173 ∨ i = 2174 ∨ i = 2175 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 17 1 4 (by decide))
  · exact (m.bitC 17 1 5 (by decide))
  · exact (m.bitC 18 1 0 (by decide))
  · exact (m.bitC 18 1 1 (by decide))
  · exact (m.bitC 18 1 2 (by decide))
  · exact (m.bitC 18 1 3 (by decide))
  · exact (m.bitC 18 1 4 (by decide))
  · exact (m.bitC 18 1 5 (by decide))
  · exact (m.bitC 20 1 0 (by decide))
  · exact (m.bitC 20 1 1 (by decide))
  · exact (m.bitC 20 1 2 (by decide))
  · exact (m.bitC 20 1 3 (by decide))
  · exact (m.bitC 20 1 4 (by decide))
  · exact (m.bitC 20 1 5 (by decide))
  · exact (m.bitC 21 1 0 (by decide))
  · exact (m.bitC 21 1 1 (by decide))

theorem pg136 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2176 ≤ i) (hhi : i < 2192) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2176 ∨ i = 2177 ∨ i = 2178 ∨ i = 2179 ∨ i = 2180 ∨ i = 2181 ∨ i = 2182 ∨ i = 2183 ∨ i = 2184 ∨ i = 2185 ∨ i = 2186 ∨ i = 2187 ∨ i = 2188 ∨ i = 2189 ∨ i = 2190 ∨ i = 2191 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 21 1 2 (by decide))
  · exact (m.bitC 21 1 3 (by decide))
  · exact (m.bitC 21 1 4 (by decide))
  · exact (m.bitC 21 1 5 (by decide))
  · exact (m.bitC 22 1 0 (by decide))
  · exact (m.bitC 22 1 1 (by decide))
  · exact (m.bitC 22 1 2 (by decide))
  · exact (m.bitC 22 1 3 (by decide))
  · exact (m.bitC 22 1 4 (by decide))
  · exact (m.bitC 22 1 5 (by decide))
  · exact (m.bitC 24 1 0 (by decide))
  · exact (m.bitC 24 1 1 (by decide))
  · exact (m.bitC 24 1 2 (by decide))
  · exact (m.bitC 24 1 3 (by decide))
  · exact (m.bitC 24 1 4 (by decide))
  · exact (m.bitC 24 1 5 (by decide))

theorem pg137 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2192 ≤ i) (hhi : i < 2208) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2192 ∨ i = 2193 ∨ i = 2194 ∨ i = 2195 ∨ i = 2196 ∨ i = 2197 ∨ i = 2198 ∨ i = 2199 ∨ i = 2200 ∨ i = 2201 ∨ i = 2202 ∨ i = 2203 ∨ i = 2204 ∨ i = 2205 ∨ i = 2206 ∨ i = 2207 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 25 1 0 (by decide))
  · exact (m.bitC 25 1 1 (by decide))
  · exact (m.bitC 25 1 2 (by decide))
  · exact (m.bitC 25 1 3 (by decide))
  · exact (m.bitC 25 1 4 (by decide))
  · exact (m.bitC 25 1 5 (by decide))
  · exact (m.bitC 26 1 0 (by decide))
  · exact (m.bitC 26 1 1 (by decide))
  · exact (m.bitC 26 1 2 (by decide))
  · exact (m.bitC 26 1 3 (by decide))
  · exact (m.bitC 26 1 4 (by decide))
  · exact (m.bitC 26 1 5 (by decide))
  · exact (m.bitC 27 1 1 (by decide))
  · exact (m.bitC 27 1 2 (by decide))
  · exact (m.bitC 27 1 3 (by decide))
  · exact (m.bitC 27 1 4 (by decide))

theorem pg138 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2208 ≤ i) (hhi : i < 2224) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2208 ∨ i = 2209 ∨ i = 2210 ∨ i = 2211 ∨ i = 2212 ∨ i = 2213 ∨ i = 2214 ∨ i = 2215 ∨ i = 2216 ∨ i = 2217 ∨ i = 2218 ∨ i = 2219 ∨ i = 2220 ∨ i = 2221 ∨ i = 2222 ∨ i = 2223 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 27 1 5 (by decide))
  · exact (m.bitC 28 1 0 (by decide))
  · exact (m.bitC 28 1 1 (by decide))
  · exact (m.bitC 28 1 2 (by decide))
  · exact (m.bitC 28 1 3 (by decide))
  · exact (m.bitC 28 1 4 (by decide))
  · exact (m.bitC 28 1 5 (by decide))
  · exact (m.bitC 29 1 0 (by decide))
  · exact (m.bitC 29 1 1 (by decide))
  · exact (m.bitC 29 1 2 (by decide))
  · exact (m.bitC 29 1 3 (by decide))
  · exact (m.bitC 29 1 4 (by decide))
  · exact (m.bitC 29 1 5 (by decide))
  · exact (m.bitC 30 1 0 (by decide))
  · exact (m.bitC 30 1 1 (by decide))
  · exact (m.bitC 30 1 2 (by decide))

theorem pg139 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2224 ≤ i) (hhi : i < 2240) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2224 ∨ i = 2225 ∨ i = 2226 ∨ i = 2227 ∨ i = 2228 ∨ i = 2229 ∨ i = 2230 ∨ i = 2231 ∨ i = 2232 ∨ i = 2233 ∨ i = 2234 ∨ i = 2235 ∨ i = 2236 ∨ i = 2237 ∨ i = 2238 ∨ i = 2239 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 30 1 3 (by decide))
  · exact (m.bitC 30 1 4 (by decide))
  · exact (m.bitC 30 1 5 (by decide))
  · exact (m.bitC 31 1 0 (by decide))
  · exact (m.bitC 31 1 1 (by decide))
  · exact (m.bitC 31 1 2 (by decide))
  · exact (m.bitC 31 1 3 (by decide))
  · exact (m.bitC 31 1 4 (by decide))
  · exact (m.bitC 31 1 5 (by decide))
  · exact (m.bitC 33 1 0 (by decide))
  · exact (m.bitC 33 1 1 (by decide))
  · exact (m.bitC 33 1 2 (by decide))
  · exact (m.bitC 33 1 3 (by decide))
  · exact (m.bitC 33 1 4 (by decide))
  · exact (m.bitC 33 1 5 (by decide))
  · exact (m.bitC 34 1 0 (by decide))

theorem pg140 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2240 ≤ i) (hhi : i < 2256) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2240 ∨ i = 2241 ∨ i = 2242 ∨ i = 2243 ∨ i = 2244 ∨ i = 2245 ∨ i = 2246 ∨ i = 2247 ∨ i = 2248 ∨ i = 2249 ∨ i = 2250 ∨ i = 2251 ∨ i = 2252 ∨ i = 2253 ∨ i = 2254 ∨ i = 2255 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 34 1 1 (by decide))
  · exact (m.bitC 34 1 2 (by decide))
  · exact (m.bitC 34 1 3 (by decide))
  · exact (m.bitC 34 1 4 (by decide))
  · exact (m.bitC 34 1 5 (by decide))
  · exact (m.bitC 35 1 0 (by decide))
  · exact (m.bitC 35 1 1 (by decide))
  · exact (m.bitC 35 1 2 (by decide))
  · exact (m.bitC 35 1 3 (by decide))
  · exact (m.bitC 35 1 4 (by decide))
  · exact (m.bitC 35 1 5 (by decide))
  · exact (m.bitC 36 1 0 (by decide))
  · exact (m.bitC 36 1 1 (by decide))
  · exact (m.bitC 36 1 2 (by decide))
  · exact (m.bitC 36 1 3 (by decide))
  · exact (m.bitC 36 1 4 (by decide))

theorem pg141 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2256 ≤ i) (hhi : i < 2272) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2256 ∨ i = 2257 ∨ i = 2258 ∨ i = 2259 ∨ i = 2260 ∨ i = 2261 ∨ i = 2262 ∨ i = 2263 ∨ i = 2264 ∨ i = 2265 ∨ i = 2266 ∨ i = 2267 ∨ i = 2268 ∨ i = 2269 ∨ i = 2270 ∨ i = 2271 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 36 1 5 (by decide))
  · exact (m.bitC 37 1 0 (by decide))
  · exact (m.bitC 37 1 1 (by decide))
  · exact (m.bitC 37 1 2 (by decide))
  · exact (m.bitC 37 1 3 (by decide))
  · exact (m.bitC 37 1 4 (by decide))
  · exact (m.bitC 37 1 5 (by decide))
  · exact (m.bitC 38 1 0 (by decide))
  · exact (m.bitC 38 1 1 (by decide))
  · exact (m.bitC 38 1 2 (by decide))
  · exact (m.bitC 38 1 3 (by decide))
  · exact (m.bitC 38 1 4 (by decide))
  · exact (m.bitC 38 1 5 (by decide))
  · exact (m.bitC 39 1 0 (by decide))
  · exact (m.bitC 39 1 1 (by decide))
  · exact (m.bitC 39 1 2 (by decide))

theorem pg142 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2272 ≤ i) (hhi : i < 2288) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2272 ∨ i = 2273 ∨ i = 2274 ∨ i = 2275 ∨ i = 2276 ∨ i = 2277 ∨ i = 2278 ∨ i = 2279 ∨ i = 2280 ∨ i = 2281 ∨ i = 2282 ∨ i = 2283 ∨ i = 2284 ∨ i = 2285 ∨ i = 2286 ∨ i = 2287 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 39 1 3 (by decide))
  · exact (m.bitC 39 1 4 (by decide))
  · exact (m.bitC 40 1 0 (by decide))
  · exact (m.bitC 40 1 1 (by decide))
  · exact (m.bitC 40 1 2 (by decide))
  · exact (m.bitC 40 1 3 (by decide))
  · exact (m.bitC 40 1 4 (by decide))
  · exact (m.bitC 40 1 5 (by decide))
  · exact (m.bitC 41 1 0 (by decide))
  · exact (m.bitC 41 1 1 (by decide))
  · exact (m.bitC 41 1 2 (by decide))
  · exact (m.bitC 41 1 3 (by decide))
  · exact (m.bitC 41 1 4 (by decide))
  · exact (m.bitC 41 1 5 (by decide))
  · exact (m.bitC 42 1 0 (by decide))
  · exact (m.bitC 42 1 1 (by decide))

theorem pg143 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2288 ≤ i) (hhi : i < 2304) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2288 ∨ i = 2289 ∨ i = 2290 ∨ i = 2291 ∨ i = 2292 ∨ i = 2293 ∨ i = 2294 ∨ i = 2295 ∨ i = 2296 ∨ i = 2297 ∨ i = 2298 ∨ i = 2299 ∨ i = 2300 ∨ i = 2301 ∨ i = 2302 ∨ i = 2303 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 42 1 2 (by decide))
  · exact (m.bitC 42 1 3 (by decide))
  · exact (m.bitC 42 1 4 (by decide))
  · exact (m.bitC 42 1 5 (by decide))
  · exact (m.bitC 43 1 1 (by decide))
  · exact (m.bitC 43 1 2 (by decide))
  · exact (m.bitC 43 1 3 (by decide))
  · exact (m.bitC 43 1 4 (by decide))
  · exact (m.bitC 44 1 0 (by decide))
  · exact (m.bitC 44 1 1 (by decide))
  · exact (m.bitC 44 1 2 (by decide))
  · exact (m.bitC 44 1 3 (by decide))
  · exact (m.bitC 44 1 4 (by decide))
  · exact (m.bitC 44 1 5 (by decide))
  · exact (m.bitC 45 1 0 (by decide))
  · exact (m.bitC 45 1 1 (by decide))

theorem pg144 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2304 ≤ i) (hhi : i < 2320) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2304 ∨ i = 2305 ∨ i = 2306 ∨ i = 2307 ∨ i = 2308 ∨ i = 2309 ∨ i = 2310 ∨ i = 2311 ∨ i = 2312 ∨ i = 2313 ∨ i = 2314 ∨ i = 2315 ∨ i = 2316 ∨ i = 2317 ∨ i = 2318 ∨ i = 2319 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 45 1 2 (by decide))
  · exact (m.bitC 45 1 3 (by decide))
  · exact (m.bitC 45 1 4 (by decide))
  · exact (m.bitC 45 1 5 (by decide))
  · exact (m.bitC 46 1 0 (by decide))
  · exact (m.bitC 46 1 1 (by decide))
  · exact (m.bitC 46 1 2 (by decide))
  · exact (m.bitC 46 1 3 (by decide))
  · exact (m.bitC 46 1 4 (by decide))
  · exact (m.bitC 46 1 5 (by decide))
  · exact (m.bitC 47 1 0 (by decide))
  · exact (m.bitC 47 1 1 (by decide))
  · exact (m.bitC 47 1 2 (by decide))
  · exact (m.bitC 47 1 3 (by decide))
  · exact (m.bitC 47 1 4 (by decide))
  · exact (m.bitC 47 1 5 (by decide))

theorem pg145 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2320 ≤ i) (hhi : i < 2336) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2320 ∨ i = 2321 ∨ i = 2322 ∨ i = 2323 ∨ i = 2324 ∨ i = 2325 ∨ i = 2326 ∨ i = 2327 ∨ i = 2328 ∨ i = 2329 ∨ i = 2330 ∨ i = 2331 ∨ i = 2332 ∨ i = 2333 ∨ i = 2334 ∨ i = 2335 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 48 1 0 (by decide))
  · exact (m.bitC 48 1 1 (by decide))
  · exact (m.bitC 48 1 2 (by decide))
  · exact (m.bitC 48 1 3 (by decide))
  · exact (m.bitC 48 1 4 (by decide))
  · exact (m.bitC 48 1 5 (by decide))
  · exact (m.bitC 49 1 1 (by decide))
  · exact (m.bitC 49 1 2 (by decide))
  · exact (m.bitC 49 1 3 (by decide))
  · exact (m.bitC 49 1 4 (by decide))
  · exact (m.bitC 49 1 5 (by decide))
  · exact (m.bitC 50 1 0 (by decide))
  · exact (m.bitC 50 1 1 (by decide))
  · exact (m.bitC 50 1 2 (by decide))
  · exact (m.bitC 50 1 3 (by decide))
  · exact (m.bitC 50 1 4 (by decide))

theorem pg146 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2336 ≤ i) (hhi : i < 2352) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2336 ∨ i = 2337 ∨ i = 2338 ∨ i = 2339 ∨ i = 2340 ∨ i = 2341 ∨ i = 2342 ∨ i = 2343 ∨ i = 2344 ∨ i = 2345 ∨ i = 2346 ∨ i = 2347 ∨ i = 2348 ∨ i = 2349 ∨ i = 2350 ∨ i = 2351 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 50 1 5 (by decide))
  · exact (m.bitC 51 1 0 (by decide))
  · exact (m.bitC 51 1 1 (by decide))
  · exact (m.bitC 51 1 2 (by decide))
  · exact (m.bitC 51 1 3 (by decide))
  · exact (m.bitC 51 1 4 (by decide))
  · exact (m.bitC 51 1 5 (by decide))
  · exact (m.bitC 52 1 0 (by decide))
  · exact (m.bitC 52 1 1 (by decide))
  · exact (m.bitC 52 1 2 (by decide))
  · exact (m.bitC 52 1 3 (by decide))
  · exact (m.bitC 52 1 4 (by decide))
  · exact (m.bitC 52 1 5 (by decide))
  · exact (m.bitC 53 1 0 (by decide))
  · exact (m.bitC 53 1 1 (by decide))
  · exact (m.bitC 53 1 2 (by decide))

theorem pg147 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2352 ≤ i) (hhi : i < 2368) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2352 ∨ i = 2353 ∨ i = 2354 ∨ i = 2355 ∨ i = 2356 ∨ i = 2357 ∨ i = 2358 ∨ i = 2359 ∨ i = 2360 ∨ i = 2361 ∨ i = 2362 ∨ i = 2363 ∨ i = 2364 ∨ i = 2365 ∨ i = 2366 ∨ i = 2367 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 53 1 3 (by decide))
  · exact (m.bitC 53 1 4 (by decide))
  · exact (m.bitC 53 1 5 (by decide))
  · exact (m.bitC 54 1 0 (by decide))
  · exact (m.bitC 54 1 1 (by decide))
  · exact (m.bitC 54 1 2 (by decide))
  · exact (m.bitC 54 1 3 (by decide))
  · exact (m.bitC 54 1 4 (by decide))
  · exact (m.bitC 54 1 5 (by decide))
  · exact (m.bitC 55 1 0 (by decide))
  · exact (m.bitC 55 1 1 (by decide))
  · exact (m.bitC 55 1 2 (by decide))
  · exact (m.bitC 55 1 3 (by decide))
  · exact (m.bitC 55 1 4 (by decide))
  · exact (m.bitC 55 1 5 (by decide))
  · exact (m.bitC 56 1 0 (by decide))

theorem pg148 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2368 ≤ i) (hhi : i < 2384) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2368 ∨ i = 2369 ∨ i = 2370 ∨ i = 2371 ∨ i = 2372 ∨ i = 2373 ∨ i = 2374 ∨ i = 2375 ∨ i = 2376 ∨ i = 2377 ∨ i = 2378 ∨ i = 2379 ∨ i = 2380 ∨ i = 2381 ∨ i = 2382 ∨ i = 2383 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 56 1 1 (by decide))
  · exact (m.bitC 56 1 2 (by decide))
  · exact (m.bitC 56 1 3 (by decide))
  · exact (m.bitC 56 1 4 (by decide))
  · exact (m.bitC 56 1 5 (by decide))
  · exact (m.bitC 57 1 0 (by decide))
  · exact (m.bitC 57 1 1 (by decide))
  · exact (m.bitC 57 1 2 (by decide))
  · exact (m.bitC 57 1 3 (by decide))
  · exact (m.bitC 57 1 4 (by decide))
  · exact (m.bitC 57 1 5 (by decide))
  · exact (m.bitC 58 1 0 (by decide))
  · exact (m.bitC 58 1 1 (by decide))
  · exact (m.bitC 58 1 2 (by decide))
  · exact (m.bitC 58 1 3 (by decide))
  · exact (m.bitC 58 1 4 (by decide))

theorem pg149 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2384 ≤ i) (hhi : i < 2400) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2384 ∨ i = 2385 ∨ i = 2386 ∨ i = 2387 ∨ i = 2388 ∨ i = 2389 ∨ i = 2390 ∨ i = 2391 ∨ i = 2392 ∨ i = 2393 ∨ i = 2394 ∨ i = 2395 ∨ i = 2396 ∨ i = 2397 ∨ i = 2398 ∨ i = 2399 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 58 1 5 (by decide))
  · exact (m.bitC 59 1 0 (by decide))
  · exact (m.bitC 59 1 1 (by decide))
  · exact (m.bitC 59 1 2 (by decide))
  · exact (m.bitC 59 1 3 (by decide))
  · exact (m.bitC 59 1 4 (by decide))
  · exact (m.bitC 59 1 5 (by decide))
  · exact (m.bitC 60 1 0 (by decide))
  · exact (m.bitC 60 1 1 (by decide))
  · exact (m.bitC 60 1 2 (by decide))
  · exact (m.bitC 60 1 3 (by decide))
  · exact (m.bitC 60 1 4 (by decide))
  · exact (m.bitC 60 1 5 (by decide))
  · exact (m.bitC 61 1 0 (by decide))
  · exact (m.bitC 61 1 1 (by decide))
  · exact (m.bitC 61 1 2 (by decide))

theorem pg150 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2400 ≤ i) (hhi : i < 2416) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2400 ∨ i = 2401 ∨ i = 2402 ∨ i = 2403 ∨ i = 2404 ∨ i = 2405 ∨ i = 2406 ∨ i = 2407 ∨ i = 2408 ∨ i = 2409 ∨ i = 2410 ∨ i = 2411 ∨ i = 2412 ∨ i = 2413 ∨ i = 2414 ∨ i = 2415 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.bitC 61 1 3 (by decide))
  · exact (m.bitC 61 1 4 (by decide))
  · exact (m.bitC 61 1 5 (by decide))
  · exact (m.bitC 62 1 0 (by decide))
  · exact (m.bitC 62 1 1 (by decide))
  · exact (m.bitC 62 1 2 (by decide))
  · exact (m.bitC 62 1 3 (by decide))
  · exact (m.bitC 62 1 4 (by decide))
  · exact (m.bitC 62 1 5 (by decide))
  · exact (m.pairC 4 0 7 0 (by decide))
  · exact (m.pairC 4 1 7 0 (by decide))
  · exact (m.pairC 4 0 8 0 (by decide))
  · exact (m.pairC 4 0 8 1 (by decide))
  · exact (m.pairC 4 1 8 0 (by decide))
  · exact (m.pairC 4 1 8 1 (by decide))
  · exact (m.pairC 4 0 11 0 (by decide))

theorem pg151 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2416 ≤ i) (hhi : i < 2432) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2416 ∨ i = 2417 ∨ i = 2418 ∨ i = 2419 ∨ i = 2420 ∨ i = 2421 ∨ i = 2422 ∨ i = 2423 ∨ i = 2424 ∨ i = 2425 ∨ i = 2426 ∨ i = 2427 ∨ i = 2428 ∨ i = 2429 ∨ i = 2430 ∨ i = 2431 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 4 1 11 0 (by decide))
  · exact (m.pairC 4 0 16 0 (by decide))
  · exact (m.pairC 4 0 16 1 (by decide))
  · exact (m.pairC 4 1 16 0 (by decide))
  · exact (m.pairC 4 1 16 1 (by decide))
  · exact (m.pairC 4 0 19 0 (by decide))
  · exact (m.pairC 4 1 19 0 (by decide))
  · exact (m.pairC 4 0 21 0 (by decide))
  · exact (m.pairC 4 1 21 0 (by decide))
  · exact (m.pairC 4 0 22 0 (by decide))
  · exact (m.pairC 4 1 22 0 (by decide))
  · exact (m.pairC 4 0 25 0 (by decide))
  · exact (m.pairC 4 1 25 0 (by decide))
  · exact (m.pairC 4 0 26 0 (by decide))
  · exact (m.pairC 4 1 26 0 (by decide))
  · exact (m.pairC 4 0 32 0 (by decide))

theorem pg152 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2432 ≤ i) (hhi : i < 2448) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2432 ∨ i = 2433 ∨ i = 2434 ∨ i = 2435 ∨ i = 2436 ∨ i = 2437 ∨ i = 2438 ∨ i = 2439 ∨ i = 2440 ∨ i = 2441 ∨ i = 2442 ∨ i = 2443 ∨ i = 2444 ∨ i = 2445 ∨ i = 2446 ∨ i = 2447 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 4 0 32 1 (by decide))
  · exact (m.pairC 4 1 32 0 (by decide))
  · exact (m.pairC 4 1 32 1 (by decide))
  · exact (m.pairC 4 0 35 0 (by decide))
  · exact (m.pairC 4 1 35 0 (by decide))
  · exact (m.pairC 4 0 37 0 (by decide))
  · exact (m.pairC 4 1 37 0 (by decide))
  · exact (m.pairC 4 0 38 0 (by decide))
  · exact (m.pairC 4 1 38 0 (by decide))
  · exact (m.pairC 4 0 41 0 (by decide))
  · exact (m.pairC 4 1 41 0 (by decide))
  · exact (m.pairC 4 0 42 0 (by decide))
  · exact (m.pairC 4 1 42 0 (by decide))
  · exact (m.pairC 4 0 55 0 (by decide))
  · exact (m.pairC 4 1 55 0 (by decide))
  · exact (m.pairC 4 0 59 0 (by decide))

theorem pg153 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2448 ≤ i) (hhi : i < 2464) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2448 ∨ i = 2449 ∨ i = 2450 ∨ i = 2451 ∨ i = 2452 ∨ i = 2453 ∨ i = 2454 ∨ i = 2455 ∨ i = 2456 ∨ i = 2457 ∨ i = 2458 ∨ i = 2459 ∨ i = 2460 ∨ i = 2461 ∨ i = 2462 ∨ i = 2463 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 4 1 59 0 (by decide))
  · exact (m.pairC 4 0 61 0 (by decide))
  · exact (m.pairC 4 1 61 0 (by decide))
  · exact (m.pairC 4 0 62 0 (by decide))
  · exact (m.pairC 4 1 62 0 (by decide))
  · exact (m.pairC 7 0 8 0 (by decide))
  · exact (m.pairC 7 0 8 1 (by decide))
  · exact (m.pairC 7 0 11 0 (by decide))
  · exact (m.pairC 7 0 16 0 (by decide))
  · exact (m.pairC 7 0 16 1 (by decide))
  · exact (m.pairC 7 0 19 0 (by decide))
  · exact (m.pairC 7 0 21 0 (by decide))
  · exact (m.pairC 7 0 22 0 (by decide))
  · exact (m.pairC 7 0 25 0 (by decide))
  · exact (m.pairC 7 0 26 0 (by decide))
  · exact (m.pairC 7 0 32 0 (by decide))

theorem pg154 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2464 ≤ i) (hhi : i < 2480) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2464 ∨ i = 2465 ∨ i = 2466 ∨ i = 2467 ∨ i = 2468 ∨ i = 2469 ∨ i = 2470 ∨ i = 2471 ∨ i = 2472 ∨ i = 2473 ∨ i = 2474 ∨ i = 2475 ∨ i = 2476 ∨ i = 2477 ∨ i = 2478 ∨ i = 2479 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 7 0 32 1 (by decide))
  · exact (m.pairC 7 0 35 0 (by decide))
  · exact (m.pairC 7 0 37 0 (by decide))
  · exact (m.pairC 7 0 38 0 (by decide))
  · exact (m.pairC 7 0 41 0 (by decide))
  · exact (m.pairC 7 0 42 0 (by decide))
  · exact (m.pairC 7 0 55 0 (by decide))
  · exact (m.pairC 7 0 59 0 (by decide))
  · exact (m.pairC 7 0 61 0 (by decide))
  · exact (m.pairC 7 0 62 0 (by decide))
  · exact (m.pairC 8 0 11 0 (by decide))
  · exact (m.pairC 8 1 11 0 (by decide))
  · exact (m.pairC 8 0 16 0 (by decide))
  · exact (m.pairC 8 0 16 1 (by decide))
  · exact (m.pairC 8 1 16 0 (by decide))
  · exact (m.pairC 8 1 16 1 (by decide))

theorem pg155 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2480 ≤ i) (hhi : i < 2496) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2480 ∨ i = 2481 ∨ i = 2482 ∨ i = 2483 ∨ i = 2484 ∨ i = 2485 ∨ i = 2486 ∨ i = 2487 ∨ i = 2488 ∨ i = 2489 ∨ i = 2490 ∨ i = 2491 ∨ i = 2492 ∨ i = 2493 ∨ i = 2494 ∨ i = 2495 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 8 0 19 0 (by decide))
  · exact (m.pairC 8 1 19 0 (by decide))
  · exact (m.pairC 8 0 21 0 (by decide))
  · exact (m.pairC 8 1 21 0 (by decide))
  · exact (m.pairC 8 0 22 0 (by decide))
  · exact (m.pairC 8 1 22 0 (by decide))
  · exact (m.pairC 8 0 25 0 (by decide))
  · exact (m.pairC 8 1 25 0 (by decide))
  · exact (m.pairC 8 0 26 0 (by decide))
  · exact (m.pairC 8 1 26 0 (by decide))
  · exact (m.pairC 8 0 32 0 (by decide))
  · exact (m.pairC 8 0 32 1 (by decide))
  · exact (m.pairC 8 1 32 0 (by decide))
  · exact (m.pairC 8 1 32 1 (by decide))
  · exact (m.pairC 8 0 35 0 (by decide))
  · exact (m.pairC 8 1 35 0 (by decide))

theorem pg156 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2496 ≤ i) (hhi : i < 2512) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2496 ∨ i = 2497 ∨ i = 2498 ∨ i = 2499 ∨ i = 2500 ∨ i = 2501 ∨ i = 2502 ∨ i = 2503 ∨ i = 2504 ∨ i = 2505 ∨ i = 2506 ∨ i = 2507 ∨ i = 2508 ∨ i = 2509 ∨ i = 2510 ∨ i = 2511 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 8 0 37 0 (by decide))
  · exact (m.pairC 8 1 37 0 (by decide))
  · exact (m.pairC 8 0 38 0 (by decide))
  · exact (m.pairC 8 1 38 0 (by decide))
  · exact (m.pairC 8 0 41 0 (by decide))
  · exact (m.pairC 8 1 41 0 (by decide))
  · exact (m.pairC 8 0 42 0 (by decide))
  · exact (m.pairC 8 1 42 0 (by decide))
  · exact (m.pairC 8 0 55 0 (by decide))
  · exact (m.pairC 8 1 55 0 (by decide))
  · exact (m.pairC 8 0 59 0 (by decide))
  · exact (m.pairC 8 1 59 0 (by decide))
  · exact (m.pairC 8 0 61 0 (by decide))
  · exact (m.pairC 8 1 61 0 (by decide))
  · exact (m.pairC 8 0 62 0 (by decide))
  · exact (m.pairC 8 1 62 0 (by decide))

theorem pg157 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2512 ≤ i) (hhi : i < 2528) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2512 ∨ i = 2513 ∨ i = 2514 ∨ i = 2515 ∨ i = 2516 ∨ i = 2517 ∨ i = 2518 ∨ i = 2519 ∨ i = 2520 ∨ i = 2521 ∨ i = 2522 ∨ i = 2523 ∨ i = 2524 ∨ i = 2525 ∨ i = 2526 ∨ i = 2527 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 11 0 16 0 (by decide))
  · exact (m.pairC 11 0 16 1 (by decide))
  · exact (m.pairC 11 0 19 0 (by decide))
  · exact (m.pairC 11 0 21 0 (by decide))
  · exact (m.pairC 11 0 22 0 (by decide))
  · exact (m.pairC 11 0 25 0 (by decide))
  · exact (m.pairC 11 0 26 0 (by decide))
  · exact (m.pairC 11 0 32 0 (by decide))
  · exact (m.pairC 11 0 32 1 (by decide))
  · exact (m.pairC 11 0 35 0 (by decide))
  · exact (m.pairC 11 0 37 0 (by decide))
  · exact (m.pairC 11 0 38 0 (by decide))
  · exact (m.pairC 11 0 41 0 (by decide))
  · exact (m.pairC 11 0 42 0 (by decide))
  · exact (m.pairC 11 0 55 0 (by decide))
  · exact (m.pairC 11 0 59 0 (by decide))

theorem pg158 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2528 ≤ i) (hhi : i < 2544) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2528 ∨ i = 2529 ∨ i = 2530 ∨ i = 2531 ∨ i = 2532 ∨ i = 2533 ∨ i = 2534 ∨ i = 2535 ∨ i = 2536 ∨ i = 2537 ∨ i = 2538 ∨ i = 2539 ∨ i = 2540 ∨ i = 2541 ∨ i = 2542 ∨ i = 2543 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 11 0 61 0 (by decide))
  · exact (m.pairC 11 0 62 0 (by decide))
  · exact (m.pairC 16 0 19 0 (by decide))
  · exact (m.pairC 16 1 19 0 (by decide))
  · exact (m.pairC 16 0 21 0 (by decide))
  · exact (m.pairC 16 1 21 0 (by decide))
  · exact (m.pairC 16 0 22 0 (by decide))
  · exact (m.pairC 16 1 22 0 (by decide))
  · exact (m.pairC 16 0 25 0 (by decide))
  · exact (m.pairC 16 1 25 0 (by decide))
  · exact (m.pairC 16 0 26 0 (by decide))
  · exact (m.pairC 16 1 26 0 (by decide))
  · exact (m.pairC 16 0 32 0 (by decide))
  · exact (m.pairC 16 0 32 1 (by decide))
  · exact (m.pairC 16 1 32 0 (by decide))
  · exact (m.pairC 16 1 32 1 (by decide))

theorem pg159 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2544 ≤ i) (hhi : i < 2560) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2544 ∨ i = 2545 ∨ i = 2546 ∨ i = 2547 ∨ i = 2548 ∨ i = 2549 ∨ i = 2550 ∨ i = 2551 ∨ i = 2552 ∨ i = 2553 ∨ i = 2554 ∨ i = 2555 ∨ i = 2556 ∨ i = 2557 ∨ i = 2558 ∨ i = 2559 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 16 0 35 0 (by decide))
  · exact (m.pairC 16 1 35 0 (by decide))
  · exact (m.pairC 16 0 37 0 (by decide))
  · exact (m.pairC 16 1 37 0 (by decide))
  · exact (m.pairC 16 0 38 0 (by decide))
  · exact (m.pairC 16 1 38 0 (by decide))
  · exact (m.pairC 16 0 41 0 (by decide))
  · exact (m.pairC 16 1 41 0 (by decide))
  · exact (m.pairC 16 0 42 0 (by decide))
  · exact (m.pairC 16 1 42 0 (by decide))
  · exact (m.pairC 16 0 55 0 (by decide))
  · exact (m.pairC 16 1 55 0 (by decide))
  · exact (m.pairC 16 0 59 0 (by decide))
  · exact (m.pairC 16 1 59 0 (by decide))
  · exact (m.pairC 16 0 61 0 (by decide))
  · exact (m.pairC 16 1 61 0 (by decide))

theorem pg160 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2560 ≤ i) (hhi : i < 2576) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2560 ∨ i = 2561 ∨ i = 2562 ∨ i = 2563 ∨ i = 2564 ∨ i = 2565 ∨ i = 2566 ∨ i = 2567 ∨ i = 2568 ∨ i = 2569 ∨ i = 2570 ∨ i = 2571 ∨ i = 2572 ∨ i = 2573 ∨ i = 2574 ∨ i = 2575 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 16 0 62 0 (by decide))
  · exact (m.pairC 16 1 62 0 (by decide))
  · exact (m.pairC 19 0 21 0 (by decide))
  · exact (m.pairC 19 0 22 0 (by decide))
  · exact (m.pairC 19 0 25 0 (by decide))
  · exact (m.pairC 19 0 26 0 (by decide))
  · exact (m.pairC 19 0 32 0 (by decide))
  · exact (m.pairC 19 0 32 1 (by decide))
  · exact (m.pairC 19 0 35 0 (by decide))
  · exact (m.pairC 19 0 37 0 (by decide))
  · exact (m.pairC 19 0 38 0 (by decide))
  · exact (m.pairC 19 0 41 0 (by decide))
  · exact (m.pairC 19 0 42 0 (by decide))
  · exact (m.pairC 19 0 55 0 (by decide))
  · exact (m.pairC 19 0 59 0 (by decide))
  · exact (m.pairC 19 0 61 0 (by decide))

theorem pg161 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2576 ≤ i) (hhi : i < 2592) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2576 ∨ i = 2577 ∨ i = 2578 ∨ i = 2579 ∨ i = 2580 ∨ i = 2581 ∨ i = 2582 ∨ i = 2583 ∨ i = 2584 ∨ i = 2585 ∨ i = 2586 ∨ i = 2587 ∨ i = 2588 ∨ i = 2589 ∨ i = 2590 ∨ i = 2591 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 19 0 62 0 (by decide))
  · exact (m.pairC 21 0 22 0 (by decide))
  · exact (m.pairC 21 0 25 0 (by decide))
  · exact (m.pairC 21 0 26 0 (by decide))
  · exact (m.pairC 21 0 32 0 (by decide))
  · exact (m.pairC 21 0 32 1 (by decide))
  · exact (m.pairC 21 0 35 0 (by decide))
  · exact (m.pairC 21 0 37 0 (by decide))
  · exact (m.pairC 21 0 38 0 (by decide))
  · exact (m.pairC 21 0 41 0 (by decide))
  · exact (m.pairC 21 0 42 0 (by decide))
  · exact (m.pairC 21 0 55 0 (by decide))
  · exact (m.pairC 21 0 59 0 (by decide))
  · exact (m.pairC 21 0 61 0 (by decide))
  · exact (m.pairC 21 0 62 0 (by decide))
  · exact (m.pairC 22 0 25 0 (by decide))

theorem pg162 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2592 ≤ i) (hhi : i < 2608) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2592 ∨ i = 2593 ∨ i = 2594 ∨ i = 2595 ∨ i = 2596 ∨ i = 2597 ∨ i = 2598 ∨ i = 2599 ∨ i = 2600 ∨ i = 2601 ∨ i = 2602 ∨ i = 2603 ∨ i = 2604 ∨ i = 2605 ∨ i = 2606 ∨ i = 2607 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 22 0 26 0 (by decide))
  · exact (m.pairC 22 0 32 0 (by decide))
  · exact (m.pairC 22 0 32 1 (by decide))
  · exact (m.pairC 22 0 35 0 (by decide))
  · exact (m.pairC 22 0 37 0 (by decide))
  · exact (m.pairC 22 0 38 0 (by decide))
  · exact (m.pairC 22 0 41 0 (by decide))
  · exact (m.pairC 22 0 42 0 (by decide))
  · exact (m.pairC 22 0 55 0 (by decide))
  · exact (m.pairC 22 0 59 0 (by decide))
  · exact (m.pairC 22 0 61 0 (by decide))
  · exact (m.pairC 22 0 62 0 (by decide))
  · exact (m.pairC 25 0 26 0 (by decide))
  · exact (m.pairC 25 0 32 0 (by decide))
  · exact (m.pairC 25 0 32 1 (by decide))
  · exact (m.pairC 25 0 35 0 (by decide))

theorem pg163 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2608 ≤ i) (hhi : i < 2624) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2608 ∨ i = 2609 ∨ i = 2610 ∨ i = 2611 ∨ i = 2612 ∨ i = 2613 ∨ i = 2614 ∨ i = 2615 ∨ i = 2616 ∨ i = 2617 ∨ i = 2618 ∨ i = 2619 ∨ i = 2620 ∨ i = 2621 ∨ i = 2622 ∨ i = 2623 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 25 0 37 0 (by decide))
  · exact (m.pairC 25 0 38 0 (by decide))
  · exact (m.pairC 25 0 41 0 (by decide))
  · exact (m.pairC 25 0 42 0 (by decide))
  · exact (m.pairC 25 0 55 0 (by decide))
  · exact (m.pairC 25 0 59 0 (by decide))
  · exact (m.pairC 25 0 61 0 (by decide))
  · exact (m.pairC 25 0 62 0 (by decide))
  · exact (m.pairC 26 0 32 0 (by decide))
  · exact (m.pairC 26 0 32 1 (by decide))
  · exact (m.pairC 26 0 35 0 (by decide))
  · exact (m.pairC 26 0 37 0 (by decide))
  · exact (m.pairC 26 0 38 0 (by decide))
  · exact (m.pairC 26 0 41 0 (by decide))
  · exact (m.pairC 26 0 42 0 (by decide))
  · exact (m.pairC 26 0 55 0 (by decide))

theorem pg164 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2624 ≤ i) (hhi : i < 2640) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2624 ∨ i = 2625 ∨ i = 2626 ∨ i = 2627 ∨ i = 2628 ∨ i = 2629 ∨ i = 2630 ∨ i = 2631 ∨ i = 2632 ∨ i = 2633 ∨ i = 2634 ∨ i = 2635 ∨ i = 2636 ∨ i = 2637 ∨ i = 2638 ∨ i = 2639 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 26 0 59 0 (by decide))
  · exact (m.pairC 26 0 61 0 (by decide))
  · exact (m.pairC 26 0 62 0 (by decide))
  · exact (m.pairC 32 0 35 0 (by decide))
  · exact (m.pairC 32 1 35 0 (by decide))
  · exact (m.pairC 32 0 37 0 (by decide))
  · exact (m.pairC 32 1 37 0 (by decide))
  · exact (m.pairC 32 0 38 0 (by decide))
  · exact (m.pairC 32 1 38 0 (by decide))
  · exact (m.pairC 32 0 41 0 (by decide))
  · exact (m.pairC 32 1 41 0 (by decide))
  · exact (m.pairC 32 0 42 0 (by decide))
  · exact (m.pairC 32 1 42 0 (by decide))
  · exact (m.pairC 32 0 55 0 (by decide))
  · exact (m.pairC 32 1 55 0 (by decide))
  · exact (m.pairC 32 0 59 0 (by decide))

theorem pg165 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2640 ≤ i) (hhi : i < 2656) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2640 ∨ i = 2641 ∨ i = 2642 ∨ i = 2643 ∨ i = 2644 ∨ i = 2645 ∨ i = 2646 ∨ i = 2647 ∨ i = 2648 ∨ i = 2649 ∨ i = 2650 ∨ i = 2651 ∨ i = 2652 ∨ i = 2653 ∨ i = 2654 ∨ i = 2655 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 32 1 59 0 (by decide))
  · exact (m.pairC 32 0 61 0 (by decide))
  · exact (m.pairC 32 1 61 0 (by decide))
  · exact (m.pairC 32 0 62 0 (by decide))
  · exact (m.pairC 32 1 62 0 (by decide))
  · exact (m.pairC 35 0 37 0 (by decide))
  · exact (m.pairC 35 0 38 0 (by decide))
  · exact (m.pairC 35 0 41 0 (by decide))
  · exact (m.pairC 35 0 42 0 (by decide))
  · exact (m.pairC 35 0 55 0 (by decide))
  · exact (m.pairC 35 0 59 0 (by decide))
  · exact (m.pairC 35 0 61 0 (by decide))
  · exact (m.pairC 35 0 62 0 (by decide))
  · exact (m.pairC 37 0 38 0 (by decide))
  · exact (m.pairC 37 0 41 0 (by decide))
  · exact (m.pairC 37 0 42 0 (by decide))

theorem pg166 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2656 ≤ i) (hhi : i < 2672) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2656 ∨ i = 2657 ∨ i = 2658 ∨ i = 2659 ∨ i = 2660 ∨ i = 2661 ∨ i = 2662 ∨ i = 2663 ∨ i = 2664 ∨ i = 2665 ∨ i = 2666 ∨ i = 2667 ∨ i = 2668 ∨ i = 2669 ∨ i = 2670 ∨ i = 2671 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 37 0 55 0 (by decide))
  · exact (m.pairC 37 0 59 0 (by decide))
  · exact (m.pairC 37 0 61 0 (by decide))
  · exact (m.pairC 37 0 62 0 (by decide))
  · exact (m.pairC 38 0 41 0 (by decide))
  · exact (m.pairC 38 0 42 0 (by decide))
  · exact (m.pairC 38 0 55 0 (by decide))
  · exact (m.pairC 38 0 59 0 (by decide))
  · exact (m.pairC 38 0 61 0 (by decide))
  · exact (m.pairC 38 0 62 0 (by decide))
  · exact (m.pairC 41 0 42 0 (by decide))
  · exact (m.pairC 41 0 55 0 (by decide))
  · exact (m.pairC 41 0 59 0 (by decide))
  · exact (m.pairC 41 0 61 0 (by decide))
  · exact (m.pairC 41 0 62 0 (by decide))
  · exact (m.pairC 42 0 55 0 (by decide))

theorem pg167 {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hlo : 2672 ≤ i) (hhi : i < 2681) :
    CertH5.Valid f (bankFn i) := by
  have h : i = 2672 ∨ i = 2673 ∨ i = 2674 ∨ i = 2675 ∨ i = 2676 ∨ i = 2677 ∨ i = 2678 ∨ i = 2679 ∨ i = 2680 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (m.pairC 42 0 59 0 (by decide))
  · exact (m.pairC 42 0 61 0 (by decide))
  · exact (m.pairC 42 0 62 0 (by decide))
  · exact (m.pairC 55 0 59 0 (by decide))
  · exact (m.pairC 55 0 61 0 (by decide))
  · exact (m.pairC 55 0 62 0 (by decide))
  · exact (m.pairC 59 0 61 0 (by decide))
  · exact (m.pairC 59 0 62 0 (by decide))
  · exact (m.pairC 61 0 62 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allBank {f : Nat → Bool} (m : CertH5.Model f) (i : Nat) (hi : i < 2681) :
    CertH5.Valid f (bankFn i) := by
  by_cases h84 : i < 1344
  ·
    by_cases h42 : i < 672
    ·
      by_cases h21 : i < 336
      ·
        by_cases h10 : i < 160
        ·
          by_cases h5 : i < 80
          ·
            by_cases h2 : i < 32
            ·
              by_cases h1 : i < 16
              ·
                exact pg0 m i (by omega) (by omega)
              ·
                exact pg1 m i (by omega) (by omega)
            ·
              by_cases h3 : i < 48
              ·
                exact pg2 m i (by omega) (by omega)
              ·
                by_cases h4 : i < 64
                ·
                  exact pg3 m i (by omega) (by omega)
                ·
                  exact pg4 m i (by omega) (by omega)
          ·
            by_cases h7 : i < 112
            ·
              by_cases h6 : i < 96
              ·
                exact pg5 m i (by omega) (by omega)
              ·
                exact pg6 m i (by omega) (by omega)
            ·
              by_cases h8 : i < 128
              ·
                exact pg7 m i (by omega) (by omega)
              ·
                by_cases h9 : i < 144
                ·
                  exact pg8 m i (by omega) (by omega)
                ·
                  exact pg9 m i (by omega) (by omega)
        ·
          by_cases h15 : i < 240
          ·
            by_cases h12 : i < 192
            ·
              by_cases h11 : i < 176
              ·
                exact pg10 m i (by omega) (by omega)
              ·
                exact pg11 m i (by omega) (by omega)
            ·
              by_cases h13 : i < 208
              ·
                exact pg12 m i (by omega) (by omega)
              ·
                by_cases h14 : i < 224
                ·
                  exact pg13 m i (by omega) (by omega)
                ·
                  exact pg14 m i (by omega) (by omega)
          ·
            by_cases h18 : i < 288
            ·
              by_cases h16 : i < 256
              ·
                exact pg15 m i (by omega) (by omega)
              ·
                by_cases h17 : i < 272
                ·
                  exact pg16 m i (by omega) (by omega)
                ·
                  exact pg17 m i (by omega) (by omega)
            ·
              by_cases h19 : i < 304
              ·
                exact pg18 m i (by omega) (by omega)
              ·
                by_cases h20 : i < 320
                ·
                  exact pg19 m i (by omega) (by omega)
                ·
                  exact pg20 m i (by omega) (by omega)
      ·
        by_cases h31 : i < 496
        ·
          by_cases h26 : i < 416
          ·
            by_cases h23 : i < 368
            ·
              by_cases h22 : i < 352
              ·
                exact pg21 m i (by omega) (by omega)
              ·
                exact pg22 m i (by omega) (by omega)
            ·
              by_cases h24 : i < 384
              ·
                exact pg23 m i (by omega) (by omega)
              ·
                by_cases h25 : i < 400
                ·
                  exact pg24 m i (by omega) (by omega)
                ·
                  exact pg25 m i (by omega) (by omega)
          ·
            by_cases h28 : i < 448
            ·
              by_cases h27 : i < 432
              ·
                exact pg26 m i (by omega) (by omega)
              ·
                exact pg27 m i (by omega) (by omega)
            ·
              by_cases h29 : i < 464
              ·
                exact pg28 m i (by omega) (by omega)
              ·
                by_cases h30 : i < 480
                ·
                  exact pg29 m i (by omega) (by omega)
                ·
                  exact pg30 m i (by omega) (by omega)
        ·
          by_cases h36 : i < 576
          ·
            by_cases h33 : i < 528
            ·
              by_cases h32 : i < 512
              ·
                exact pg31 m i (by omega) (by omega)
              ·
                exact pg32 m i (by omega) (by omega)
            ·
              by_cases h34 : i < 544
              ·
                exact pg33 m i (by omega) (by omega)
              ·
                by_cases h35 : i < 560
                ·
                  exact pg34 m i (by omega) (by omega)
                ·
                  exact pg35 m i (by omega) (by omega)
          ·
            by_cases h39 : i < 624
            ·
              by_cases h37 : i < 592
              ·
                exact pg36 m i (by omega) (by omega)
              ·
                by_cases h38 : i < 608
                ·
                  exact pg37 m i (by omega) (by omega)
                ·
                  exact pg38 m i (by omega) (by omega)
            ·
              by_cases h40 : i < 640
              ·
                exact pg39 m i (by omega) (by omega)
              ·
                by_cases h41 : i < 656
                ·
                  exact pg40 m i (by omega) (by omega)
                ·
                  exact pg41 m i (by omega) (by omega)
    ·
      by_cases h63 : i < 1008
      ·
        by_cases h52 : i < 832
        ·
          by_cases h47 : i < 752
          ·
            by_cases h44 : i < 704
            ·
              by_cases h43 : i < 688
              ·
                exact pg42 m i (by omega) (by omega)
              ·
                exact pg43 m i (by omega) (by omega)
            ·
              by_cases h45 : i < 720
              ·
                exact pg44 m i (by omega) (by omega)
              ·
                by_cases h46 : i < 736
                ·
                  exact pg45 m i (by omega) (by omega)
                ·
                  exact pg46 m i (by omega) (by omega)
          ·
            by_cases h49 : i < 784
            ·
              by_cases h48 : i < 768
              ·
                exact pg47 m i (by omega) (by omega)
              ·
                exact pg48 m i (by omega) (by omega)
            ·
              by_cases h50 : i < 800
              ·
                exact pg49 m i (by omega) (by omega)
              ·
                by_cases h51 : i < 816
                ·
                  exact pg50 m i (by omega) (by omega)
                ·
                  exact pg51 m i (by omega) (by omega)
        ·
          by_cases h57 : i < 912
          ·
            by_cases h54 : i < 864
            ·
              by_cases h53 : i < 848
              ·
                exact pg52 m i (by omega) (by omega)
              ·
                exact pg53 m i (by omega) (by omega)
            ·
              by_cases h55 : i < 880
              ·
                exact pg54 m i (by omega) (by omega)
              ·
                by_cases h56 : i < 896
                ·
                  exact pg55 m i (by omega) (by omega)
                ·
                  exact pg56 m i (by omega) (by omega)
          ·
            by_cases h60 : i < 960
            ·
              by_cases h58 : i < 928
              ·
                exact pg57 m i (by omega) (by omega)
              ·
                by_cases h59 : i < 944
                ·
                  exact pg58 m i (by omega) (by omega)
                ·
                  exact pg59 m i (by omega) (by omega)
            ·
              by_cases h61 : i < 976
              ·
                exact pg60 m i (by omega) (by omega)
              ·
                by_cases h62 : i < 992
                ·
                  exact pg61 m i (by omega) (by omega)
                ·
                  exact pg62 m i (by omega) (by omega)
      ·
        by_cases h73 : i < 1168
        ·
          by_cases h68 : i < 1088
          ·
            by_cases h65 : i < 1040
            ·
              by_cases h64 : i < 1024
              ·
                exact pg63 m i (by omega) (by omega)
              ·
                exact pg64 m i (by omega) (by omega)
            ·
              by_cases h66 : i < 1056
              ·
                exact pg65 m i (by omega) (by omega)
              ·
                by_cases h67 : i < 1072
                ·
                  exact pg66 m i (by omega) (by omega)
                ·
                  exact pg67 m i (by omega) (by omega)
          ·
            by_cases h70 : i < 1120
            ·
              by_cases h69 : i < 1104
              ·
                exact pg68 m i (by omega) (by omega)
              ·
                exact pg69 m i (by omega) (by omega)
            ·
              by_cases h71 : i < 1136
              ·
                exact pg70 m i (by omega) (by omega)
              ·
                by_cases h72 : i < 1152
                ·
                  exact pg71 m i (by omega) (by omega)
                ·
                  exact pg72 m i (by omega) (by omega)
        ·
          by_cases h78 : i < 1248
          ·
            by_cases h75 : i < 1200
            ·
              by_cases h74 : i < 1184
              ·
                exact pg73 m i (by omega) (by omega)
              ·
                exact pg74 m i (by omega) (by omega)
            ·
              by_cases h76 : i < 1216
              ·
                exact pg75 m i (by omega) (by omega)
              ·
                by_cases h77 : i < 1232
                ·
                  exact pg76 m i (by omega) (by omega)
                ·
                  exact pg77 m i (by omega) (by omega)
          ·
            by_cases h81 : i < 1296
            ·
              by_cases h79 : i < 1264
              ·
                exact pg78 m i (by omega) (by omega)
              ·
                by_cases h80 : i < 1280
                ·
                  exact pg79 m i (by omega) (by omega)
                ·
                  exact pg80 m i (by omega) (by omega)
            ·
              by_cases h82 : i < 1312
              ·
                exact pg81 m i (by omega) (by omega)
              ·
                by_cases h83 : i < 1328
                ·
                  exact pg82 m i (by omega) (by omega)
                ·
                  exact pg83 m i (by omega) (by omega)
  ·
    by_cases h126 : i < 2016
    ·
      by_cases h105 : i < 1680
      ·
        by_cases h94 : i < 1504
        ·
          by_cases h89 : i < 1424
          ·
            by_cases h86 : i < 1376
            ·
              by_cases h85 : i < 1360
              ·
                exact pg84 m i (by omega) (by omega)
              ·
                exact pg85 m i (by omega) (by omega)
            ·
              by_cases h87 : i < 1392
              ·
                exact pg86 m i (by omega) (by omega)
              ·
                by_cases h88 : i < 1408
                ·
                  exact pg87 m i (by omega) (by omega)
                ·
                  exact pg88 m i (by omega) (by omega)
          ·
            by_cases h91 : i < 1456
            ·
              by_cases h90 : i < 1440
              ·
                exact pg89 m i (by omega) (by omega)
              ·
                exact pg90 m i (by omega) (by omega)
            ·
              by_cases h92 : i < 1472
              ·
                exact pg91 m i (by omega) (by omega)
              ·
                by_cases h93 : i < 1488
                ·
                  exact pg92 m i (by omega) (by omega)
                ·
                  exact pg93 m i (by omega) (by omega)
        ·
          by_cases h99 : i < 1584
          ·
            by_cases h96 : i < 1536
            ·
              by_cases h95 : i < 1520
              ·
                exact pg94 m i (by omega) (by omega)
              ·
                exact pg95 m i (by omega) (by omega)
            ·
              by_cases h97 : i < 1552
              ·
                exact pg96 m i (by omega) (by omega)
              ·
                by_cases h98 : i < 1568
                ·
                  exact pg97 m i (by omega) (by omega)
                ·
                  exact pg98 m i (by omega) (by omega)
          ·
            by_cases h102 : i < 1632
            ·
              by_cases h100 : i < 1600
              ·
                exact pg99 m i (by omega) (by omega)
              ·
                by_cases h101 : i < 1616
                ·
                  exact pg100 m i (by omega) (by omega)
                ·
                  exact pg101 m i (by omega) (by omega)
            ·
              by_cases h103 : i < 1648
              ·
                exact pg102 m i (by omega) (by omega)
              ·
                by_cases h104 : i < 1664
                ·
                  exact pg103 m i (by omega) (by omega)
                ·
                  exact pg104 m i (by omega) (by omega)
      ·
        by_cases h115 : i < 1840
        ·
          by_cases h110 : i < 1760
          ·
            by_cases h107 : i < 1712
            ·
              by_cases h106 : i < 1696
              ·
                exact pg105 m i (by omega) (by omega)
              ·
                exact pg106 m i (by omega) (by omega)
            ·
              by_cases h108 : i < 1728
              ·
                exact pg107 m i (by omega) (by omega)
              ·
                by_cases h109 : i < 1744
                ·
                  exact pg108 m i (by omega) (by omega)
                ·
                  exact pg109 m i (by omega) (by omega)
          ·
            by_cases h112 : i < 1792
            ·
              by_cases h111 : i < 1776
              ·
                exact pg110 m i (by omega) (by omega)
              ·
                exact pg111 m i (by omega) (by omega)
            ·
              by_cases h113 : i < 1808
              ·
                exact pg112 m i (by omega) (by omega)
              ·
                by_cases h114 : i < 1824
                ·
                  exact pg113 m i (by omega) (by omega)
                ·
                  exact pg114 m i (by omega) (by omega)
        ·
          by_cases h120 : i < 1920
          ·
            by_cases h117 : i < 1872
            ·
              by_cases h116 : i < 1856
              ·
                exact pg115 m i (by omega) (by omega)
              ·
                exact pg116 m i (by omega) (by omega)
            ·
              by_cases h118 : i < 1888
              ·
                exact pg117 m i (by omega) (by omega)
              ·
                by_cases h119 : i < 1904
                ·
                  exact pg118 m i (by omega) (by omega)
                ·
                  exact pg119 m i (by omega) (by omega)
          ·
            by_cases h123 : i < 1968
            ·
              by_cases h121 : i < 1936
              ·
                exact pg120 m i (by omega) (by omega)
              ·
                by_cases h122 : i < 1952
                ·
                  exact pg121 m i (by omega) (by omega)
                ·
                  exact pg122 m i (by omega) (by omega)
            ·
              by_cases h124 : i < 1984
              ·
                exact pg123 m i (by omega) (by omega)
              ·
                by_cases h125 : i < 2000
                ·
                  exact pg124 m i (by omega) (by omega)
                ·
                  exact pg125 m i (by omega) (by omega)
    ·
      by_cases h147 : i < 2352
      ·
        by_cases h136 : i < 2176
        ·
          by_cases h131 : i < 2096
          ·
            by_cases h128 : i < 2048
            ·
              by_cases h127 : i < 2032
              ·
                exact pg126 m i (by omega) (by omega)
              ·
                exact pg127 m i (by omega) (by omega)
            ·
              by_cases h129 : i < 2064
              ·
                exact pg128 m i (by omega) (by omega)
              ·
                by_cases h130 : i < 2080
                ·
                  exact pg129 m i (by omega) (by omega)
                ·
                  exact pg130 m i (by omega) (by omega)
          ·
            by_cases h133 : i < 2128
            ·
              by_cases h132 : i < 2112
              ·
                exact pg131 m i (by omega) (by omega)
              ·
                exact pg132 m i (by omega) (by omega)
            ·
              by_cases h134 : i < 2144
              ·
                exact pg133 m i (by omega) (by omega)
              ·
                by_cases h135 : i < 2160
                ·
                  exact pg134 m i (by omega) (by omega)
                ·
                  exact pg135 m i (by omega) (by omega)
        ·
          by_cases h141 : i < 2256
          ·
            by_cases h138 : i < 2208
            ·
              by_cases h137 : i < 2192
              ·
                exact pg136 m i (by omega) (by omega)
              ·
                exact pg137 m i (by omega) (by omega)
            ·
              by_cases h139 : i < 2224
              ·
                exact pg138 m i (by omega) (by omega)
              ·
                by_cases h140 : i < 2240
                ·
                  exact pg139 m i (by omega) (by omega)
                ·
                  exact pg140 m i (by omega) (by omega)
          ·
            by_cases h144 : i < 2304
            ·
              by_cases h142 : i < 2272
              ·
                exact pg141 m i (by omega) (by omega)
              ·
                by_cases h143 : i < 2288
                ·
                  exact pg142 m i (by omega) (by omega)
                ·
                  exact pg143 m i (by omega) (by omega)
            ·
              by_cases h145 : i < 2320
              ·
                exact pg144 m i (by omega) (by omega)
              ·
                by_cases h146 : i < 2336
                ·
                  exact pg145 m i (by omega) (by omega)
                ·
                  exact pg146 m i (by omega) (by omega)
      ·
        by_cases h157 : i < 2512
        ·
          by_cases h152 : i < 2432
          ·
            by_cases h149 : i < 2384
            ·
              by_cases h148 : i < 2368
              ·
                exact pg147 m i (by omega) (by omega)
              ·
                exact pg148 m i (by omega) (by omega)
            ·
              by_cases h150 : i < 2400
              ·
                exact pg149 m i (by omega) (by omega)
              ·
                by_cases h151 : i < 2416
                ·
                  exact pg150 m i (by omega) (by omega)
                ·
                  exact pg151 m i (by omega) (by omega)
          ·
            by_cases h154 : i < 2464
            ·
              by_cases h153 : i < 2448
              ·
                exact pg152 m i (by omega) (by omega)
              ·
                exact pg153 m i (by omega) (by omega)
            ·
              by_cases h155 : i < 2480
              ·
                exact pg154 m i (by omega) (by omega)
              ·
                by_cases h156 : i < 2496
                ·
                  exact pg155 m i (by omega) (by omega)
                ·
                  exact pg156 m i (by omega) (by omega)
        ·
          by_cases h162 : i < 2592
          ·
            by_cases h159 : i < 2544
            ·
              by_cases h158 : i < 2528
              ·
                exact pg157 m i (by omega) (by omega)
              ·
                exact pg158 m i (by omega) (by omega)
            ·
              by_cases h160 : i < 2560
              ·
                exact pg159 m i (by omega) (by omega)
              ·
                by_cases h161 : i < 2576
                ·
                  exact pg160 m i (by omega) (by omega)
                ·
                  exact pg161 m i (by omega) (by omega)
          ·
            by_cases h165 : i < 2640
            ·
              by_cases h163 : i < 2608
              ·
                exact pg162 m i (by omega) (by omega)
              ·
                by_cases h164 : i < 2624
                ·
                  exact pg163 m i (by omega) (by omega)
                ·
                  exact pg164 m i (by omega) (by omega)
            ·
              by_cases h166 : i < 2656
              ·
                exact pg165 m i (by omega) (by omega)
              ·
                by_cases h167 : i < 2672
                ·
                  exact pg166 m i (by omega) (by omega)
                ·
                  exact pg167 m i (by omega) (by omega)

end ZH5BankH4Proof

open Wedge CertH5 Q7.OrbitH5 ZH5BankH4Proof

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1
  let p : Wedge.Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  obtain ⟨w, d, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]; simp only [List.append_assoc, jumpsRun, stepRun, lastRun]; decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]; apply congrArg (changes (s 0)); unfold tailSides; apply congrArg List.ofFn; funext i; apply congrArg s; exact Fin.ext (by simp)
  rw [← eq, cnt] at h
  have ne : (p 0).1 ≠ (p 51).1 := by
    have i := congrArg List.head? sh; have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i; rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i; simp [List.getLast?_append] at j; simp [p, i, j]
  have dbl : ∀ x ∈ CertH5.ports, Double p x := fun x hx => by
    have lt : x < 64 := by simp [CertH5.ports] at hx; omega
    exact (h.ports x).mp (Carries.port (has x hx) lt h)
  have sub : CertH5.ports ⊆ d := fun x hx => (h.ports x).mpr (dbl x hx)
  have nd : CertH5.ports.Nodup := by decide
  have r : d ⊆ CertH5.ports := by
    intro x hx; apply Classical.byContradiction; intro out
    have a := (List.nodup_cons.mpr ⟨out, nd⟩).length_le_of_subset (List.cons_subset.mpr ⟨hx, sub⟩)
    rw [h.size] at a; exact (show ¬ (x :: CertH5.ports).length ≤ 5 by simp [CertH5.ports]) a
  have sh5 : Sheet p 5 w CertH5.ports := ⟨g, h.nd, nd, h.seen, fun x => ⟨dbl x, fun z => r ((h.ports x).mpr z)⟩, rfl, h.area, h.balance⟩
  have ph : Physical w p := ⟨g, sh5, ne, dbl⟩
  have m := ph.model (geometry sh5 (by simp [CertH5.ports, List.subset_def]))
  have hbank_eq : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.zh5BankH4
  have hb0 : assign p 84 = false := by
    change assign p (slot 19 1) = false
    rw [Bool.eq_false_iff, Q7.OrbitH5.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j0
    exact ⟨i, (coord (q i) 19 (by decide)).mp hq, by unfold Q7.OrbitH5.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb1 : assign p 88 = false := by
    change assign p (slot 23 1) = false
    rw [Bool.eq_false_iff, Q7.OrbitH5.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j1
    exact ⟨i, (coord (q i) 23 (by decide)).mp hq, by unfold Q7.OrbitH5.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  refine ⟨assign p, ?_, hb0, hb1⟩
  intro i hi
  rw [hbank_eq]
  exact allBank m i hi

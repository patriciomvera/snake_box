import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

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

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12789e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6d66234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeedd63aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1101a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xced96242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6604c)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x104a07) (leaf 0x10de14266)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x128820)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcad8e240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb2d5e2ba)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfadee25c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144681286))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdf5b736c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x110619430)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe35bf24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10a16f) (leaf 0xfedf63ea)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x20238460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd0d9a244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x134838)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe65c5388)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x121892)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10f18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xba15426845)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45788f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe05b9370)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11161b434)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394628a5)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe2dbe24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfe5f525e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10d18f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12e25449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac6d8cb)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcbd9031e)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x130830)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12589a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11a804)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1101ef)) (.fork (leaf 0x1ba2844e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x106605262)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc4581300)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdfdb836e)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xff5f73ec)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11518f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb9d6c236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd8daa248)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdedb624c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10fe18268)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xcdd94242)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10d613266)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5d64234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xa213c2684b)) (.fork (leaf 0x10e1b1) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x132834)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x13224444809) (leaf 0x111e1c436)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x15222414809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11b806)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12b826)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2d459893) (leaf 0x152874))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1111a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xcf597242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x10de14426)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcb58f240)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x1005f93f0)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22c454889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12a824)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x105e04406)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10915f) (leaf 0xdfdb824c)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 13 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba354668c5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xff5f725e)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd85a9248)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x153876))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd159b244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12689c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1348b8)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe6dc6250)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcd593242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb5563234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10760740c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11f88e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe0dba24c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfedf625e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb8569236)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c460881)) (.fork (leaf 0x1762b45582b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122894)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10316d) (leaf 0xf85e925a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x121812)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x114a27)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x151872))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe05b924c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11161b268)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xca58d240)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba56d236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb255d2b8)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdf5b724c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xce595242)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x102dfe260)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbf57723a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5d03a)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12d82a)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x10d613424)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x139842))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb6565234)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744a88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xfcdf23e2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12781e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x15224444809) (leaf 0x13583a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e045984fd59f022cba7e9cf8116593f467c08b2a9f9f3e045944fcd9f262c827e5cf7f159d3f267bf8acc9f8f3dfc5654fc59efe2b227e1cf8b15593e167c28a9c9f833e1454d4f879f0e2a3a7bdcf8715193e3e53f8f8f1ef629c27dfcf8f14d93ef64a884429f7725442204fb992a210fa7dbc94d08693ed64a684329f67253c0ed4fb1929e02027d7c59709f615aa7d6c6bb106e1b82729ce531e993eae7ab84770e5e11aa7d4c0cd12a93e9e62e86cb18bd3e9661f8f5b18813e8e30d861d0c3e18847a98fa18e2e1c6c4ba4f9f8f1a0b6415e4f9d82a225627cdc8a912b201444b14f998fee1fe47a74f9792c2085c715821e9eef255c2b589d90ad13dc65528aa71ee712044ad4f81964a3d645934f7d96862d147bccf790a32146c4ae811112cd3de64ac810d021e257428e89669eeb2ccc4d18b349f072d447b08b529f1312a44af4f9596262c4457489a115d53e4e7c98b01161d3e4e7c98f951efe2b447c68ac31f122acc7c28aa31f063dd47bc8f7d1f023dcc7b88e031c0228ca7b8cf7114813dce7b98a4e9f033e0452c4f7d9efa299a7bccf7914ed3dd67ba8a869f073e0c54a4f959efe3e347c58f851f0e2b945738ad315aa2b3c55f8ac1156a2abc54e8a8f1f2a3dec7bb8a6f14e229ac52f8eb114b93e5653f8a79018e25527c9cf7f1f1a3e2c57d8afd15d22bac7c88ae1159e2b045568aa5132a2a9a7c8caeb15d22b4c4ce8ad49f1f3e3c52d8f5514b93e3e7bb8a5e9eff2b147af8ac69f1b3e2c7c48ab09f173e2c7c68f7f1ef63ddc5408a8314f629bc5388a6b14be3abc52e4f8d9f0e2a427c5cf85153d3e267c48f871f062a4a7c4cf8515413e1e5448f5d15153e1654b8f5715313e0e7ba8f7f15093dd67bc8f7514e93de67be8f7914c93df67c08f7d14ad3e067c08f831c0237fc5184f839ee228fa7c0cf7314993dfe7ba8f7b14e53dd67bc8f7514c53de67be8f7914a93df67be8f7f1bfe37f45174f7f9ee228f27becf7314953dee7ba8f7714c13dd67bc8f7514a53de67bc8f7b1bfa37ec5164f7b9ee228ea7bccf7314913dde7ba8a511eee3de46fc8df714513de67b88a369eef3dcc5224f759eea3ddc6fd8df914553dde7b88a389eeb291c7b9c94f14853dc64a58a349edf00244eb800a9edb00244ea800a9ed700244e9800a9ed300244e8800a9ecf00244e5800a9ecb00244db800a9ec700144c280069ec300144c180069ebf00144c080069ebb00144bf80069eb700044be80029eb300044bd80029eaf00044bc80029eab00044bb80029ea725444a689709ea3253c4a5896e9e9f25344a8896c9e9b252c4a7896a9e97002c4a480089e93002c4a380089e8f002c4a280089e8b002c4a180089e8724fc0054f41927a002a79fc93b00153cf649b800a9e77245c0054f39922a002a79bc8c300153cd6460800a9e6722fc0054f31917a002a797c8bb00153cb63e8800a9e571b7c0034f298dba001a793c6db000d3c9636c80069e471b5c0034f218daa001a78fc6d3000d3c7636880069e371b3c0034f198d9a001a78bc6ad00053c5635580029e271aa40014f118d4e000a787c6a300153c36350800a9e171a7c0054f098d3a002a783c69b00153c1634c800a9e071a5c0054f018a6a001a77fc533000d3bf629880069df714bc0034ef98a5a001a77bc52b000d3bd629480069de7149c0034ef18a4a001a777c4ed00053bb627580029dd713a40014ee989ce000a773c49b000d3b9624c80069dc7125c0034ee1892a001a76fc493000d3b7624880069db7123c0034ed9891a001a76bc46900053b5623380029da711940014ed188c2001a767c45f000d3b3622e80069d97116c0034ec988b2001a763c457000d3b1622a80069d87114c0034ec188a2001a75fc44f000d3af620b80029d7710540014eb98826000a75bc41100053ad620780029d6710340014eb18816000a757c40900053ab6003840700093aae003840500093aa6003840300093a9e003840100093a9600383ff00093a8e00383fd00093a8600183fb00013a7e00183f900013a7600183f700013a6e00183f500013a6600183f300013a5e00183f100013a561f680089d270fac0044e9187d20022747c3e500113a361f180089d170f340044e8987960022743c3c900113a161c680089d070e2c0044e8185f6002273fc2f9001139f617b80089cf707ac0024e7983d2001273bc1e7000939d60f280049ce7078c0024e7183c20012737c1df000939b60e180009cd707040004e69837e0002733c1bd000139960dc80089cc7047c0024e61823a001272fc11b0009397608c80049cb7045c0024e59822a001272bc1130009395607980009ca703c40004e5181de0002727c0ed0001393607580009c9703a40004e4981260012723c0910009391604780049c8702340024e418116001271fc089000938f604380049c7702140024e3980d2000271bc067000138d603280009c67018c0004e3180c20002717c05d000938b602d80049c5701640024e2980ae0012713c0550009389601580009c4700a40004e21804e000270fc025000138760028023000d386e0028021000d3866002801f000d385e002801d000d3856002801b000d384e0028019000d384600080170005383e00080150005383600080130005382e000801100053826000800f0005381e000800d0005) (q (ReplayFast.packedGroup 6 0x2b545698b1316222a9455380a90962254a7e6caad15823f345698b11156a03144aa4fcd959e2af45668ae315ee2c045854fc99f922b747e68f9515e53f2e7e68f951f962bdc5868f9316453dd68a68b6aa2bf2dfc5be915f16da3dd45b7515f9faa2cf47ee8fe51f0f45345b44fd59faa3e1c7c28b0d22be3f2c57c4f87963e3e145808b089f0b457c57a8af31f2245867e38ad8a2bf3f1c7e48ade9f8f3f1c8af91611f0a3e1c8ae8f8ea2c33dc4555515fa27e2aea8aec95514f2438c53d515b98623d94619515998d63d8c636515792c631e41038c7aa2ab255469b82eb1a71454e8a98d9b113a36628a9c96122a6366444f8d9aa2a7255c6cc83631b3545466e291071b853f0e6f28f6d1bcd453e6f68f6f1bdd3f2e7e48ae31f9644fc7c68abe9f933f248a78f711f85453e89f8abc9ee32a944ad8aa71ee240ec4a9514d96be257c2ae8b609f4f258c62f8c5d1f4e07644b3514b831625728a4c95b11c6451e28085f0a28b257428b86870c29450e080815f02b145064ac8163008a40aa89fcab5208e2ada89ecb11162644ee27084db1ea544e620f84caa26f25640a88e5902a944d64b488e30b8a2352899c6bd0ead44c6212856c9e333c7c78c8806a25f1ee43d98974a25b11e42fd512b8bee256a862c95305aa0b2c8629026a253223443d5127911621ea819d0331e9d44966be832f1afd448e4068a0f101d44863a68964a23f17bc4ad511d92b2439c778858ea2372fa45f5863d12b544660c9895ca22f21dc4fe887ea22b0eb44b4511392c63fc47a89111808e4142887c96912061fac466510d8fc21f8c7a7510b8ace255a884c54712bd441e47a895aa20b23843eb88d6a20739c47a851018cd619a4337895312ae00ec05d4f3d89a2254a786c10903153cb67968f0d1e7a25d287fc30d06163d3287ec7150e3e3d4a87dc9650ea6283c3aa50f99fe2086287bc74f12c943d626e84df12e943ce41c8835106620dc7a984d709b225d2878cd7d107635fa877c7830f0e3d4a876c9651ea611c480a8754a1d7169c4ba50e991161b9443b50e78b1a2562872c327134e0c82871c05312c543865f481a317d5437e27184e512e9437623a84caa1b716d42d98974a1b325644b1909506f2420411681511ce239647a850538e86414a86bc95f0a7e177432b50d59206241c4b3903912b9434e3718f4ea1a318ac3128974a19f19c432b50cd8ef61ddc7a950cb8dca1fdc43b50c9934a055a85ac83d107e25d2711d06b1199387e7148e1f1c42388c85a90baa18f1fbc3f68f4ea18b11ec4b250c38dca1c12860c23112c542fe5cd8bb0a17b1ae47a950bb81a2255285cc95f0a72197a85bc75712c942d64aa82e712c542ce3b489e50ecd42c63648f4ea15f144430650ad92b241a44d3902aa15713dc27750a99b5a3da46d750a78ce2257a852c0d312a9428e338895ea1433d4c35c8756a13f25544cb80cc9f63234450488d69f670aec4e282b6a08f411c4aa4e2b99aa33aa841cd431ece3512848cdcf2121388e7108e1f1c4638a48418fa91c56385c7098e0b1c0e255482389971f663ec284ec2fd074d426e4e383aea133185c4ae4fb39f66020c1c381dca12f257c253892d0cb542564b183790461424e39b873f056d41f683e8dd8a12341f46eb508f906a20cc4ba508d9056259a845c9570ce2151477bc9570ace3bdc2b250898a8a24ac43e508789fa3d4a842c5c709dd420e4aa82e712c541de4869076a10325641bc902aa0ff16642ce8974a0fb374c7b58dd4a0f7272415f50798bbe17747a750778a2e1832835c73d20d541d632c8a090cbd41ce2ed85d91e9d41c62a2887ca0df12842654ed79dae3d3a82ec7af20b941b629e8880a0d71cec7a7506982b62562833cee51df23d4a7d9d04d20a23ecc832c6cb12cd418e3e287af057541864ab856513ee158a82fc8f9120225d282ec7bb0f8a259412982b8a0b73b9c7958f52a0b32fa40cc8beaa0af1afc4708808a0ab257c49585450cb9405e80b8964a0a71d047a7505192c641344dd8230a09f24c43738878a09b08d44b1504b9ed60f3a824c2e712c5411e03f848b12b941164ab86710a8a40fa821c3ab12d141063598704a07f255c21588930ac940f60f981ed1e9940ee03a848312c940e64ac810b06ea3e72808c1fd202140de085831ca06b16b42d99014a0672564289858ca0633d6427a854109dd40be3648760a05b1d9c5088764a05705544ac50298fe61fd47a75027899e254a812c2fd20470f041d350218f8e1f244ba501f878a24444ae50158eda405280ec7a90f4225d280dc2d30572406612e825f1e99405e7918753202b1dc47a9501389a6254a808c1f71e99403e4ae83c100fa062a806c9590b2a27cc2c7500b87820f0c309500992ba25a41d38e370315401e241847f12a60304802c0d701b23d42801c8f711ca0eba800c6bd106e202a7ffc7230e4e3d3a7fec95d032626a40c74f2392ca1d3c79187529ff70edc2f84ff992c2254c7fa82db1e9a072c10b4ff784aa09447a64ff592a60b6c03880b89fe7096c12c8f4c9fe308ec1208f509fdf37d47024fa59f4a312a7f6cfa518913fae7d28c469fd33e946224fe79f4a310a7c1cf8316b93f967c18b5a9fc73e0c5ac4fe19f062d5a7efcf8316a93df67be8b4e9fbb3df45a64fdb9efa2d2a7eccf7d16913f5e7be8b469f03) (ReplayFast.packedGroup 6 0x305c8c98c26a2b7456c61a52c198024afe5f692bd97ae4aee5e092b9975e4ade5cc8fcf970a3f5e8a68b709fbf2c5c89f514da2a645347ef8fd7166e2c547e7514da29a2d8a8a9cb031f872b5c5764fc594d63f128a7ca691f893fbe7f7914f1f8637aa8a7d14f1be53fbe7f791531f8637a28a9d14f1be142a68548dab22a63682854d0a91b6945768ae8da922a6367a8aed0a91b653efe7df8da722a636727dfd0a91b613dee7bd91551a813dee8418d4c9f833f048aa8d3e9f83420c6a54f719ee2455469d4f71a106351a7e8cfd11ee23e9c6344f71a2b231da7e8d15719093f667ec8fd11f4e319a7e8d15918e93f668ab8c829fb73f6c7ec8fa718c93f668ac8c729fb7455c6404fe39fc63f6c7d38c629fb745646384fe3a2ae31fa7d2cfa51fc6464c6174fe3a2b630f27f6cfed1fc6464c6164fe3a2b630ea7f5cfeb1fc6464c6154fe3a2b630e27f4cfe91fc6464c6144fe3a2b630da7f0cfe11fc63f4c59d8fda9fc345345b3513fa27e3f847ec8fd1167144fe8a68b649f8b3f1489f8f711f823dec7df915ca56b14144ad52b3885a3e144a952b186061f744b352af9a5a0b54695510392aa0bbc4b14f979eb6258410f8f9722060712875c76f0ed643ac80a52ad8dce1bb482482b6a5573d64096810501e9469e16791a6a5533d5c238846aa54f25943be9132a54b21f41bf8962a18b0b4c862513192ae166c89852a39eae025c03e806aa1e7255c44685030ad542ae7ac90aaa20b44144b450f5906620d487a90f2a54301344b150dd92a6127c86e4faf9f5e255a94fd1650d213eb67b18faca04b40944b4529d895617247d54f6f86ee3dbc17283d907dd4a6e4a984cd13c2404a94cc95b0bf2278c2fb529792d20ebc4e483aaa13f427c85d5075a0ea257a94acf5f01294a4e2c78958a5230ebc4b4528f874e25a2946c3b112d14a2e18e8966a51318544ae52878c222572942c5f512b54a0e2f9895aa503184c4ae527f8c1e257293ecf650d4949ee2c88958a4f3164c4ac52778ada255a93ac28312c949ce7ad86ae9ed33da44625271904e259a937c82f12cd49b64148966a4d73dac48c52699ec61b82933c82512cd499641689669edb3db41f35263817a254a930c4cb12a5497e2648952a4bb13344a9525b8cb6257a92cc65712bd495e7af849ca4ab1d544b252538ea22592928cf7912a2147a927cf5b038949363a98964a4973d7423152499ece1f4a923c70d12c149163858960a4873d6407a5241850a259291fc28912c948f61438964a4773d8429b52399eae01aa91bc0c112a548d605c8952a46702ec4a95231817e254a917c21712c148b67aa802ca457055c4ac5229842a2582913c31f12cd48961938966a4470c944b352218646259a90fc15312b148760a08956a4373d7402f5219827a255a90bc14312ad48567ac84eea42706344ae5211831e2572907cf65037548360c8895ca41708bc4b15209843e2582903c21d12c1481610c8960a40715a44ab52018ad6255a8ffc70312c147f62b28956a3f71c144b051f99eda24e28fbc70912c147d611b8962a3e708b44b151f191aa25a28f7cf6f128147b64668968a3d719744af51e98be2256a8f3c8d712d147964698968a3c7233c4b451e1819625528efc0c912a947761d48968a3b73d5c23551d98cbe257a8ebc65912bd475632a895ea3a73dbc1f7516186560cc44b951d19136441c4044f85807e00f44b0843112ad3f4e7e98f8516362c745898b111f2a47447c28b1b1f2a2c745808b0515de45845698f8915a947464a980df15fe2c14577916115a6028c56a4f8596023e12866cd03219a34128e7c95f0cae27ec32d51cd827e255a8e5c20104123d328e4c0a7014a3d328e3c9530cd611fc81351c585b21e9c15d51c392b204b40828f9ca383256407f815f20d146fe5ca859f172d46f60678954a3771dfc3c28974a37322a48dbc87d142621d28aed15d14f93e167c28b08a2a345446e451b5a2a2371a7b8cf71155144fe89f8ab8a367228443e51b183de258a8d7c9650d7e1ef43a751ad92b611f48d451ab8e0e25828d4c95b0c3e17d28d2cda31b4a46941bf8966a34f259416982d912c21afc3ab51a59b4622ac6d251a39962090c65951a197d2188c5f5519f92b6187427d85f8a33b340c3b98d04a3372fa43148beaa333258410b8e750431465e2d581731ea646567b18f50a32730948b28c22a3232fdc5fc8be917d62f744da8bd4a31f18344ae518d856e266c160518b843625828c4c9530172266405b51878cd2195a8c2c10b0649460e4b0821f1312086a8c0c15912b145fe8b2868712b225541be80511f3945f6084810712ba1a1c4ac517b91be23744ba5179857a26fc15b511392c607bc1739112a2ef1dbc3b58974a2eb1c943949023a04625a28b9c9530182262405e5171858a0b8c160516f86f204941aa516d8dd645ae2118704a2d315042a48f4ea2cf24cc21b516592be25540db868d12b1458e1738954a1cf256428b90e69f1f25847638ecf0e053f36148877312c93e4611989629eff15642ad8f4e9f1b0c844b34f8b9eaa10627c9c5550a9a3d3a7e4c95b0bf227bc2fa4fcb89f217c27c0c95d0a1e18743084f7d8e5e1cac7a74f8391161f9488b4f759962093c659515fa2be3dd47c18f7d1faa2d047c08fcb1f923e4c7c58f8d1efe2c845918f911f9a))) (q (ReplayFast.packedGroup 6 0x4802a11cd5f1ae14fce9f98958a8433f947e953f192b2439c28b93f0a83f2e542d58b96a83b4f344aa541b977e2f1aa0cc95912ba142c93c8efd2131505e4ac895d0a164a2477e9278a82b3b6c7a9541381b22552a04c7f7281150465f4863117d543be68190ef1a09503e9408ef3231d50364498876a81742dc77190f6a8131acc9395407840a07fc7a6529580f64a52a02c7ff23d1500e27a8f4ea8032e542d28b96a7ff011490f53fd989a1b0462753fb92060f1c4b353f99a564cd46964edd8ed23b743b053f78d7e204a9facbe90c722faa9f9c5171152439c9f8cec324f14fa630d93e8a7df1afc9f6c4ff1072201a9bcc95d0c3a4de29f5d03b08fe48d29f4c62112e94f9e67d8d10a7cb01b491c53e385ce25529f0cc4d270a313a9efc04f26894f760eb924ea7b70b3c15c53d9a3fa3b2490053d7910e22444ba53d593d6442a9e9c8a921cd4f466b193cf9aea36129e6c2e723193f367e68f50a7974c1c8aa907d259e3f948488fd2a79345847a853c78c3e3d4a9e2c2bd13820ae29e1cbc717b94f064b0842911264efe8d58a0b23ed4ef623b91daa77711f43ac53b98c3e121c94053b792a6258421391ab271a3b3c4ef8f3ca76b1aec38991f6a76711cc8ed53b190123bec40853af885246ac768910aa75b10747c553ab92ba142c30e9288a7533c0477a9288a74f408c4b353a592c2222c9d1c6bf274347ec7659246a143259480b901508fa42829cfd0151ea61ae492a539d91161f549c5539b92ca1afc47990f6a7332584215889b23f54e5e1b58354a72b254c3dd842b2727254c23f867724c1474635f850123a14e464b28f53202a11f492a538f9ea63ca47908806a71b3b3c765925c9dc347a4770912aa7174d449ad538992ca23cc8d750b98cd242e29c3c09f01423d329c2c6c3039e25929c1c96106b600ec9175381a4262694908537f813e028499f537d9e9e4dbc7c5537b89fe212c40353798a1e4a2279acf311e6a21e29bbc88510fd4dd633485390cc14dce4ab9199267648729b8c4211f154dbe2a7854b1e9d4db60948f4ca6d7254c87a9351084a4a6a9b4c5430a7e3d3a9b3c55f0ac220229b2c4231f154d8e3fd896906121fc44b35361820e490a998c96508ee23cc998535f91e61afc405535d8a7e42aa998c9650d7e4cc29adc811101e1aec9acc4ff1ea53c964078f2510114a0e27f9282a6af1f643ed8f4ea6ab1ad493953538cd215143305351906e20e47a952b1a5620bf49a7c8e323c54d367b98952a697459492d50c992b2432481553498a8a2234440533783f2028499b5347835606cc4b95345805e0284091922ca68705ec0bc8f4ca6830414921533f860e0c147a6533da43226ac8e6533b82be058c7a850e5a1ca259a99cc96911c21f7c8f15337806204bc916533585c21ef44b253338fce1fa47a74f139e263c5c933533192ca1e9c87b532f92be14e433491eaa65b257c2a784ad23a94cae38a824312c148de4a99237132648ca994cd5d1ae54c9e6ae8d6e9ee3354c6978f70a64b342468d5323a58633e2990ccdf19f14c7e66f8cf2a63b32dc666531ba2ae328298ccc8d194145666468ca6a2b7456c8ac531797de300a95ccbef18114b0695b8bd89fd32f0c5ec4fe797862f7a7e7cfcf176145368a68b8c9fc72dcc5c652bfa29a2e1a962cb73170d4b2e96492cb1a394b2696392c91a154b1e96192c719e94b0e96192c519c14b0e8c992c3199d464e7d3919319713e9e8ab8fa71945455e8ab92bf1fc63f9c62a5157a2ae323a95fd2bf1fd24b0460d52bfa57a4afc60252bda5764af45f852bba56e4aec5ed52b7a56e4ae45e252b79f9e4adc5d94fcf9fae3f3c5ce4fd7a29a3f5c5c4514d9fbe45345ba518792be0494098918712ad4c567048e071eaa013481e802ca627440c1785311a2061f2a8cbc5a502e2465a842c54b0fb63d6428984f921094c3e3e7844ca61b22dc225530b9226148a984c93511694b4649a8520a2a324d42234fc3926616f28a9c2f505e53f1e1f081769fab3f547e3513f9faa2c1489f915316313f7e7ea8fdf1f862c1a966d2cd22a142a685492d0a60f4b3496853059af6362a981cd791b154c066bd8d88a5ff35e46c452fd9ab235a297dcd591acd4be66938f7aa5ef340468b52f599fe345a979cd011a294bc667f8d14a5df335467652ed99ae33aa975ccad19854ba66578cc2a5cf32bc66252e59fa232627d2cc0f1f494b8e6088fa4a5c32f9c5fd52df97ca2fea96ecbe717f94b6e5dc8bcea5b32eec5e8515fa2be2ea296bd15f174d3f1e5828fde9fab3f547e38ada9fab2b5c5784fef9bba3fba7e9cddb1fdd3f766ee8de09fcb376c6f052d5a5aa2e427c3d2d5171d457e96a915f17253f867f08b76a5ab4b547c38fe51fba3f4c7ea8b3ea5ab3f845bd52d39fc22de27f7cddf1fdd41f66e8907ca2a337048a852d19b7e45428dacdbd23694b3e6dd91b4a153365c85452cd9b2a42a28aecd9322b945566c8915c9f7f363c7df4f7b9a6a3dea7e0cd331f81420e698908322aa34f2841d0831a914b2e68392c999e24b1e66e92c599964b0e65a9193993e3e9e8ab8c8a9fa3316c7e84fd998b23f627edcc571fb545666298fe2a2af3f9c8ab915918a23e9c6305159a2b231ba8abd15718f93e966108fa49fdb307c7f64feb983a3faa8adcc191fd13f9e9608fe722b6) (q (ReplayFast.packedGroup 6 0x2fa4a5d8beaa9b35364832554592c2462c4dc9204aa8748dcaa0c09701323d32a9fcd111b0a54f66918d751f8254eea648d62aa17255c094950aaa730de47ce55378cda225c8fc5535a8d24d444b3953382123e32a98c47b1ea554be19b883b12cd54b625684ab1e9d54ae8ef899923c14d860969360aa53257c256950eaa4f19a48f45525a56a201aa91cf79248554862eb951f920e23629c2d3850d822582a8ec965247e264c920550f9d363a5ca87895eaa37014484a551992ce49bc4f9926caa072564a81951792c625640248379218238bc8405515808e427aa89c66b12b54d36335847f24c140ee81d934caa17255c1ad950aaa2351a47ae8f50a65b4cb44af550f8cd24da492c550d8b96239446c550b8076473287cc96103e243e2779cef324f554263649272aa0f238c46c5413894e12bca0994fca42725749068997242554164ac922b131a4602a81c05121b15406335895aa9ff258416d9382a6ab1b8c9aa54fd92a600dc16d9230a9f7257c2e58669239d53e64459458a9df53bc4af5149a292256aa7bc6c70ec553d60d88f9ca65b1a1c99654f38fae240c46c54f18fae53a2a09c4a72826254aa77c687265d53b64a986690cde255c01a9232a42f4ad490b51498b964522a75c0fd0252490a76bc1cb1e9938f67d48e3d23bd3c5675e8f151dad53a6481906b11b1539e2a889589e4f491c9d08f26a9cb258435f888b248e4e94793cf271ea54fee4b493fb0e6e4792720d2351c8248caa71cb95172e05c40b98f50a9c3473472d921ca9bf25840e69208a9bb036c06e8972a9b7255c280888d23f953660ec89629fbf3f547ef946515fd535e8b2868724194f264ac810102be48aa72cc9672516489472c93c8a9ab0f748f54f718136254c7c491d89f9f4764254809d12a54afe3db87c312e951464b2945124a54f2e4af84a7125a473a8d2d1a51aee4c14a4d93caa8673f145c0895328662bac95f8959217e51ac7e74fe19f8a2e0c4ac895716de50a47f08b8b173d4be68d293caa59b469496652afa55e4be28a7d14f255e3dc27dfd1a51f7d420e9579082a5a73f14969515ba7c2456a8abcfc527c24ff48ab8ca69fb74f847ed52bd9f8a4ff495e8c089fb34f847ec52e5a7c24b927c3cfc51f0d534e7e28fe0a29b4ff47e2914ca5ab3f1496a52c3a7fa4f847e292c319e53e9e7e293e127fa3e9a98dd3fd1f8a4f8498d52c19f8a4ff496052bb9f8a4ff495d52c7a7fa4f847e292c6a3274ff47e293e123263332a68d3fd1f8a4afaa67d3fd1f8a4af460154cd9f8a4ff47e74fd79f8a4ff47eb4fdf9f8a4ff47ef4fd59f8a4ff47ea52b79f8a4ff495b8bdea5b74b5c96d52d9a5ae4b62991cfc527c24ff49915307a34a4c1a854d1a5215145768d2915ca2ab46948aa52fda29e4bf297dd14f25f53f069578fc09ef74abc6948f7aa997453c6aa54c9a29e355aa63c49f09463d3aa62c7c323f1530e24f84a31f3153060849242a97f042c90654bda3222ef45e354ad910622244ba513192ae44c4212859b295952ee31d86391ea552e64ad85bf0c3e3f22789c5d30baa256434389670a2e3c4c7a7936f1d72439aa5bc7bf23f1498e918898724c552d69298a0b249952ce39887331e9d52c61ba81071f3952be4ab9277295b27b488554aba43e26b483454a990ce21b492c54538f56514aa53c961048200dc90354a5a54a21f4a51c8a912cd40ee81d895aa94307d40fd8f4ca93f25a42eb890723d952762438762a93736146c390f11ada35c2a4cc957083e525e33b91fca92b35f4a348d7ea9274ff47e28fd7217e3f3c8df8b82a9234814a47c23d047e25caa46cff103a647d2a45cc9d12c632fc6609489a34632946438c90a90f32ec65e91a3190e4c62a42d07d29074b3c8489474a90349fc500918ea8ff0f748ea547d87ba25a4495895ea8f720ec19c8966a2bf222c43f54738cd2256aa3cc6b710114b5e7e292d728f22e049fc947322bd51e67c3915ea7f350a45b6514f9a9e4d8c6a84fc596664ad459a51a5a34a258a9fed3fd1f8a4acc8a753fd92ae4ff47e2943312a610bc8a753fd92c2453c0208fc4a7c34f849fe8960a55f34b46959477255e4fe44b05477a886254aa3acde31fdd51ce7f092d4a73f4e7c4b254719c7a38ec931546f86e60d52a36d0fd20a151ae8df8b6ea8d3212c4248f52a8cf24143f588d8a8cb2c4c06f8b10a883510493254639daa3ac47a753d3a7a625629dcd3b912b95186026945aa8bf24a43ef88d8a8bb255c7a7916909ea4f62a2dc02f24594ed69da8960a8b325847a9935b0d763ca49234f739ee611fc91e545793be4972a2ac9650d86514e23f90f6a8a3278485b544fa892277c941544d92b63a9475484ff26b63c04895544b86ea0d52941c95b0c3a4a0aa24c95b0c3a13fc895506d912641b2a23c957113614048304f21a3563c848fd4ef9a3d23be4942544583aa493aa21d4430f8a0b744b054438f822592a20cf1f24cd50fe7a986bb248d50f61248f50a877255c2cb84fb1f5e277493b53e580f24f92a1cc5971ea550de5ca816b172d50d65f4862d17d544fe8df8b8325893e566718cf71a193f567ea8f95227d50ce8a78f851f8950c665d942f99223292a16cb950b622e5aa15cd7d109635faa14cb9502ce2e5aa13c9590a1a499477f92789f1b259c7c689bb244550964ab84fb0b62) (ReplayFast.packedGroup 6 0x40b2a98d531202d58864b2876d2c415a1e7239210ad0b1fa4855568380f656a2954c48525515a064b191f5131e3e42b3fc6630d0a47aab3ec88511462202b3dc5cf0ba23d3ab3cccb121fa32cab3bc96306fa01448f956758a2a4852a33c5c528cd59beb378966ace7580c19d887cace30df44b1566f86fa40dab36c9690e7e47b2b35c363111a255ab34c95f125655dab33c95d11fa188494352d5982a551c60952fda5fa4b54b328b8aa5ab4b545d15665972a2e5c5c189b11701580eb018962acc7256c47191e8acc3128c9b853db87b6094c9ed565f8a021afcb2ec807143e2022b2dc83912ca4d4423d9016acb309244b156578aa255da84ec5bf0b9617344ae89690782094c1ed909cacab255c33494daa06f259c1e09036aca71b9c3ea88a911162202b28c12b28c1593e4a982db00764622b26c80b141a203ab25c5cd12b559264b1805105ce47cab23c16502c225cab22c7df20f22362b21c47523b5590643f89f910e958fe5cf91bf2c7158f66738d852c7733ec6ba8d112bd254eab1ccb6f1fc6255c5cf8ba1285258de5c092c4ac6b35ac4118d6cac674934a5a963185aa2582b17c2e7280e3ecab0cc1ef2c3158b677c8f52ac570d5c9cb5629a33a3432b0ec957084a5872b13c9570b2e13f490050e3a1c62552b12c9670a2e22a493356119f164dc4b0856239f363e72b10c6bd28a1587e80a8f530d8e1da2b0ecec3295d586e1688972ac330b2c160561792c21ad49cc54b3a966563ab0ac7451011576e76f95daac2736048ae56118082258296ec8e924d54b8697092dd17d22fac5f08bd5136a2f4ab07c8e3101158363788876ac17256c4718ee09dbf497476f9260a0eb41d48eb83dd12d15826479895a9fb73e2492c54c9996232cc8d1871d12c14abe95794c89ef73deca6452fb9ef64bea7f5cfeb1fb53e1e7c38ba2a5fb4b545d254c9a9924bf27e8d4c91ac94b2e8418d091a41453e8a793e127fa3f149654fd99fb24f847e88c9aac0f3f6464b54cb9fb23252841d08329953f066928fc0ac07580c4b388a907062562b02c911078e2572b01c37f12c5551eaa3895b0cfe06a44a9554792ae19ec4ad538f92b6255c280889f1dc248048958ed11dfa4e3a86cc96312ce20b441488b10d9608b2a8bd51721b1575e75295d6abc74434af155df9c1e577aad8ca152b61563e74f958eab0f2854ac3556d9d363a5c378956caad33a74ab452959c364a52918c95301b25504918506d91521fac8365427a84e259aaf8c7bb2be1573674f95ccab8b1c94ae254ed8cd653b29fdc3c127f553ae07b94eaa8c30264a3054b1825a52c2a27d44f12b550263729408a2db45b44b0518592ce0f048c255eb840257aaad7c04b2b5d553e182954ea24b35f46bf91252a8d4d861809360a96b52d44b254aba95625629dfd3bf12c158061ee9107118e44527f1d2d31fc546f64aa807b237957062e195c0a90352044ae55ff8de21bbc7a751e79206479a790c8931e4157f635f888b23f557ee47291e4abf3241c8f255f785fe0c047a655f58b96478aaf9c96921fe4772af8c47f2bdf1afc4798758abdb1afc4b055eb85fe5112af4cd231f81579e4ac88a922395796027922cabc73d3c7c985110b82574aaf0c953006248c2aefd33f2889571e39295c6abbb10ac959922eabb73c847a955d98e4a25a2aebd35109fe202aaeac957083e536aae9c4f9242957464b388370d8e49b2ae7d4411ea5573674d87230d92563aae5c8f123f1572636393f31ea5571e7cc95c591ca1714a8f556792b6559c8f455c392ae55aca6d85492219570623b9552ab7f0b9c16155bda56647f27c4c0a31f12254aaddc6bf273156e64aa91bd131a42eaadbd10d222d56d695792faab6748b49599060ab63257c34386f10aa25682ad7c0990246516aad6cfd7299a42fca148b80ab570d6ca479544ab2b56548ce8964ab5325548de898f2149569e68695a5a996347c84155a38ce25642ad0d59923a9567e1108cb0ab3b03844aa5381a7022572acdc953204e276479e54398b3650e2accc5d50ba63d3aacbceff1ea5565668182951a09526e5898b1101c22552a3acd5b1abe35dc982930720fa51d484892cf29364552ac9c8ed23f156468eb8a0724b1563e886958d8d6e49caac5c24d12c54c96992914eab131a1c8f554839ac235dc9828d5b260e4ca483e8d872905561e4af86ef0de2560c7a785d324b1561664486fd190d520e8aa9482ab071bbc7bf50d38dd2434aac0c4ad0956431aabfc95f0d06199c92d557d8ab21fbc43a557b8f561e7aabcc2cb12c955de4af91d513ce47aaabac0df09b6254aab9d28113e24a1aab8c5c309124ecaab7c4a108e6170caa95263a4c6254aab6c8a91f2621d2ab5c501111a2022ab4cfff2779559e500911eaacb081c4b155639cf23d42ab0c95d17a64684aafcbdd17e5525e4ab842b292d3f7e4a98aeb1fbd4f46a6493d0aabb36148aa5143a2862562aadce3d2675514ea298964aab3438482c8972a52b401494a4e73a51639cc911519f92b619dc8cf5557914622b48bb5077a0ee2572aaac7350e723d3aaa9c7390912476aaa8d17d22fd466e5f48beb233618cc4ba554f84b2072c0f69444aa9b00c4917516181b603748b09004a3232fe48c88bd317b9552e9a89264aa9314eca08c41f1f1550d6a1a94111ea5551e19a8972a0cb)))) (q (q (ReplayFast.packedGroup 6 0x523ab7ac55112b20de44b1574d92c24e0c93097652df20b2c91754e992560d0419d834706920d1443685510ab615644ac94e92e995b5eb6b96f4adbf5b7c7ef572dae5a5cbc97656a7ae5e5a9ab49d72f1fa25a4c8d255adadae5b7cad65483ae5e520a841d72d2dae5b7c841514fae5a5b7cb6b914e9f4b5cb4b978fa4a8eb5cbca3a5157ae5e4692a19d6df2dae50caa49d6d72dbe524a97cd72f25f14c76b96931ca5ab5b5cb6f92d522ad4af6b6f96d725794bbeb9692ee9c575cb4715514dadbe4532961d72d2dbe5b5c96a92c29f4f5b7cb6b8fa6a6375b7cb6b931aa5835b7cb6b92c0a5775b7cb6b92baa58f5cb4b6b96df25aa4b1a8c9d6df2e5a5b5c8c954d1adbe5342a67d6df2dae533aa66d6df2dae53327ebd6df1fad3f56b6f8fd4a17f5b5c85f52b7adae5b7c95b52dbadae4b6a96bd6d725ae2ee45e85323ae5a5b5cb6f92d5264541f6b97907ca1235cbc848578bae5a3342bc4d6d7176d5e1eb6b8bb4af0b5cb4669578381ca586abc0c90322095d9ebbf89612ece4822bbfc7bb085e4982bbec7bb27355bde904944312c24e0cb7b918aaef711fc335975b1d8e4982badc9610cd6471cbad929aa39b4764438925a9ccb485c73291ccaef3259c21384211ea6431ca20577786820cec1a38349068a580c8b7946f12b2259c28b87d52d695dd6021922caee725a494689b323b95dc64aa82e7056d4dc633585510b8e5b24a63842126e213544aa926121c65dbe06f82e70136427abb6cef9202d5dae7919712aed30ae44cf82c0aecf510cb7b57659e46419abb1c9670a1a20e4b5a576189c2497abafd64b239d4f1e30e93c6aebb01ec8f0575badf25d66a21922eaeaf00cc0539314aeab00ccb525753a3920adaba8c92f094e19829c1c96105a64e0aba7d6d72e5a5b7c64e9192a90b5cbc8549484ae9b512c4b34eefad363d7ca344eeb9dd63bbc4044f659eca25caa92d2b510162884a92574b898a47eaba4c88d0a8a21dab07c4f92c1d5d1eb6b96df29a242fc9fc94ccae8b4ae47f55743a56a4d82ba0d66b10ed57d64b488e32be95cfe4de9228ae7b25847a88ff1038e481ab9dc88b0fbe21dab9cd1070d7e2042b9bce631ea15cd635f96c2ae6703f4b98c0f724855cbeb9789671b96243c6e6572f9b9658146e6572d998e5cb4663872919915cb64b2825719914b66b6b8bb725b15cae5f19190ae5311e4b93d7132e3d546ea8d8962ae4b459492d572392d224ac3f591f0ae43224c844571fa04e276c809571d9f124f8c7d9571b8c4606844ae571992c23e3c7678a132489419e2f591c724c23b1c833571787ba4962b8ac557024e2562a01c41f28055c4e8f4906725095c464b287210f564932b6bcbab2c962eb2a5ec95d17aa2f84a5e56d5adaa5b5c4b0532b99624cac65956d592ca4634160895305aa5b52b87c0e323c15c3616996eaae17089c904570980720904aa25707807243e2b82d53b1ae95c0eb7c922eae03407485b554d85b655328dcc55123715bfe41b8810a6db04ac9b656fd8f561d62b7dd31722b55be6959804112ad5bde02092609e373c6c7949518adeb5b7c8df895729c6526cad656f397d206745f556f183422ef45f58bc72abd5bbe4a9807305b6498a78ecf1d1e565462b76c2e701360aeab75c2e701360afab74d6df12aa2c04a328fd6ad83129cb6056e79e9e555493956e584c20adab71c96306f2080c8f956e18f5e510c16056c5ad8a5b7e5698f8915a95b765e48bdd2d2d592eb25895eadb7532c65456d992ca1eecb6a56d792ca0b048c687bd12a65b5623f9120ada744bc92356cdad9a546475589671d4e4d42b68c2cf01360af2b67c6e50dd63d3ab66c6c712cd5b2e4458810ad93171c2e48f4ead8f25948908a1924a55b165808fd4ad8725943d390b6ad8319c48eb56bf90fa285443d56bd91521f5443d56bb8dde4d22b5cc6f70df24982b5bc55924295ad68468a1124c95ace096812f20315ac617182c905755abe0958129203138a67148e2d2315586e163961aad43254c06c96a0ac7b12949b84fed92be19ac8e752c992be172c8e753fd9fd62fcc60353e18f564f82b16d1a92c59391693a8e45247d4f8623f87589f8b259423f96a8a1074b548418fc527c24ff49648d209fd74b547f5514fa5aa453a7d2d2d525c22f8c7d28bf725ca302c9758fed1c56532c9788ca92b6a32fc97f8cd32c7a4be28add2d522b55ab696a8feca5c74b5497156aba5aa3e927d3d2d51f4d4c6e96a931aa3274b548c956a992ca239487b566b913a59ac4b056a79ad6259c7e88d75260a4be48788d84ad4b029c025922cad470ecc1da96469edb0ed47b656a192a600d491b551f8e6e547ab4fc10b06514f462158956a5db3244655948b25ce334c9768ce725e233ecada8d1125fe57a49e892f8a91732aca45569d8fc6574aa0dcbf723224684a0d4ee39dc61d2c3a48f26ad3754bca3d8f50a97752ec4ad541992ba50644f29416ad332e542db8b96a7eb4fd44ad569797ea5a565de8fe8ad27356c6af5511a8f65442acbd3d92b2e4802b48c35d113a2582b47c96724ce287c93850b98b7e257c34394ef13d242e2b46d0f11b013dd66588cb31eea50f2b45c8e129e549de93b89dd24014e7e7538eab273d54c6a988964ad133d8c7a94f19a02a3d4ca3486bd1e3249a2a88d52f2a21587e80a961f090e) (q (ReplayFast.packedGroup 6 0x257abd5d5a51a224c946b095e92d1a35c47bd8fd11aea4c14a10cd8728415e9e19d895b1c42255c1a397a712b214f4bd594432bba536abd5ce2112ae256c23f97ab2ace2572bd5ce2112ae5e9c4ac853d0682256c23f97ab2c963f24b5d8969068e0d241a289b302f25d7c42889551f5e4dc480a896328060984129825d20325db48e4804d0bda56caa01c95b08fe4a34bb491072c5658cca0191e8af4f0de44b157ab9c42255cbd5853d12b60cec1a397a728865774a6d57a79c425eacbd3895b08fe25a4b01903f04c2094c778503f9c425eacbd3896906820cec1a38345251e477480f9107207d500e393872308fe500c930918d05ce255281fc9570a7a259c4ad847f111a14043ea94db1eee447c81f96cd2bba4acca1c896105a63b94bac57ab92b20de44b157a98c6e25d2bd3c95b08fe38844ab95671c42256c1ba8959068e0cec1a2895d204a25a41a083c12006098494889c72f415e964af97a3ad923fb2bd0c9570a7a11fc44696272262536c80a96332bb95e7e35f9120a93b1dc4a4e4e878baa3a1abcec8fb12e93bc64b389570a7a223489887d521f640544b38957107213f4b5a8ef11eed5e564af892f0a8a4962ab3d56712b5548e3ea9348aacf23cc2809566ad775aec4af537192ae166c212910aac57099413b9772ad7738844ab86710a8a24bcb01895b08fe23cc28095d523d25b243f096baa7c3592c92c4f2b91e61af479593e0ae5f2e04b978958ae9b3b1c8134e219c42257ab45d78d1f663f12710ce2112560d0419d834706920d144b1946f0e4a259cb458e210b96256a8e6c47f1f9723cc7e54e219c4225a48e6974d12be0d241a28341068e0cec4b1946f12ce58ac4ac826104a6129c4aa82e70576510c4ad978388fe23cc8429799a1ee3a4e35b94c6a86332744b189611912468ca18562b86f2258aba6c963239a38841a383452ee2257a8e6d1cd12bd53a62a685112d395bde3d592609d0f1224b2151cda39a25a44b18e8704a60984710833b068e0d144ad847f11e619acbbe96f71f9247a411394e92e9a510c15d5777868e0d0419d834522de25642a8834928de259cb01895d2eee145c486868727e2463c24393509d0f0d141a389631c423a1c39082b705ce2552743c347068a258c8e68e2112b611fc479866b1f9247a4a7482b705ce2552a74c66b11e611fc1a3834106760d148b789590aa20d24a3789670f5624bcb29974cae5f5344b9751cd92be258c4b491cd04c2094ca748e21068e0d1425184a712aa0b9c15d944312b611fc47997972d914736a748e21068e0d144b1895f2ee3129cbb854e9a9d225644b491cd1d0e094c1308963068e256cbbe960312ce1f54bb188f32c42388419d895f270611fc2df866b2eb62574b7b8229044e44ec84f4e87a39a256ca7489592c960d041a291dd251e258c743895f12ce1f541a08349068a0d1cb158e9308fe388419d85bf0b8e1724bcc895d2f061eec35f96cf2a124dc2bc1c66b08fe25849c1975b2dee08a41138955213e5e0c16151cd86e6258abc6d4430f560aeabccc721056e0b9c4aa54e986f2258abbec47f2ef950563dd86bf23f538867c48e2112be5054470892b29d2544c92c541592aa257c053809b282a38847c4834106760d1c1a4960312d2094c13090192f3225642a8895b08fe23cc335978d2c4247348f497130d0e4ad47668ec112ba49ec0bc9522af330de44b14e65ae363d42b7ac95f12563fb2a0ad41512b638847c4895f125619acb7a9258a82b3884a0a895906f2258aa0ac95b11e611fc7c48341068e0d144af8fed0cd624bc4288867239a3f248f489550d0e026cbb4895d28865dcc83382770d7a4484795cf2b10214516392968aa82f505c8a29441282a463ab97d0bf28d656b2a43cc9d12c6324c6529486ac2736146b8961329093886710895eae6303ecb9857938d7e43dab7fc6bd2dfd3a3ebb1977bac4254c2bcbc6b721ed388671085cb12b53bce2d285ab1ea53bf677e8ef29c433884479895aaf1b5e34b8f89609c43257c7108959068a0d241a383411f1225a4bcb82612ef6259c3ea964b23ba4a3c7438e930676580c2a8895b08fe19ac2e38fff0e42407cbb196cd12aa026cbb494431d1e49848e39793083e10847578eb31ea62584b7b96111dca5cbc88f92b51cc95e4ebc9841b0c7e4982710c37912c55dee1b98962af2f5e5c23f895a9dd72fa45f9579792be5e5c3dd888b0d7e3bac87b875912b6172484e96cf12ce57343ea87712d923dfc9c5966108363b14387579792be25a4b258f8906820cec1a38349068a580c4b0938312b619ac2e485c72eb65e5c4ac977b28861eac3df84c1245e3884bcc89670faa5e544aa976904a64064b1097632d6a3de492192b52a4a447c89186b71dca2154b64937d08763d4abcdc6b72d915e661b98962aef716fc4ae834706763e24bad866b12c2592c1a296032ef64984b7c922f053a0b2cb1990251e463b9c4b38f530faa5d8abcbc37912c55e564af85512f1a43d4492868b23ad5e4ebc88f3d1d7e3b2494957919d823b34949578f9ebe3d4abc6d29b2df25d66b8f9759204d5dd6b8582c0a8131c9436494089c3f387cbba51a59d82497aa29c6b728a538a6588949b1c523d42a10d15d21524b3c83e909128415a364b38d6b1ae25a32976d2cf21215cbe741961b12e639f41604fdf86ee) (ReplayFast.packedGroup 6 0x604e49596030fbe46dc2a89670b0234434bf4580f9ec23d42c06cd1119c657a467b8f7b2b4e5a4ac05cc0b2d5960266be969b1afd601e2df866b24b560167889450b0073f44a3a57ad92c200ecbd658018dde6002b38d67112b160063ce95b0aac73dfc886887c9c5f38bcab157ff973e5e1abf8d7f1245d5ff643c8a2110e93e4e8868f9310f95feeb3587df10f95fe6574895316de255c85f95ad280244f2a6fc23b29bd5fde8cb8b96afeb5594bd657f399765e2abf8c22324515fbe96290beae5b532c7f5972cafdb3e1401d91faafd7301c7f58c90afd321ec4ff887eafcf222c3ea97bd13fe21eabf2ccd92e595f6eaf48d0d2fb55f8e287883909fe187491d57c1997e4bc4bc295b519ce4bfc67d97c0afc342fc5e457dfa67641a2beec2a3245d586eb0d9208afb75694b5357d9a17e3fa2bebccb11966532438c8974a36b59ac43c4fbf9f7e46d484857d5a95a21f2be9cc93194940ce4ac8f9320655f46ad28c911a1a3294be7ccf72f9b32ecbc58ce2af9732c41248cb2a90f521cbc5579391c25e4abe4c6bf2d955f1e9a8908caf8b19ac96457c3972a2e5ca718f5f1de55f06a9f92f8af7f257cb2bc6872cad505e4ac941712cd4c4e67b95a6a1cf301c7f55559a17e2f245ee57ababd24bfca9d8d751b0a400e8aa9484ad6359acb5f546181ce25ca904d20912c15ef63ea915ea6370a9c9174f0ba8625e2a904d2091316481aa13d4272b9d4f3e97f953b279e4be28ddc95308f643ec77391bb1e16409ab46c42723553bbe6be8eef1afd4c16bc0837312c55e06bc0837912c550d628a95d2af771afc44597b4aeef06bc7d455c989e21424b5b55dd91e64e728a8d1510871519e4729466a62b00c498a57b9a2ca4752bc0c95f2f0224bc4ac855112ce594c4af83471c42254c9c1833b2f5a25642a88957256659544ad563f8f4e1b9c3cf57819c425e044a9963f2f7205e44aa834706920d144b1809b2dda0b9caee82b6a7b723c44758974a2a7406415b55ddabba4062b1fce212dbe4b4c97e92d92f1225645c08b8b2c7e5e1c5e692e117fe5aac68c895f2f022bac4a98347068a580c4ae8bd317c2506c4aa8b011816519404d915328665ab49ed82d905a62f247ec8c8717ba532cae489631c42254c4af895912ce15444ae868727a6255404d83470692438ca2d9781068a0b9c15b90191eb225844b3895d121a25642a8868727a6580cbbb87d50d7e222c2ea8f132f7650d48fd55c9990e33644ac89670aa22574343895528ca2c04ae48db927e22f4c8ce8cef1702255c5b691bf25822fd46038feb1922522c655978525ce4bbc67392f119f63444af48f7b12c62ef4a67915b1ad63274a4393192f16338c67b8d0d2b4a3f446ba93052d1a4c9498d931ea86b3abc7a7531ba6364c749959434af732564bdc89552f7a256c4b183471c42254c9c1978127b60d241a296032dda0b9ca3082b720323d644b387d52ec63b8e169888b11e64e248d384772d9e3b8abdece212dbe4b4c97e92d92f1225645c08b8b2c7e5e1c5e692e117fe5aac4a9895528ca2c04a198bc92e56302cb568fd92f020d1cbdc93db19b2257c4b38aeb06820cec1a4834512ae2db48df97bd11265ac43438bd52dba4b046038feb2c0e256c73e8db920065eac4b156b192ae5ef44498e2112a62554a3296df12b24b4c5c08b8b2c7e5e1c580943317922db457591bf256e4bf496c9789179a4b845ff96ab2e56302cb568fd92f020d1cbdc93db19b2257c2a8896706820cec1a483452c06256c73e8db9177a4aec5fa8c071fd6581c801896316da25644ab91bf160251945c092bb233a33bc68c8967272e0ddcb5896ed05ce0b5c1699559190e4c5c648915b291632acbc292e725de339c9788cfb1a2257a47bd94dd213e438c11490e719623274a438bd52f164c6c961914f19c64c84b1492cb1ac23f446bb9312af5746746778d191ad64e5c1bb96b12dda0b9c16b82d329ba5564643909f262e3244114915b291632ac6588c9d290e5e1497393192f164bbc673931d19c64bc467d9321263e58a4bd55313a60a5a32801c3bb20064c4abdece2112a625541a3834512c20b4cb768962af771b94bd857b99c42254c04d8954a6374c6cba7931d2f6f468c6435153868e0d14b768962ab93259c4ae890d12b215443f5942712b22574343855112ce1fac2eb95c8a627597c4ad4e7d8fd624ac481950c9d2b3a5474182271cfa0e14989915307115ed627f8812af674c6498e57b18d665422ae4c95d12b2259c83b848712ce24344ac95c92c495ebe3b894b4af5b2584169922eaeb31af44094ef1aa562552aeec04d213e02c491657a18dce2202bc0c96712d2257c4959780a1470aec7d99632ab675b3c4404e219c420dcc4b1514792b623cc8a34e219c4225641bc8962af4f2fa4b8d8beaa063144c8184e219c42255cbd3895f068a0d041a3833b2b66428c251896712b642147ff89570a7a256c23f956711e6536c4ae97a12c56577281fc68b23dd5c2ea2187bb2e165e32ad9d5b306f2258aad9c3472f4e0d144af8e21094e258cb8e895712b23e244aa82e72f1a1c9433885452d762384898977aaf4f38844ab97a712b619dca01c95f125615142e59258a8434b1c8ce9324ad1b35ac6b0968d1ae2508277bc9570856224c77b56bb92ae14f44469626af4f38844ab97a70ce2))) (q (ReplayFast.packedGroup 6 0x5b2492c896103de5c547bf929d2b822554823895d05ce06c48e091df23c20a9cace9842a00743c47898d851b72400abc1c96112c65c2c4ab9783007605240a6814f0296257c2a889672fea25844ab803b0aa2580c497986110ea61cc90e9565016602ac8c582271f515fd616981ef30e60f74b768954af07256cbc189672b9a25844af895312c607bc64e96030aa221d44979085298e5fd2bc1d78312c5620e5ff90e6af073274bc1895aa94b1a1c2df86609d1f452c71f920ca0f741ec15d57fbaff63d3281fc909207d5e0eab2895312c2257c4b3978312be15444b0896712ae580c497879d0f163a3c9a682cb008261cabc1d7f51f122554173987d2f0646c616a907b2f195fd668c895f12ce39f46dc895321e225848d18c891ad646744ab96031b1a5fd490482272362609ca5283dd0582356c1298cd919de0f745b794d325fa5e24b6296392f0e2f3496c8bbd178e2ffc7d254a5ac06257c4a9866b0aa25c2c4b39861294a5d6c44491d712ce1a2c2c090f52d6946c6335855112ba1a1c2df91d8afeb0b541658e8eae17257c4ab960312b21544b8597f512d224ac8d857f5afea258ac40c48527795fd64b0970b12be5fd449782d307ba07bcb768954afeb255c4b3895f12b215444b098612e1600ecb0197f52ff9505e34385bf23a95c2e4af89672e16259c3ea9416ae1725a4481892b22095d9ebb3918aa82f505c4b14e9597e65d12a0bc95f282e3a541ee896112a6129c0f78f8912aa0b9cbc6987d12b2259cbc1895a9d2b254c4af941712aa129c173896103de3e244ac855112ce618474a82d520f65c2a74ac96112be254ca0b84a703de259c4ac8f8912aa0b9cc3e978312b55e8e6778cfab0fb094cc234e899d125b72a0bc9632c0636345b7895f282e2ffcc3e97a312560f744ab96c52c725e1c6dc8e9512b561fead28d0d232733bc67b4e959d2a336468c896103de468c4ac896721e23224a6992fd25b25e245e68b812d8a4b144a98d6b233a509c74782d52412609c11d97c3193a42fc5e48cef1ab63e92747c953269a471c7638e8e9d2b25840f7825305965da474a57a392c207bc4b3895f12b21544b01986110ea5294bd186c91e22256c441888912a615444b3847f0cd65d6c47991d70d161a1487a917724de1d6447d9192af47257c4ac8551294a580c4b3896130c261f468c81ef282e5e8c4ad51938f6a52b2bbac96103de5dd2bd1c88912b2154443a896123465d8c6448b6f29a64bf496c978915d25b14b1c9787179a4b845ff96ab25ca2e04962895312ce46744ab8d8d1cfa19acbd1975b1fda36e48eb8b011d66281c34586852ff24d3464e8bd5297a43d4b6e82d50f6a4bac60596b5180e4824a5696ad0ae23facc1388fb29962e5c64894312d9a33bca45978b227a2ef4961978519d2464c99292ef25e633ec6728d11264657a46868f7b2b4a3f44a41587dac0625644a9895f0aa2259c497956d10ea1bbcbd1895aa4d340549a892691ea53c4e83c9144a23b3abc88e4e8f91e63a3aa13c8f32c414af695e8feaa69b4d344a9541792be259cb0187d52c4960ee2df983aac4b259c4ac855112ba1a1c9f993d32c4a145c4868953282e509c2e98f132b32121c23d94c710ea3abc93f86411dca404ac3dc88b0d7e2022c3cd35124dd61de4ae85150b824a1ac3ad30d0d254c6e159931ab0e7580c43a98612aca48babbac25305965dd2c38cce519de33dabd4ccef19f55fee4b18ff11ea2074482651b192c246c4bfd97aca2372fa45f5911b2f5153de48693c7202a53dac37cd6b12ce356c87893ceb0db5b3cbd88f4eb0d74054af858698ee24952c33d0bf1fcd619667b8d112fb54b3e5de94cea12336e46b5896721e24bfc983907d1fba3fbc84892cf22aa36146ba8d5b2a753a564b081ef04a60b2cb0c8e952411618e1299618b0c359ac3ea9672b0bf1bbcae6562592ce243436487ed2c4949a636386bd24d16176c0897fcb0b73f84bc35859ac725e1ac2bccbd2f15604644585590ab65b3cc085855a20247aac29d16523d5605e7c49817270e4ef48b28109208e05e48a558518f6a471ac27d03b24c5613625595feb0973244c0d4e89b0622fca746ce8d1d1225cac24c959170650a4ba74fc585aa0b2c7e2584785960afac22cbc72f162f749fe9430a98b246c447867d298960b66888ca52bd232ec7bd982d2d25610e7f89208ade342fc7b196f129c5610658980e3162160fe37886ef2bc5455e6b09156b07b19aca639716ab9f259c9bc95cea8c32c440729460b07360e492d583b8cd6601cc1cc9ff23b160de86391b6b06b590c7a7541792ba259c4ac85510d0e145ca0b58339ec23dd2c18d1a117a95776aee8ee72be14c5e98b915aac37222cb5e4e6597d22fac0ce8e64a6b34d6489150e18362477a82cc96103de416487098272c3560be58095acaa5706c4a95582daf1660ae7ca95a4b03f2f545f99697303e4192c14cbe917d641940d0819d2329609e5f48beb034206747f858259fa235d2c11c96105620a94bd6922f2df249827ded0e31f794c5ebec9316adaf5f0c95d54358b8250d2bfccae916de5fe485f8f632dad6086644896112c632748d197b2b03f507c85f562d92b6170c250962d2e9b5d34930581d96de255c4ac8b8328525fbac0dcca52fe5457e9b1915eb033026c4aa58179f124752c0acf8923a9) (q (ReplayFast.packedGroup 6 0x42eca0495dd12c62724abe86bf2fce1f5447996cb2aca46dc41c85592fe961b6863986cafeb2554b7582cf1dc555f649786e72b0212b4255957d30d95f6e6718cfd1a224c84bed540992d21faca04587384a65b42bdcd7b923bd42ee4b387d521755dde4aa94dd2eee25caae7cf7f2d9e21e2bb0c551282d5cb65ea94bd2dba302c60396ad2e5954564aa80d92a2942ee4ad90bb12be610cb01977912cd4eb621d93acaef35f9c47996cf09f261eaa5bd7e7286a5b3a85dc95b12be42ec497984328fa580c4b3940912c6577423b895501360b9c81992b9afce4e24ab282baa177580c4b3895f308646dc96890bb0b92256a85dd60312ce257cc2191b70ab64b448dc895912c62644aee90bb0136255285dc95b2ad2411c244895521762572a04c9691256502495c910ea1770b9c870503384a60b3c9e2562581362552968c5590ab661b2aeed84312be5774b01896712a6127c25190c730da15648db865125a224ac4b4864d094e51f47ac8ea112aa279c7c487bb12c60b9c4ad847f2c4a40cc84f90bb273e44ec21394b6ac4b254c23f960325a21eec4b3895d2c4a243428a899129024ee482397792ec2573aa5bd4b7272142eeb17817b04a658bc9e2807d04f248e2819d60321c626448195761aec242eaa5bc6ff0df25fa289dc95324be4e7c89d57e592a61eec9a684212d915eae02380e31f514b464b385092d6a3becb5b55ddb086257c4b395dd12b54ae62ef8f7f236d5fae5ff97eaa007356c878953b25fe35d480155dd92a61eec9a691c7084e5772b4ac1d1249d610e4b387d530855dd68028fa8a20b551c92c584392be259cc218969120624ac882575583f65d527e5cfcb12b55e0e0bc817b29414ef624493bca0f71efcac9570b824604847a654cfa99e456ac21c96112be255cb018963308600ec16981ef2fe24824b3582272fd25c2c7c4879d20f55c2e4ad896112c6610cb01896712be5c2c4c8895700760b4cbf8966b03de4824113978312aa4d2e0f782d32e1a54ae4e496ecaf075fa4b5f97832b06257494e8955208e54aa7f0d5cd1efd5e0eae09583286a57fac21d84312c2258c0f789532e16257c4b389572c065734bc18f89094e531c4aa8f592afa0b9c1ee91792eaa4062bc1d78312b55d560919754af07580c4af98432fd2259cae690f12cd625844b181ef193a468c6448b6f29a64bf496c97892f063f84bc38bcd25c25b14c0e8bc92e564b8c97292eb12a65c2c4c88d6b233a255c6c68e7d08fe19acbad8db92696257c4b38e7d1b72580cc2197e92cd625844b181ef12a65d6c33588892b9a43c464e91a319122dbca6992fd25b25e24bc18fe12f0e2f349708ae92d8a60745e4972b25c64b949758b8312ae5c2ca148d6b233a36342df91a12ae23dfcb8b8875125e2494bba90f519b2509cb5a8e2b0a1e44f458092b717e6356cb4a534b92ba2f54b6e8c0d2d5a532c6548cbf2f0a4bbcbb38227269624bc1ee977519b2356cb4a534b8cd621d4b8a855b2d924d2c8e0975d1fe15d9ebb38952b087610c4ad54318cea199c847584392c6257cc21943112c2254c4b181ef1f12255417391b130fa3af4335847f11e643dc35b94c72d9213e48f456959a3225844b191a3193a322460696ad299632a465f978519ce4bccada92ff25f236146ba953b2bd25ea4688543192c6610c4af89671cfa36e44a9896103de32245b794d325fa4b64bc497831fc25e1c5e692e12d8a60745e4972b25c64b94b85836f070226445c18957285235ac8ce96031b1a43c4479943112ba2f5482c96dd181a5ab4a65895516020b9c0d89695123e24941ee884f25725d7487a92d112c207bc7aa8eb3269a0b5490482c11fe2406409091c0a5a34b447888810a5a3258c4b081ef0de61bd4968895312ce43d4b5a97ab22454ae668c8ae91912258458991c725820b5495c82c11ab65f92b4ad70b2862258c64e8961234632245b794d325fa4b64bc497831fc25e1c5e692e12d8a60745e4972b25c64b949758bd52dba3034b5694cb195232fcbc292ef12ae259c878984312be39f46dc8d6b233a3634b4a57e59fd6094c67797e4af573ba427f9250ad2b25744b1836f070241645ea8d5b2d2a5eaaa18d43112c6610c4af89671cfa36e44a9866b12c207bcbc18fe12f0e5b14c0e8bc916de534c97e9789179a322496c96031b1a16fca1a971712aa0b9ca5b891f124a61cc4b182e712a619ac2df97172342259c8788d1903de468c64e8d6b233a3acc9a682d505822ffc1298cef19b2356c7d25873b0e643d48e387b52f1a423c3418f70a96f16fc4a9866b24b150c64b1984312be254c23f896103de1564a188f89298e255478882e730fa46c447990f6a863214c4af855b0ab227fc4b1984312c232748d18c8916de534c97e92d92f125e0c7f09787179a4b84b62981d17925cac97192e525d6580ca1889530cd623cca5b8967121a55c47a786c91e2249bc41988350b7e19ac23f925b2afe1a24bfa8974a8632f54b6e8c0d2d5a532c6548cbf2f0a4bbc4ff8d1912ce39f48ce8d8d17fe33bc60392f11fd650c4bc58ce919f63444af48f7b21215eae68c92b91fd650c4bc58ce925e65ea4ada8d112f5548763df95cab0e7259c4869571216249babaec9552b3a5d72bfad1770f6a1d62c21c95312be19ac23f970b13225e0c4ab892f0f3a1e2c37786f1204e) (ReplayFast.packedGroup 6 0xdf4977895b08fe19ac87b8fcb0d6e531c9a691c71d8e54c4bb68649223a5b22bdcc8f32ef5605e34388f308fe53a4bcc983a9f57522c497895eafe33244c06cca9197e5e14978980ca917258c4af92d93086580ca4597f106fa25642a891b72ffa1f8cab286e72d9e256c23b8e9192aa52dcb76569380760b4c91a57f192c62584a4582d312be255c01d960330860df40f797f112b24824b358551044e08a443e97fd26c61f843f194452d262584a4582d312ae07bc904822712be610c1be89590aa2580c96c895b1d22606415d569392b65a4c4ae83c10f3a1bc4aff96c91f56605cbdc5693a6962552a45d84312a6522c4af969312c5522ec2189532916257c3ef960325b2255c4b1837d12b21544bfe887d12b619ac23f85cb2cc62014bc592c91f123f12b49c95b08fe19ac7e5960306fa25642a891b72ffa1f8437594c72f49522ea4589549f97256c2e38fcaa55f1f8c2e984f30a0e5adabd4cfc11ef5522e4b1895f191225845b796c51fc6254c8ce96033086363496c94d325fa4b5c4ab837b06fa0db48d182e712b22e042a892c52ffa5e1c5e692e117fe3f744ad978b2cae3464c31895d17aa52f45808cd920b2602cbfc94cb2dba4ba48738e2b1922522cbc492f3177a3fa4b7d91592fe6338cbd48d112bd24abc6dc8cef19ee3434ad29692b01b3294bc497f319f660328dad5a52d254b661a292d8a64f356c9935823990e413abd1c04724353a2e4a9827705020ecca6e9262a35f33f4688504fa2b2615c64e93189e2f172ca6196f4a5b34b644af98431e2e15444ac837d12c53c5e1ee96031e2e254c4e4888b236e5ff482787e32aca5b3c4b1895b11e611dc4aa96eb059e46bab78c17b2de1595e2df96569e2f580c4ad8f170aa225641be89629e2f222c1ee91b710f23c5c3f186eb2d9260f2b1cc7a72d8649564f19254a5b3257cc2192d90aa225641be8962a5b3256c4ab92d912a6257c4b1896105a600ecb0183dd03de58e4bf892092cd659cc11488791e2e1f8c4aa809b26961e7437895ff2d924a74bdcd0472f713a46bfe94e9307e1bbca9695c0a41f05bc90752d992be610c96c895b1d2215444ac837d12c53a464ab82af054648243358f8912c20f7492c90752c96172c2df916512ba0f0415789c907a63a444b195df0476255405280a72d2e472499f8109252e452c745807b291e0654889569792ba47240849212ade325740d8900eb03f2f544ae981f2de25a5a96ccc8917fe2dbca6992fd25ae255cc21895f25b2256c5de8bcb25c23f745ea8be108fe19ac4ae8961233a580c6c68e9107ba258c64e837d06da468c0f7963920b225645c092eb23622fdc2a88b8b3016255458094cb1faa32a49628cbf2f0e5e145e38bdd17e6439c6488ca52fe6577497997a30aa219ac25398232f1646d2bd1cd1930fa4d2c66c97f919c65e8c7f48d112df657a4c1092af290636e447285cb2592530cb5491e9100a4a92a41cd112bd233649908d0d2b4a3f44a41932519de4c7abc5c4a70de21bbcbd24feb9d523a8ca9852d992be610c1ee895b0b7e595c4ac837d12c53a1e24f8e86ac7325840f78227052e4822bfbd7f717295b7e6be95111afd5b2e483945ea573553c7fa8f4c9de72e547798b96a8133f44a3a557d85ce45e680c9178a5df258416a8fd92f195a2e27f923a9f8b25840f78fc4a2af3434ad28fd122ad3f167e2968b1fb3089c904544584ba5112bb2c9650bca5d928d8c7ab236152ce74d8ea1296557263f785c72b914b8e9718fd8ad575aac7ec52e5a5c64b927eed6ab25c941f683e8fdc9fcb41f47f25785af0a4bbaaeed78519d15e26bc28ce69f0f3e1cbc452fda5fa5e22b56cc0d2d595e1e5d09786ac5b58b44a95727ae4e254a833c5e520cd59164959644aee33e24bb85417a82e257ac03d80712bd5e4ebc98964b07760ec4af5709ae122582b8ec4a72e395536aa68960aeff5dfc4a95739913a5ce29cfcead273d575e75495d6ab631bbcad8558f9d36563aab4ce972ad1577e70595dea52b386494a521d8cfa4872a1ac7db286960e6c1c895ea9d31704a74531581324c52bbed77d12c95c7eb8f8952ac7b1ba4b1e57259f125c92b5ad6b512cd5c667639718ace759acb3950b9a172257aa75c30129d552c6a588958a177174c3ed851526b93eee8718fbaaef3438c4a8843c9f73438c7dc52d19fe2031c8285843ac06259c4af984325a21bacbf3515b806a03640b1804524354b3e967915aa5a3256c4af92d12c06259cc21977912be42ecaee960312ce610cabe8f8912c65024a3e90331daa255417392b8aef3431cbbc52d1ac06259c4af984325a2256cb65896712be610c85d95dd1ad62dbc4ab8e9f093e2bacb6f96392f0e580cabe940912c625549a58c8729a64bf496c9789179a4b84a328b012b5a2f24b9592e325ca0b9c64e8d191f1246746c687d5236e46e4b8a895917062ffca1481b113224adc60591c11c7a3a24b568cef1eea301ca6592eb1fd632a46488cbf194a5e1465d92ef2f164bc46748cfb1a2257a47bd9002a96f0b3c9c456cbad96256a968d0c725a246dab65c95d12ce257cc2190bb2bba2554b01957d1f1250244b182e72d9627fca3e90330faa4ae423b94b6ad97580c4b3895f308642ecabe94092bba258c4aa82e71f125b2c81987d5257246dc23b92d0ad97580c4b3895f3086))))) (q (q (q (ReplayFast.packedGroup 6 0x4962c67cbc72abe439ac66c35b22dd44fe7f197ff227e5e1abbac955226e5dd2b41c95501ae5a0ac65ce6f1cea482aba9c2e72ea563267548ead09fa565c40358c7825a3d32c62c7df2a4146265de8bc72312256ac61c3dd125625a2c60d1e5144e478ac5fc8f309f211fc33585f0b17b255406b91bcb17719ac2539258b1732fccb5658b78dd660de7bf9836ae971eecba558b5acd61f54bf458b3a4de27d48464ee99dd22022bc1d4cb2f053ef68a88fbcb1633a9427f8fd2a64b254c2519324b15f038c7a858ad80760b4c91955c79256571ac55c42724b962a64a98aeb2dd1629eaf4919d1a215b6650b96d8b14b32fcbc251b599ee46d2c21d6fb2342256abc0d7813085628e4ad92c123425beac50c70110fd627eb48835b2bdb57b48fd4fef8d7e1c3a76dc7990f2e47528c7d18f25123b6c7f7589db07e5ff2c4dce212706254abf5c6872a8e5fac4f491eab1330b4cbb4589792c21afc3dd8961111621ec8fd842122196256b6792ad1eb24722c49d4c7307562467ba8f5f2cf15db65e39560a24f5b3c8934ff79fee5db2c47d0150b5245dac46c6870aa2621a8f7c7c912161a3c8f7544583fe5112c45d4c71fd93fbe932944127523d4a83ed07d1fdd6226373892f10f1621e3359750b10b592c2e5928e9df33be44ad518ba20e2394bb94e9192ba1a1c2df8e909dd73bac9a850919e9e13e48955461a8c22c4abd7c8f32f5d60c6ba2983125795ebe23e97ae9e4f502c79390b6afeb34347e05003813656fa952d60719515aa66878fc0b06760ccb3c52a382f64a8a77cc47f0cd63be2bf8c1a71ed93a464ae850b0c3a3a429ddc771277542664f29098a23b4d5c9aa8f4ea35b4724adf4efbad220d6c40888091df63c9ac34c47b30d1464658990df16213bae23d87710eb160367a7935725b313e44045305a60a4b6294cc5bf278e4a628c4cfe71d114a0ea2492832a8e40ec8c457ebaa8e522a7e2c17920494ba60bd9024acc753847a85671895a12aca96935730271adca84538392c207e49c14fd38b7e4f1c2fd4fe59fca3f4aabed1c92eae55f290bd21723d14f2e4af85cb0cd64f2aa45c95f0b7e1a1c8ec4fab925a2384a8f52d992c64b646c698431f56257ca45892f302659c4b31960311165fa49b1895d25d2094cb1593c5204638e40bc94072ed22552974cb6f29a60df45c08b8b12b2256c5ea92fd25ae255cb6292c52f0e2f34a5e92e1177a2f1c5ee981f12aa5ab44ff892f06fa5df44a98cd92c12247c492919d2696321c97292e92efa254c4ac96031962532411196ed1f8a469c3429176a5d3532c9748c9d2696321c68c8db919de5facc0651b59a223434af491b4b03f607c7755663b08659c44ae8fab12be604ca45892f25b25594432896312b6598c47984f930f5598eb678f5708ee2554173966304a63eccbb480a7267e58aab31d77d27125bb44a95671ace2258a748d09913ca4eaab38d2d930863eac44586bf12be522c4ff98132ce2580cbf487e10fc63a44bf38d8d12b625543f187e1125e4d2c6438bff16de534c97e92d706fa2e045c5888b0d7e598cb6292c52f0e2f349708fdd05ce61cc66c91a10b7e25643438d6d1b7234644ff919d2c06255c6778bbd178e2f8c8c8980b299646b49de8f4f275a44741118cb1193a4ba4c068c9121ce2fcc7f390bf172a2e5c0b98d5b2fe1520eab090e69f8b1f8cb76911d271211dc88657f19dde3e9288ec09b05ce1afc44596ed238a3b8c88e91faa35b2ef45e38cd928ca16fc479892f1a32190c8d69449160259e4a1992e91fce3a24bf856638f763a1c8fd84211e9d3a464a987bb1d0e3d3c21096610e1e47ec4b190e303de090c9f19050ace3522c4af892f1f56610c96c956512c6256cb388e8708ee3a444a951578b42168c4ba532592a61eec210934ca0cf11f42439256ace31bac37295e32ce15e664e691dca5df07bcadf54278d8a3d4a8e6c95b0b8e19ac8e64fab9f562552bf8cc9d2fe13eaea45895f125e25847d5934b12c53a2e1da8e8a9fb33f5496257839952605e65f97889f57254c7d5981712ba256c23f964b11e6257c33591e9250a3f2c4b0978302f2522c497984325b2255c4aa896305ce3f64182839f2ea53f664a9847f11e63f64a22942723924bbcbcc9066b0e333bc98f5817b086605c1be8962b02f25544af8953291627fc4978fab25b2255c4ac86872c9625844b181ef1fb2256c3358f7125de605abf8d0e72fe15b76129976d85965da27d5cfab12c55cb680c9022a0b301f491c4fab9f562552c25d84b19c53f664b081ef30c60b2c7ec4fab96de534c97e92d72d8a3f8cc21837d17024b14bc38bcd25c225644b081ef12a63224a45919d1b1a4b644ab82e71f563464c318cd912be24ac6dc9059060a0c4418783071ada356c6be91c925de33bc5ff8fdd2e5a2564c0b895aae5b5cb485f895b2802507cbdc5059925636e44ff896105ce618c66c8d1906fa25640f791a306da0dec4a98c89233a580c6c6905906fa25644a986872eda3e24c1d895aaedb2584173986306fa25640f792ef302e256a82cc95d17aa52f482c960920464b94b108cef17fe602ca6592e91c564bc4bb6829d241208ec64e97c3195242fc5de8cbf2dba3fa4bc490e72df633ec648915930423444bf9931f2bd261c49928f7b22ad5db64a9896105ce618cb04962103de) (q (ReplayFast.packedGroup 6 0x11dc4aa990926960f6c1738fdb12c21afc8e298d4aacf2234891c95b11e6140440486bf12c21adc792912312aa0144334990906f20f6cc66956727b2565c4ae8ee108fa06c4b2585c70b925b2488f8f55293252ec4a994bf26963f1c4b391c31152548ac70d3d9210d4d9e35b9366a17b22343ea90bcab7738ac978507b913241eac7ec62f1ea53f1e16990192005396e0da91d29d0b074c11d8238a5570494b9cd33b02b954d6b288f4ca7533c0484c93a8a5234e1c15c55bd88ee451a9e0c6690a02480285ec4fd1072448ab71c47d1fa54ebe9d78960ae6b1c84473876f2e6952760d891c2a5670efc17691d2b0271f64c09556792b6559c28088f308fa448c7929596a407166c9015909b21224ac4b453a3a7462582c84c92f3211436e3b790dab21324ac4aa82e700a2080cc61990926c60bf4185830d12ce4724ba98fb32dca0aecb599019111a5a94959949d12a65e34b7182132a355b8e4b086bf23fe61a4c6c96e2b213080cc61990910de42f4c84820331862174433886f06f25acc1aa826110a2255417380512696026cb768961238a0b5c9e0990912aa4d2c10198c32dda56f4433886f10a24a44334895aa5232584101895505ce026c8e283792d660d5412982610a8a01449d286bf2c9245b48fd94d92566563cb52901925225544acc91d8a5232574b0483c12522502ca9a9738a783627c9e0895d0362545484f80db01625a9480c810502f2470c0ae92ab026a167c7428e5b02ea3f1c1b38364a17b42f44aa98fd12a6080cc61886f06f25acc1aa895505ce01447c482bb2f1a56ec1089050b1fb63f44a98203318621bc130854531c21eec4f08961319a38ec33895669c7738ec4ae58e192a619c410198c3124a2174433891f10de5acc129826110a2151402898e12b766334a31825d23923d644a986712d66094c1308e872aa23dc4b2593612e86640c8798f4f1dfe3cdc35b92730d8a46ec7a9546392ba06c481c960928c563f64a982033186255417382bb2f1a254c10198c310de0de4b59835505ce0144add821120a142f64b389530a8a573485e98cd31f95276959837904062554c4f82e700a24d2c16c80b112c2427c35f895d23fe6364a4e96e3a1fa425285ec9610f7656eaa31d6bb2ef556eeadd8960ab7b630c4b0820312aa0b9c04d91c510de21442a286510c86258404d96b304c2080c1bc86bf2c9256f48fd94d92b1e518c8a353c192ce2584486949d24ce143c84a90fd27814a464aa809b0782427c94880b102f25a9480c549d921a52729e0d247278242f2c84c85110ce64244b38955318663744a9867104060b9c15b8f892ed2510c2a296e331862554c6e895304065da4a2182e7056e3e24c8489673216254c33891070e8e5dcc930895d083e42ec7ff590b8ce21514c85841f239a3ffab71d8e12dc60b9c028959aadc72574bb9962b220e58847f59086b13f5364b2458e192a66384212916f10de627aacdc967121a254c338891f10ba2494acd926f29b25b8ac85c9532536498476f8745210e6384c668f8eb2132554c6198dd12a6080c17382b7014a3e24c7a94452ea6631c7e2810712ba45fcc1d895ab20f23ccb2f4e3b9c7663f2c82c6b72ad538eeac795cd1c75640e89192b526c2490cc80cf792d6963fe0e98f50ab7b3d6427b9019009e4d14ade922cb1fb256c23f8669228e5754b6458fb88fe451a843d351101e5bfc8435339ab2e203ab2fc89b2cbd548eaff9522b1832394c6058af92aa5d74c5753898ce263e286ac90721aa06c44ae55f992d2175cafc58f5b1ea4e244b487252672172c4ad58f9a98e4962c7bc1691ea163d69c4892b12d163ce02490c0a73322343ef8808a1b71dac80a842921b53c3e8e482beabf725a42e595faaf9f5694be78d0cb1a7614c8ef538984064e2279cc88711013c7e0ca948eb19316fc4ae538992b64e149c4936311e655aa8b9c5cb22894e261ed9388ab8312acae04e3ba9b259ba852c955024a450489b902b200a3d4409c90a51c7645ca92ad0a1202a49529c4c95b0cd24e141bc888d11e614044038809143e15149c498cd31924f6480a8f1f0e423ce4b2588cb0b7e634c4ae92531e1e461278fd385111a256c28088f3100e202450f89670a8a19a49c498cd31924f6480a8f1f239a11fca4c91471ffe42749294f1fa712254c9a589549e1f11f4a344f398e42480479b93d912b623cc770912b2b2e51a479c8f0f1e3e46144ae90b30f92408480e89212b954e269c2888d12b61404479880912c24e244ad86690e424e14446895b0a0223cc404939912c21e9c4ad88f3111a1404404964b228e11dcc6a539992c21e9c9c287df31aa634c9985389a7121eec4359398a713254c4b09385111a256c28088f310122554c6e96ed04c209a416c938908ee6352c63c12f318d63c67bc85811f3963be85c8b82b1db19a4a6a58eb8b5e45dac74c95d0362452ac73d13f27f25ffaac5c95500a2562c1259776b1cb1a0c8f558e382020572c70c42525363b34a57559ba6d643d423d959aa1b7436c885527fa4fe4a1c503895cb1bf12b4255911cb1bb080c9e658db91e65152c6cc4fd10722032ba1cf55083e4064ba191fcb1af24bcaff879eb1ab45b4886516b92c228643978f7d21a645aac06c8f33019634e13e826923b9452e4ae83c10216452aa5fc95d078252fac68c6692d92) (ReplayFast.packedGroup 6 0x2434a1859919cce0834cc8533da67a255acced6732409666e7e08d0d1a1e467466d931eb333256cb64994923d1407eb25901f11924a3ac68c95f0a8a6342ccbc79b0de21bbc7c4895f0a8a63444ad5995b1a2257acc9cf6121995fbe47388ed12e95cbeb9797eeb323258c826899123e9421e4469086b31f257c9b498d0a9c3255c4b0835b00760b6c87c81f129c253fc0e5936cadeb257c2e596f4b31b257c2e5988a9c6f0b9c71b598b92ce48944d49220a92f080ccb1508b92ae224c215908aac27356cb095875a53e61d47dc516992ae45a44499496b3130b341629646b30f06c44aa4fcd9a0a56547e656139abe584ac98c12512ad395e4b18e4b1cae3fc4c98561392ce35ac8789612b2ef65dc4ad598192c6080ccc05985809240aacc1c9570cee536acc0c3792c91525e27a9496b2ff255417380511c7965f64b282cf00e249d2cbdc9db23ed65e67a8933b02d63ddacbbc479235159863758f7f2cc157ae0e595eab2eb0d6caa259739ea643f4b465951b2a2259a787c2e71e1d65c611d9207245255940f9966b1f46654acb7d00503365372cb6d1d7140647527d1cfa310f165aec7899699356487acb3c66b24ba409c213847926a165967c484a7057d658e16796eab2c33de47ce595f911a222c4ab803b12c1645e4b1837d00a2645cb3b595d8fbe5d22c73d8e730b138be7228e2f247d44c64ab86710a7244c2cadc9570a72589aafcc969125a1cdcafc8a23293d582e4ad85cb12b61404334960aa54701c495159598a02238c4075957a9b247cacaad8c312bd654e4b3933f32a3074cb37540d8a8a5032ca7ccfd25ee56d497f930720fa4bb48aa994d9b0a35d4a9d95e93297464c68955bdab7a256aca4d10711c65dcaca3c88b222d6516bff91bf30b1650e2a9895eafdf2e044ac895716da46fcbf759418eea1de44ba553392ce0f04a9959158faa6452c9fd01f120e4a3ac9ec6b52a1164ee4af85cb265d64e64a9803701b248cac9bce8921cd64d668795a4b26705ac90f5473a07651cc8f454fd92a6072c0e695411ea24014a7e55078b96541ac98d6812182011c0268f5103a23d32bb3c1b12d05460e8c19766b25f3d447f881d32d015c1e4b0835b1c263854b83592d92b24cec7a881012a0964ae4a9815f26764014c94c07324c554d68e59534a55703fc955592780e2498ac92c8e332494a5694a8197033e25cac92c73729e5648e4af86630d06496ac90c959024a0de471f591f8d0a1a2c8bb591d9ef249eab80d1772e0150c6a18926cb1eb63d44b4549d92b20de4028949cb237551c334866b2c9e255ab8dd71b252964664b196031f3647ccc8bc9bd24153e8e5128876ab3b56743888fa2ac5b11fc3d588f30e5e3cacb16591591525afab20d3632c8227f49b058e7a5a625645c18b8b31cd644e5e394bd17c6506ac88c95308fe1eac813590f8b3e05a44ac590daa8e592c92c559baaca1b9c7d9590b9f120ada8ddc47f0f761d62b18c7bd2c6138de4aa8f4d2392013471e4e339c6638dc15b5273aaca07bcb9d89609e6f255c4a98961007639049b94e89ad8a4b4c5c597ff17924adc744895a9dff3614a42d155290943ce4958f7f2b2150ee4ab85392875640e215889b0add5d0e1679002a3b717248ed5361911a21dac18d2bb3061533e5ea94cea1c3255403e90e0a8c7411c8f0551192aa2c04a3294d0a90b42a4a4292ed31863f92c7bc48523b550de9b1987aa2bf0bf48af533192ca1cbc998547785b251da829c96920a624a48f154e3972a2e5ca718957237e2564a1b98f6a747411c8ef58c792d224a439b910e9c7f058c02490c8a013094cb36503784065c72ac9c7a92b2548067098e151c2e444a852c2e712a945aeb67958f1e9d4c9e9938d82a95f10a4a57575ba6da0d6c1aa55678406559aaced3e90e263e8aa8bc961113657b2a1ec0d7200a50f40e9920ab1eb0f0482158e192d22384c70565fad2a62baa4ccaff29a1638699991e2a247510cbb458d587b66372a1ec24f287961b67ff986cac2b551cc295471a8e256e2c29c95500a2614c7d45909a18239c48f95149a9b247cac78d16531e1559e446895b2ace25a42e58669229223cc28099090fbe58548f155678a8a256cc8495670b96635417e914512cd6356446895b2ace172cc6a9122aacf559c44682fd12ce0c3418589cf26c62554028895b11e6140440486b731c216fc2e385c92d9225747aa81b121fe01f471d952d2932256c479965f12c22554028990931ea04941ad952305ce22a477891e12a2e254cace975aa93352648b558e192b623cc9b1850110121adc17e89672cbe2584186830b139e25540288669321263d41bc91471dc211fcc708953024a0d6cabe91832a8208ec92c91eb2a5a459484290a4a2d7254c1738ef09c774064ba95567911a0f6c1bc895b2ace63542e385c90b7e257471d916b12aa06c4b2580510a0219a4c6692010faa25741bc8967230a40dca5f83c10216452c73181d303aa402471f98c71ea205ac0ae516b91e614044b086bf2cbe1e9c869880722d646149d193bb28d138ee4aa895b31aa172428083db1c7625541ed895b0b7e25740d8964b11e614041bc86bf2cbe201c4b39185213a52fc8a591752f5e38fca884e3b92c24d2cc66895329324432c6ac95b0cd264248a3847731aa54a488658d592b619a48a3847f12a6))) (q (ReplayFast.packedGroup 6 0x35d4b0959c999c660ccbf959c79c3664a2ce2c95f0cd65b24b8b55a18d0e5682b40ce1b1c3a258c0f88ff103a60dccb4059c392c2238c28087df30f5545e2119516a88f255c21594469ebb4684832895d1eba5bcc7a859c18faa55aa9b2ce9721a64d92833d3c7202a419c7a95503aa06258abd8c7ed2f6166fe0268962a30325648c0899120d15e3e2a2892f1f4563b62df98eca85b50b4bc794e2b37b14f43f588a910f962cec598966aedb256c5de976cb377592c2e59022a69344349a459b18fbe66c2b77c95301ae5bbacdcc8f30c421e04422926ab36f43347ae8fccb1f3257c49598f8a7e304047a85333a66625a2cdac35b336950163fe9404a83355549d4507792ba256483b8487121a145ca0c93f11ea64d443638830b36b07c4a3759b39ffe61aac70c9690e4a6382999d3333363238c8f859af859e64a2cd6c06f00ee48e2774c1f92eb53bb67768ee8a48b283492254b992b611e4a5c59ab861a4062cd4c96106b600ec8cc5959962662bc58855ed92c21e9caf64e3fae2a580c4fe8e3e9e4b14044468f24ab2f494ca28903b24695236a468f50ac17582c280959732b14be6ab398cd12ad65366718cfd25ee56d497f994d25f1669e0f78962a3cf240c8f38a0523d96696ad29871b0e2343acd1c3db04066202cd0d16532d94d962a19364af3325a4bcc9114b33f1544c8a54318a7a64529b4c95726d247f2be3c92b1f325032c40c2532e855dae4b28953094e1eac335847f2ed6471abc0c1b100a20572c94c953200a64a47a8555388e65c7a927c4731e9d65ee4b0997b248d42ceb7c8960b33325a4835910eac5b0494a25572fad8a5cbaa49d4932b5a255ac30d1cf24b2496c4ac916500a23e74884812712ad5816b02890f12cd3caeb199385245d597ea328954a6bf198c8974f0192b623cc27f911f1e024d7ab81c96103e25c0a7c3cf87172a4bf4a698b6f16da26bc5cb4e8992b2255c0b385ba9f6b2584b7c8fb49f6f254c7c28fb6b17f171cc5f5701ae02259286dd0db12ad3b8e7718964a87b50f44b157658bda5d92ac6d5832b1965cecb98960b06360c44ad4fc783de3f1aa91c92f2a45495692a8964afd75fac4af5283a89e4a0ab38c7212ce14af6a6692bc9c6f38dc4aa54cda99a3a22944c96712ba040c9098e631f1964dea669936a1e743cc4af53afa75e255a9c4d38912bd435686a8958b127624c4af574bae962582c58cead31613eae2eb8faaa5334a644ad588bb116257abc5ca152f155b2e39b96caaf7723ccbdd51699d4245a2b30ce972cc138fe71f8958aecf5d9c4aa5273840649ca9d4c7d932793bd677a93a8b15b62b44a958bbb176257ac66c1f1319962d61ad98b4afe30b7cbf85693ad26254a9dec72727794ba697489689f8b3f144b45869b0d22592bd7d7af12c962362df988c9e2f3c5c4af503f915e40fabb0d76112bd595eb2b895e9fd73aac7f557b18e465ec273ec7251cf9478eb0188b2a9830c1c0bc94c0a13725a484d928ea3e325a48f88a1d23c555ceab9895cb2db65b44af4fb19f6225a2951c25b2545655eab29956a133257484c9288a74745949d15735ae6a25928a4d10322915646ac8895ea7bf08149ef507b8d0241ea7edd8c31fb559461049650a98b237ca625445860a5112c0ad8c330293a1e3938e869f9b3f346815945b28a639a89fd13f30b1479e8f389689ff7156c4ad8f7f2d9211cc7fd534187b607e4b6e4e239d363a844b489031c45665e70b8e1329c5591670e8e1929c550dea1b9184a25314f4894558d8ab63dfc2ac8f7d2b1952ce3f5973b2f7a23842ad97c9102a205ca599644a6ef22849bb59919f0a48d28f2c1b112a958e6b1c8964a2f745ec8f2567facfe257aac3c7df328d394e7368e251ca5544ea89895aaa334d447a986c72a31544ea89879b0f2a257c4b495f58fbe57d2a89c9530f361e547c4895f2a2625744ad85bf0cd6601cac393b308e618047e4551392be1bc437795132d92256aa89c95f12a61e6ca8989630dce258437786f1332225944af8953332e255c3cd82ad0f161e5415a82ab2aca3e249a0895f0f365e2c4ad534192b2256c33598bb276611ccb9290272e2a411c9a0895500a247248e091e10396597aa89d5833176256ac7bc46d31ed6646cc889532a2625743cd82ad0f161e5415a8f890dde1bc44af895312b611fcb64866b238e462cc5d974d2e26214c4348f2aaa27257cccb89570f360aac7c486e70de21bbcad8896112c656644aa895912b6645cc5d980703aa5c54aa891c8aed75d34bb55991b322544c4aa895308ea61844ac86ef0de266444af999712ae1e6c15682b523924d044ae86ef0de2257cacc895312b619acc5d885310d258b2a89d5ff1eb247244aa5341824205e49a092b52a266662c30c95f12a61e6cbc5895ab32366444af89530f366184373879b332e3e2415582ad2166258c7ad89570f161e541539565249e0ad44ae8953055a1e2c3ca81cb2aa6256a927d209249e4f74bc0822512b61bc44b3895f12a611fcb64866b2e9a496492d958310be21a4b8a98f131025f1ac30c9592f16256acc8c6e712c1554eca49454a167258c3cd95b112b23d6c4af86f12b32259c4a987910f2a55944aa90b312a611d4aa950b3ab0e560c86395ff2a8e4754b3a85150d124ad48598e6733225924c30933ca167259c9ee90b30ed6) (q (ReplayFast.packedGroup 6 0x4a44a32949315d639b44aa92911cd2255cb2889629cdb39b42a88b81258a42fc4ad9197319e6234a508961279a586ac67cbd5177a2ffcc67581fb03e439a948cb011faa61644af918912aa39a41cf83951caa2dbc4a997f9258a2e044ad866b1cda0d2c948892f094e5d7a948ce0b2ea6258a736c9571cda1544b0d92909cdb382cbaa91c9255a2582948d75512c139a6734839f072a39549b18b6f12ae592c948895b2d8a61648c49a5112be60747ad830b1cda0c144b3855134a6679c84296bd2c36247c492966b11062584bd6895315d2255433594c72ed23fdc580947712ca56b447991c708fe2c4494291e921be201479d9120a5234a444ad9a571cea3d6c182904d12cd695ec2d91892d8a6072948d6c530b269447ad830516022ba4b629859231260744b3895f12a64d8c5b789572c965fe4ad692c516262c445c084e109b64d444ad9085298e19ac4b388a930721604b5a504daaca0e7c1ca8b6f12aa2c04a328fd530b246244af9493210a2baca63866b279a2584c4c892f2ebd4f36ab286e7279a258ad24d0f532cd39a64af8e55072a0e7c7349a491cea5b14c2c9189303a381c8269291294202844b092ad12a94a4672a8395073e5b144aa91c9255a4a444b0504d8dce25844b189552b5e254cbc5895aab5f24bc2a889572c9656bc4ad5a499cd239d4d248e69073e0e5472a964b1c0e4134d2b8e0734920e7c1ca8e5534b2256cd2a82fd12be24bc9b1988312c24ebcd275a59a31a501c4b15a57a3125b14c2c504d92a65b14c2c918912aa60744af8e6f094e24bc86c4e75b4a25b14c2c50d99fda256a737d1c9056e501c4b1588392be24bc4ab964b2d8a60742a889632b5e2552d2ac95534aa616c8c496c530396946d289882aaf71c84abd5a4fb0b64624b62981cb4ab39a4d2a9a4f23126924734839f072a39545ff90e734a239bc5808e6934a2257c4b38e5526c6694c86c820912c543664b189571c0e259c4af9a530a2e2dbc026953512a62ba4ad68b131622136c2709351121a4362737d1c9056e08144b15a55b4aa25747349343349239bc73a8963040a01348265a55b4aa5b14c2c5a5592ba2ffc8738bbd12b64d0c5ea8e5512ae2f1c5ee981f17e65e9cb798f5116de255cb6292c51702048c8e48e1f040a258aaadc1452ab5603ea4d9841301e44f2d29c92f33cd69469a1976cb49f5b14c2c5a4d97165ffad24d04912a94a464ab8955303a2dbcbaa8b81258a2c04bfc54a1a9420b4c94855af83e65194ad798bb3491692e5ff980aaabf06140bf8bd517d2557ac17caeb305d69265809432aac35584c4154a3a6c621dc44082fd294546268c48bff21cd565e49795ff218e679a7cfd8c31f3d55364b081fd2a9942de4b290b72c62565ad23d40732c5691647193fb324a259ad21c95522c256e27fcc9571e6e04840918ff8adef5bdc4a95a418fb251e2d1fc9650e4242da938c96724da28949384f2192c210ac7905a3db07e56da77bc9610dce3bdad1dd54f1e993bde4ab896111263bdad1cc6c50d625b9ad1bcbe117ed68d6421884712e9576e8869360a75f1b9cca34f2d91fe242c796573f91165cfa77bc95312c21ebc2158ef7275e576ad19c6830cc1678610199e0b4633dfcb67973aa85b5a64a16595d92566572d17c0f920d168b63d59a2b88fe135289ac905226968a67d68960b44f4d8c7bc831324d96896ba490bb2bfd688e37397bca0e322348385089911a4222bd0c88b2f413eb6ab281f12ff9582e4ad88e312ae223479286692c156846d0889669e3703fc0af91809e3b259c3638f1d1e363eb2b9fd95f2cd65cfc4b05a219032203a8f3d1e712d1679633599e49e533ca4cbd5a1fb1ee3d4aca0d66b06b65afa7b2cd031a0a0a347b29940b43b258c0ea9676b41368244ac5a1b8d7665ea95ed2bd12ad68664958968b18b24acc625a179d563a9c9ce54b98cd652e2d0acf53278e121c30c55239152548ad09c4c1097e43eaa27c5bf289d68462879a0f92ce20e43ea926cb41b25640289a0b92b2041cd04c37d1f395cfeb9f99fcb40f52ec88f5a0592d20f0484d572dae5a25a2b4ac1c92d2967aecf58966b4071084a0a548d82ce16c44ab54199e9e434ca0c5741a6c60cf4ba058f392c63fc41be98f329195056a0a8960b3c355940f799e0b4030efccffc38123a5672e11d99cab3fb59accaf922eb3f7228c44196beb3f321d4cf396031f3967de40889ef101967d6280856eb2e325840e69970b3e71b9c4458fa2b3e32ef4c1854358ab250d2717d6a31c5d67be0e69208b2c3574c8429960b36366c44b45623ac06588acf6d9411a0967ae4549762aed7256c4b2872d11ca5daacf4d6f3232a4192cf3c551115221d2820c7bb2081679623c971eae1f2554022970eb1d711cc930598592b2058ccc252bd885647f2ba2c0512eb940c62e387ef206144fea498bbd1fd25b1489f918912b65d1495e97a720ca3d8ca715035a06a63aacf1c4212bf96786bf38960b3bf15444ac98cd0a8a255a7c5c6f11f1566d617e99b4b3bb256c33495bcb3b733bc8ce8cf71a223434cecd5e92b4a675e7bd9408a2c34584196833329b9465e5cb8b9517d22facbd3863b232d67564b0835b03e25c22867c95f0a8a433ace9c50126d167467ae96fab39f2ef47f399cdad8a60727aed7a71eb93bfe6ba93011dfd672e0e69206ac27) (ReplayFast.packedGroup 6 0x255c2d59a69a8522562aa5d54b12cd62569d88f26a3eb258c12391f49c4f389c716909eb4cb1cfc4b4598db31a257a98cc7e112b64434b6499dcb0af615c64e93189e470b4c80151d385da0dec8e9598daace42e44ac576b92b201441be94f4aa270e74a89976b331a25844af83a52c96559479196dd12a93c8e4ad873d12ca11dc47289552ed20b9cb8694773216254c8e3934d1e4619ac7639712b31b5dac39e83a52a2655941ce895505ce642c9e689532ed64ab4053998d12ba55c44ad598d92be24ac4a98e9f1d3a0e8c9a1895b0e7a66344ac966f12066992bb5d513073a0e94ab2895f12565dacc4a9a6912ca5dac4af892b2a2655944349a6b073a0e94ba98954b12b62541ce83a512aa257cb2582e73132642c4a9950124b162564b0989512a969ae0bc895b2b8a2572d34d76b2a260e74ab29a69073a0e94c4a8954b4d32584b6e8954b4cf257cb8e866b24b15daea89839d074a5594bb5895f1eb63dfc495839d074a592cab2977124b219ac4ad576b92a646341738954aa270e941ce86e712c20e8cb2595652a260b4c8018954acdf259c0ea966eaa27257c37389612a265dac16592ef12a9699649587eb2a0d698e74f8e971d3a257c2a8952d2b41568e4af85452b4569864198f68b4bf238cbcc5a5d8d6a3d3ad2dc28f0516591ad27c1f907b60d52746c0512101568e4af84a72b453cf64a984a72699515ea2b8f3ca6d3255c74d8e971136108c9b44e7fac0a240c84d51d59f12475293ad275247a39fc74658839d5a52ead2ad3852e0557ee4b487252bf56966ab296dca09b65a47ce50a185fa21dab4fc2fd3409454e64e896325ce4bacbdb94ca9ceb55940f7994712c14a46a438ce29dff54ec77f4e71ac0622a47cd90c923e625648608e712675584e6b592ff2c25390e7228e49071e4842724ce491c8648f2786c95d07823c32afed5fd12c139469c290f6b05f592473890c0b19f0b4c0f796ecb43b258c1739a1ca31f258ccc0820305ce01447389094ab5b258401d835b05a607e48cc53d392b22e048df9a4ca867254c25396f6a187222c35a90c29cd31b949d44f95ab4a3c2c7ca57f9a8ee4f12ab0c1b12ac1410e88a89cf208554e60929538a0474d0c81152c586d20dc44b958a9a70a626a85fd6032fd15cbeb978fe8a6eb5b249ba4f1b9e362562a2dd9d512c21544b588fad2e11594e2a8892f2ca55ba636496e6b327664c7e659edb3da340a973d2e7193a32a2c0ed407310146264aa8b6f12ae592c5808fd530b246244af981d2dd2516ca1490bf3152129c4ad892f1fd9516e5808fd530b24624c0e96e912be2e04a2d868716de4b14bfc94651cd250cab74cb011faa61648c4981d2dd22dbc9e995ad12c54f4e5c0945b258a42fcbfc941f12b62c048c494652866026c4af868712ce15449e990e312c60b9caaf918eac6f3a1cc3655ad92b62c047ea985912be4624c0e855100a20b9c5b78957285242fcc5496e92c9619acad682e72c6e592c04d93df34a240640ff82b7057e0f7405a9852ab5b2ba4ad68b131622526cc2084e1319e1a1c7b8955f231f257c4b385170d0e19ac45485512c96522c251849f218e24348c7555f830206148ef58cf92ba67a4c674fcf80a20de48f9545b92b62dbc4ab9859258a633c8cb90beadd35ba44b1576dad8a4b12b74d6e92d8a6162b74cbff21ce5ba44ab976d28b64624b748fcf28ca256caaf895f0aa6592c4af8b6f12ae39bcc17555f8136256cb7496c517fe439cbb68bbd178e557c0bd91891f9e5194728929116de255c9a582e7280e258473a82e702f60f04728812300a20df40d89153268603541e983d703aa4584b4f4e7597024b1485f9401283e465cc6792a11cea25941cc8261238a23cc8504e75a31a39d45809432a8b72564028837d021606c4cb452a184a6691a7e7cbbd12b62ffc873895f16de255cb25895315d219acb62985923125db45e3981d2abe154c58095ad2ff22c4c588949b30824b1427099e91702633c02881b10d0e3f3c17391deadd35b14b745a098216682279dd59d1f9162c6335847f11e662c2b74cb6f12ae61648c4981d2dd22e049628b012ff23cec950820512c54a8604c92a128b53ceec2c9a5112be4624c0e8b6f2dd22e0496290bf12b62c04bfc94652866255c8cb8f3b319d39d6b2583dd2f7d695eb2583dd24b53cee7ad95aea1bf0f4c1eb8972ac6f38247089a50add36164b748bff2eda439a8bcd75522f1454ea0393df22a55ba6c2c9189303a257c5b7964b12b62ef45ff8bc721ce557c2a896e90cd62c04b1b985917fe439c5de8bc72abe06c48248962ac6f2ba4a498b131622526cc2084e133d2633c3438f712c6e0b9c4b156378362477c0288962ab5f1a1ca7498929cdf24bcc5d504980a20b9c77856e9b0b246244ab9429217e2dbc4a98aeb2dd13fde2539806a943129c7f64e55ad8a6162734c5512c96621c4ad5291a522616c8c496c5303953d64ac810b29e95f06a6592eb195238acbe0529192be4a44b629858a5234a444b385511cd2382c703839f072a3954b25918912aa2c04a5082fd26c63fdc8248e6ea9432584a50892f12c656bc4a998bb12b552867ea8e0b1c0e2dbc4ab94a12eaa58dcbfc4ff7925e4ebab58c8a90aa25ac2736c6bb106e67da948cb011faa61644af918912aa39a47058e07073e0e5472a8b6f12ae)))) (q (q (ReplayFast.packedGroup 6 0x69c2cb0c7db32c153e6a7c8960a29b533c8a6578999825e22aeeccc12bb95e166609784a63b32fcaee4fa79f4e4c72b03d60725cd67a6b038caaa997532c97356aba99632aab56cbf52d59439e5fa90e69f0f3e1c5e54ebd9f0e2f3296bcf8725ad4bf697e8bcab3e34bf45e64fe7a5fa4b5aa49d4931fcd3fa6a498fe89fc7524c5e456c5ad8a3f8a969d6c525a53f567ea8fe2b2cf659c4a94ee3859e3b8ad1cda391e9d5336a6699f0a9ef1874a7b57658bd65d92c93ce0f324d497e92f8952a047408c4b455afab5e257aaadc1472ab563b6c76895eab4356844af5831a99a60c2a0dd41b12bd63eec7d895aabef43fcafb4ebb91523aead18c6e734615e7ebcf89649ceb080c73a5539aa722562746ce8d12b13c8e0f78f22a09341244aa4e6f9cde257a7fbcff712bd67f644599fca08341044b056239152588acf2d9e512a5537ea6f8960a3970b9c4aa50898fbe4222a9bc8ef2a6d4d9674c9364af175e2c4af55f5abea25a2a01d40312bd4aa639392a8a4af121c92b50c3a1862582a2bd45712a5410e8218968af631b94bd856619d3659828b4ce9d22d13bd677a895cb0271c8cc0953bd8b864ef2c41cea531055a66b4c8aeb328b2ffcb6292d325fa2554580913528ca65148e58ebd2d5616fcc0599e92e8e524ca778b6eb0b314e4a1c99f4b1cf1b8c39a93a8ad3352cc4b49699094e25549a58962ad332ffc33594b312d25a6464498e716023f5496992fd1d7a16fc8e790cf33993af68e58ebcb1cf19ac5808fd525a6639cc2c93d30a72473c8eb85c90b8e161c2c4895534f614e4869963d269169ee9a58962a837128ca8759d392ae19a4ce95747970625644aa8b0128ca5d1aa83cbff17063e1c4ae8bd32a0e5b14b5598e7283552cea598b831f0e69ecc7391cb179a2ffcb55980b177a644ad3dcb011fa957d649595f4b39b2e0c7c3985b23962ffcb55980b339a67a2ab8c73d2ae1637ec87910aa9675a64644895f17fe172ca5986692d8a4b4c97e98df12be24acd3d93cb12be52cc2e5895529f6128c24f9a7907b64ccac6fd0550d0e637cb55980b334e65149e991350b122bac78b9720b4f7257c2e594b32d8a4b4c97e8bff15d669ec495895eb4f753bc89a98df328a3af2d3cd8cf12c552ce5ff8b6f29a64bf496b8bbd17964b84b55980b32265b14c2c4ebdad56669cc055a71b0165aaa80dc8932035506ea0d980aa03724a43738876b34f2f34a5e54cf9faa4b4acf4cbcd17925caab16c2fd2c595a665ff8fdd31be4bf4b6292d2b46f25745e991a1346d665ebd399972d3267a2c6fd2d725c22ef45e551cba5ae2f349705a21a0d6527aa0dcbcd17c2506a89ac955160251948a655f792d24d8cafb913512cd541e5e9895d25ae4b7c97091a1177e2f2a734d5ff110164c6ab39930a15f1a1c85750299c4e3d42c21c121020a41a295dd2bb3085500e3349402a4ef49dc4ab579384065bb2b3ac95505ce4382c3bc95d30ee17b4b3a51a59d7e4692950c96325420f6cbc98953094e630c4aa82e7093e128c8148f891cd2541c7a7907912b639f44b28e0712c268848db4ebb9f36580c4ac921f1356588acb5c95922ca3de4cb55a21aba613e4471888b3441541ebc989532542630c24f84a32052240c39d950712b539a695098c32f26254c253849f1f12193c7bf914512aa1cec17389651c0e39a44b04e0783de61f2950d79312a6127c9508e070e763dfa703d2a10c9e5e4c4a9849f0ca6129c7c489551efe0b9c8a289651f66618cab293a912c14a86bc9895312aa0b9c24f84a32052240c7c4892b24e6424ca83895aaf273e24bc983db12c64a84703903312ca24ac8a24e0792c65e4c70387371d7607c48e589611eb2637a75dd79307b64a84496914512ca258cc408954b1bf54b436498dea543172c4ad4fcf9f9e258abc9d79312c567fe0da82ed33fd5e4e3f5890312565e4c9508ebb20d6541c4ad5793a542255449587eb1f125e4c3f5892b12aa240c445896126961cdca83895aaf2721dcab28f15309a4d2c17389612c1e5b3ca3b82cf1daa5e4aa86d6cf28193a86a068960a54325547038903254224ac7508e991e254a864b28f5925421cdca865843b086533aa86c92b0fd65432b07c2bf07360aeaa86d50712b5381e7068e072a1a583c7c499a72aca406c4b09a7112ca3af449586e51e25669ea86960f1c1a381c7c499a734e22594a59960f2a1a097c4aa98dd12c552ce392892b2965669e4b099a720355436d3889650e4a24b44818f57095a40a4a86895aa1c3255402890e0b4e32554951895d34e2583c7c4903312c569de453959cb4635594cb18962a367221c8d9560f9206256c1ed87eb07220e6cc618f570b9639f4a8399250e7665f49c2960f12aa4d2c4b1560f92c2222cb079a30b4eb20644095195a93661048ca913cb4e751dc3c782bcb4e324b44ad85d7324958a69909628a7ff25640b593feb2d325641be810b2ed606c40289968a7ff25640d893feaf3f23ccbcf56c7a2425b1ca3b82c0a7074e1435f9382acc7255c0e6835b2cc547f67c2803b23f969be4799a40ad3f5a7c4b45a6d92a6550480280732bc154068f589e923b161c666d932130e1649e4a99387324d68ce2df86633465495e23e861f0ee2495a92fc961084e5c6492f5a6b92a610ac76f542d9afa35fc424952f172a2e5cccb942d1dde) (q (ReplayFast.packedGroup 6 0x38bad7cc8e329e16bde419883521ea6bd695f9536af974d0cc7a594da5425c5a77fccfb1dfd6ae66438c9d12c62ef466d97d92d5a454cb6d8e2b351a3244bc48ca535726534b7d97f32f963d72d79c10b06fa4132d6cd6b935b16bc666d8c8717064b5ca678b8b337a3af49708fdd346e602ca658e2b2db62f4c4ae9429226e40ac0b3990316de3f64bf0948319225e246529ab9329a628cbf99aefa9363dd2d76c9570a024112d75d13d314543ce33588e32ae2631439d90f2b5d30c1c811546792561c94a335ae791e61f54280888d0bf6187cbac4fbd9d5e3ef2d49d9e935256b865de93c335c168ae3dd9a2ab45f057cd17553fa5fe54fad72cbbd2fb16b8e8c39502b5c36a34ccb93fcb29b336cca652bda57a255ad6fd4831e156b7630586072d1d4af628092bca5b323cc3978f7d221a4b62d62c7ab094e19acd628f3ca8673b0475f9a2aadf300ecb7c9432aaeb55d4cf259038a02640a7decebf1f7962ae76098aaa2a33eec8a88fb4b5b755bcd555ad9a1ea67dad6bcebf20256b5609398bab1431bf4c504fbd9f7a3ed2d69c6892b396b463ed95d2a103049484055098faa560c7bf887f10025422d67c31706364132d66d3a330755f7e7bc97deb5976104c145ac98e4643dacbad97512c14366b2590d8a9cf580c1b994e6a2733a6474d9138b51f2e044ac974729a26a3ad63c25305964bbabd4ccef233a33dc6888d0d2f5161964b28cd9233a338cc3250299c7a40a282ad05512bd42ee85d8d5eb58b037cd165ac39a22652caca99c8b58352f4c8990b9177d5e26c0b94892f116afe8df97e1357d54fea9f9484b57f46fc5ff895b21722f54d5ecbdd35193bfe68895b52bd23bfab43c95512ba01ecb435abb877a0ee44b954af9f823bfab13c9571136589ca1c94af1ea54d5e99096291a263f0497d8efeb3af344c68692cb1f82675a917ce9b1d3e48bc9c293572a11673e5ff895912ae50a4c2d97e1339e6a32d5ccc8722b2413cbc4994cb56f5b3cafe5ab58ab221daaa9c66b2aa5539e1be94e710e9486e0b18049243568a6454965334516aced1b8bbf32256ac64b182032a055aae64896aab45719acd155aaf85ce026cc3996ed2dca51dc87d5aadadca428aa5cd4b912b56aae7a795550d924d52d54c95312aa51945758b0117fe255c8df8b6d12b64b3c85c8bd4a23b1ebcb8f945708425554239911cad0f5a1cad4543b92ae19a4a1d5aa7a8ee0aead52d477059643da910cc9322b147de75f91f6ac5358a4c38522792ce489c4e69220b547042c083895d1fe657e2ce5d9cb12c16a86ab393df12ad6a7e66d8d5b209e338cca58cf725f661bc7e08d0d30e2340c68295952f661decc195a5fa20e697a9a7d34f12d13a161be805105ce3a12d4ece1b1c3a258c0f782e731e5650e098994312b16a6e940957332d64a1ad4ccbff30156a5e1ad9a4eacf359e44b091a312c53dd67ba8962a93f25a439d949eb52b6a44bc253d3ad8a4f4c5b7574797025d1ad49d789352332746524f919f222704905551592aa0b9ca8a56118de25842c53d8a72a756a3ebf0946b1fc5599694098f124fd4af64ab889b257953d629c910929e9383e74e8e9f0bbe4e22708c9631c22383ca039a1caf0f459483a4ea1aaca07bc75050b3885e42cab62d6c52ffe5e1cb32976ca813356c67d92f72b6a35b467b994b329e57a46be8d7f28565024a3d90baa09b41344ac5a8d977a256c9fe90e723422f54bec5a8b830e06248345a89a20e238c88a5a8799b63e92d42c5bf29dd6a0eb0283c124dd6a06c6183db20e169fe41c9351202a11f478b5055a5424b22836c3bb077e523abaccf5326a25d62d3eda7d20da41548b2895b31bf258c4af854506a2270c2e586691fb641e64aa82e7330d41564af90550b96256a82ac95f20aa19a44ad506db4fa257c3f583db07be41b437286eb20f26664289935cb30f25544b1895932fe540ad3eda7d0a8a257a853ccfb25ee56d4ca58cf7329e57a46be8d7f28ea210485dd5a520e766dc68659bdaffe4fe47ea54759fa251d2804c7a30f3d69f64b19a7d05ce255280dd7d927f23fa2789d33b1ea205a493b5a7db4fa240c78989650fd6224ca3e88770dd65594865901b2012254ccde895d20e6257c85d9388b37b51f43f58893337a256480d90cb10ee55943758f1312ca240cd3e900912a610ac43e89632e42429ccc3895532fe3e6cc1790c11c4e3d4407f921f1d76637a853cf1312ca51f444987eb10ee559480d9a7d1206432c3759009214e254a804c2cf057e402483c895eb4fb3e24a01895a9e2751f444987eb10ee1bac8658f1312bd5c86b01837910f9662e4b3837333154fde44d93f6b007338cc014f1792ca23cc92958e992ba4d0cc745517aa2e2582c47c76f22ae623a786c1791e19674e4ab889b33a5549e946895b220e1404a935139a98e19c489c59a7b19649d2d3cd86112a94f069e08956a69367c4a5e5211835a065c03d9210b007356c66d98172f664bccc3895b519fa652cad295e93005511e33b9446b3a7108cce95a7b8d7e1e9c92354b397ba62e2999c5cb07b6630c9995699ad3224bca594fd59faa5ffcbc396651fb152cea59896912c64d2c4aa5747a99e2e2cbc393d316de3f62973d6d912c95df6211910cb4d33f8cbf08b6f237e69a45b656d98d7e23ccb6c977cb4e33f9ccf892e1297a) (ReplayFast.packedGroup 6 0x468c975895d20e663dc6c68cef22ca19ac87190f120e2255c5b7942935e63f646b597e12d5a5b6cc5299cf19223c2c65295dd19f64bdca798db9295e19ac83994f31b723274644858731862e0c580907116de3f644ab9429299e2e2ccde97e112ba673c6488ca526925ab4b6d8f0b2bba25844b191a325ae3af497092e525d662946778cfb25ee438c8b29af31ad643c46ad98f71b1a629c4b082cb193a32242c3907331862e0c580907116de3f644ab9429299e2e2ccde97e112ba673c6488ca526925ab4b6d8f0b2bba258c8d192d71d7a4b8497292eb314a33bc67d92f703de438c8b29af31ad643c46ad98f71b1a19ac2539925056a0aa4d6a8e6f1b72470475b99011a224bec97f94851b0a35d4a9d8fc11a1a33dc6718cdb08fe5be43d599cb28663eec22291671f6a4a7cd1658a79a3256d497f994f290a338c6c28cdb314e35d2a57c96519b246746718d112f5252bac7dc96735e6255c2a298fb1fb662ec4b293e31c0d52be67b8d0d295d53cec6188e3329a53cc75b855920d54a7ec578fa8b2034704d7987d51a063414aca99b71f9a0a4499d88391c7e64048344f03a62651d2838c7d512c6257483998c331ee25842c390e30a8a223483897491e82559475c9b0b2ef20b2c9878f030d2a4f04782929eab9b0b2cd85c9c93186433c9f19964a0e725842c3916521c641cc4aa9b0b2b9a3ddcd858965358e39f46dc98b111e611fc4aa91a120e663dc6c689610cd6258cc6792b735ce60143269ad6b00b2554173890d0faa23cc23f86890d06258433590e30a8a22342809749236641ecc0297210bf6655c8bb87290c021d8a95bc95512c2258cc678ae903de5d5468c8b010b0e2e0c5b78fbd361a097c12e9019256e5c2caa852b799de25948ce8cd9193a25844b191a325ae533c5c599bd1d7a4b8464494291fb25f84b9592e525d638ac97887292c4244f495b98b92db6605c67d8d112bd23decc3755cd92ce448cc3cc66b30f2255a891c96306fa07bc7089755209a041c71d5899b132448ad86d77122456b1ec58847f0cd6255c2a2961d35cd6c2e4aa907312c25b740f789629eef161c5c192d71602533c5c599bd1d7a4b84644934925ca25748398d1931ee36344b08cef22ca438c4b18c9d23464bac7bb896519b2467471592f1361624ac6dc8bff30165b6cc0b8cfb1a2257a47bd9ac735e661bad63cf7712ca19acc7d8956b0cb3f64d5e5b0b99de32742c38b8325ae2c04a678b8b337a3af49708c8926924b944b0896323464bac7bb8cd91c5625948ce92f112ba41cc68c98f71b1a45948719b0b28526bcc4b38e7d1b723c0c5b78fd92fc25ab4b6d981719f63444af48f7b30ca673c7855b0b9eee259433598fb12ad5ab65ea8bdd35ca5ab2c02c1ef0cd65dc492c4f03a2ca6bcc4b387d512ca23cc23f866b0a8a2234280907b2e9241c48d997210bf63d04cb58f0324b25a748bb94c71e2a60127bbc96112c641cc0f796dd12a941ce8398f772a615b2e47196ca9cb70ef41748e5aaa63129c4b288f30e421eacc589621286654c27bbc92f0b0e63dc83986892ade3ddcd6a896112c625548b290e3361632744b089632346161c5c192d71602533c5c599bd1d7a4b84644907331ee1a24ab78f77358e68dc97292eb17a624bcd6a942912aa46846c68cef0faa43c4c929435121a68946dc95ff16de3f64bf08bdd31725b6cc529b0d1d6e3dfcd1c8bff2b9a1b24a418cdb1e165e246718cfb2dfa0b9c8bf56fda5ee356c4b189611ad668449ab913d304207bcc4096fcb61b24bcc5d5b0b92ce0df4aa79a0b27926614173991703a63d448e48e3cb613259c486908f0d9249bcd0fd2711ef23aeab7ecae931456b1e4aa956f22ca65a44b39ac71cde3dfc7ad86c923926b74d83c1051d753dde497866b12ae151444685012c3a57547bb8fbb221a4c3cd12907111723cce79991e2a0e72f5483994291602161c5c194cf171666f4871866b22ca129c4ae892f35aa258cbca8b6f1fb26bcc4b399251b7243c464e92d71d7a4b84644934925ca25848d192eb238263dc6c69b071d6e15645ff99cf2aaa602c6488f0b254a6a545de97d927ea336c23f88f30f563be4a1990152dfa1adc35e9a1f1efd6c1e49798baa0e7129c335979512ad4fd66b58d5b12c2258c8d18cef302e33ec97b8ce3329633dc9ab92fb304261bcb7d8fc127ea41cad82c2cb03de46b2d80d3a3276566069529788b607340c1498d04b32f4ff4ccb9a8cb5c32f54d70895cb5ff3244d495123a24649828bfc96312aa45fc18d9916b1ef0f6c4b098f7125e07e4d7f9b033262258ad81c9652dba2552761cec31d7e442ad7fc96131ee07e4433885d21c66bfc1ad962d12ce6c0c486895512c666041bc94d936016c0e4b098f7125e6bfc2c3916521c625744b18379319a470c185957d12a96c06c789266b5ff2584c7b892f03f2255c4b1956712ca5b744aa58f7b1ee0d4c8c396b32ee2258ac7bc96131ee2594d7f98f712ca25844b181f104a60b2cc5d99df06160c348d68954b5ff4d044aa58f792c263dc4b192f92ace0c2c18689572afa2552c7bc96121c6129c39087ab12c650cc1bc92f931e24d8c17e89671cde21cc43198132d6a63dc7bf5abdafc26af2d7ed7e130cd61e6c7d8964af735ee44b24edd92ce3b74c3c5ad79d826b5ac7bd8f726a16bee1078e2f847a))) (q (ReplayFast.packedGroup 6 0x5ef4c809a231cda561437c8d1920ca67dc7d293512552336abbcc95d17a6520c3418689121a58dc952953719b65de47159789091255bc67d8f811a32586497b90cd190e344464895e9194a3decb53932b30555de644587d512c60b9c2a289570ab23dfcb67981135563d6c35a96032c32472492390c134161c64d8453a9adb22592c7bc9671c2263dad75dacf2ced4cae4b197f3290e4cacd75527f8a8a255c2ac8f7f2d9e3d6c8e481051d765ef2ca6c96312aa0b9cc6f854512ae049c2c3916521c665fcca6896331f6255417390e32746637c2ac8eb70c9649fc4b198fb12aa0b9cacd98df1d6e15647d995550c96438c9d193b327523dfa93fd27f12c9637ec7d8f2f12d2161c33590e331be5c5c1ed84a3093e5de498788b921e660bcab28e22b05f4594335987712c625541738fa932fe60bc8b2866b30ee258c4aa82e72e2e0f6c24f84a3218e46dc870910b12b960be4b3837d20a260bc716904cb1bf19acc3b8f2f12d2258c2c3916531be080c9f897712d6641e29f8c66b24b138b671693f0a21719acb8b849f0946431c1ed943521d260f2879c95722d210ac44996cf21e6442a83cc963040641e2c6fd8df12c663ec4aa82e71e5e25a42c391650cd6438cb5b8f890946127ccbf98d31f52418cab28e22a0c7127c25184a71f12258c17390632ee25c7415d96e51c66097405a970b22766532b5bc66b24b161de7c492589c47222c8868876b29b259c1be90ad305e4cea89dc96508fe19acc368f592b92406489d90b32d4949feab4986cb1bf63ec4ab8501208943ce7d188791e823ccac7bda0d23913cbe79798f70c9643cac7bc96331f624ac797895505ce241c34498f70b0e459433590e31fb6634c9d198df24fe241c49589630cd61facca68e232e4663e4c3b81892a723aec8db527f92ce0df4d79996b24fe564425194c32ef24c3c45c96b712560f6c8db91e3110a432cb4e983cad6f68848f885ed2d6d637e495866b12ae45a4215889334fa637c761910b21963ee4a63930f2ae222e479995ce9e5f24ac4b1858722ca438c4ae8f2f1d6e15142ac895735e66be44b34f2fb1ee19ac7ed895d31f624ac4b1858722ca438c4aa8f2f2cea65fc1739af312ce1facca6910f1c461cf492c98f909463d64a0390e1306e0d44a814f2f925619ac4ab91690856224c761910b1e0a61d47a08f2f093e530cad94f2f92564962870c9552c063aecc8490c101fe40a2c7bd8f712ba438432590f2a1c363dc4ae8955120e1a24495896331f6161c87190e11f12128c24f94c32ef2571c173930f12ca4e8c45c959b206e46dc43b8f2f23c64a84d10987723e14386c7b895d125619acac858f7a1c645942c398f712c66bcc4b38e7d12ca1fac495866b12aa438487191650b0e63dc4b19af312ce24ac33592a124b23adc2ac9af8a1c3443cc638e230e7a3dfc17392591f12531c8708f592c5d63ded7698fbb1f625a449599b0b0f317fc90a55cd86a240e279cc5451e7141ce99d91c932fd52be1738e06b1f725544b0858722ca438c4b181ef05ce63ec4b38e1106fa52bc4b0896303de41cc4ab95cd30f163ee64e896112c6468c644858717064b5c58094cf171666f475e92e120e62ffc7ee92eb31f62554c6198f71b1a33bc8b2866b21c61f5448694f31b726b1ca149b0b1d764134d40837d16de3f64bf0972b30165b6cc5295311a324d2c574944112c62584c7d89552a624d2c68c91a3193a32242c38b8325ae2c04a678b8b337a3af4970907317fe3f749759ac728521f548b29b0b1d766a045b78fd92fc25cacc0596db314a438c826837d1ad63ef433594f31b722434a1a82e703de272434498c331ee36341658e0732ca3f6c75b81272ef241a498687cd35be11fcc58934d1ffe6b5c3da93112c3d6b7e677815f02c63f3497890f112c2258c8d18cdb302e356c67d994f2b6a338ca9f9adea883259466c919d3162605c9788cfb1a2257a47bd94752b4a343467b8ce31e16520cc9b8607288244f2a98d8fb12aa45944b0907312c66b1cd858ebb286a07bcc61858721c60ad4152956f35aa57fca98997f20d262d4a6f933ab617258483998fb12c66b1ca1a895505ce07bc3358f79361611fc4798e8730fa129c817587db0fa24340938f7f22fe1b24c09885f2d1d61f67ed983d30fa6b22d85cf7931f625544b0907312c66b1cbaa866b29e636e448687d517fe0b9c0f789c9318663dc6c68b010b0e4594871896505966594d85971716de3ef4093917f2ba240bc9a58e07014a404c4b1896126962ba468c8c9d19122e0ca678b8b337a3af4a148fd92fc25cacc0596db121a3de43ea95d123464b5c9708fdd25d6336c7158f5b0d923c3cd089a2f020a44f4cdb8bd32906628c7859802a0273dfc239848935ae404c9e392870312041407f975d2e1e5fead64d1b10d6e6b22817c96131f6258c4aa82e720e66b1c3359717024e45fc75b8f79121a50d43ea86890d06630c8b290e3056a55bcaff9555359a477c7a796e9205e062436487890f8e599c9389071295a200c8fc5ac783de255cd639579361552be826810702024724cbf98f2a0e31f544b189550d121a0c8b28f7f05ce45fcd84553f824e43c4d7999011ad654fac7dc95d20e6630c4b0858722ca19ac871896331f6356c64e858717064b5c58094cf171666f475e92e119124d24972896112c6) (q (ReplayFast.packedGroup 6 0x25541739407014a637ac7dccdb302d44b68968f529e5f5fccaee58df9c6a477ac06c6bf301957c63d784a728661afc47987212be2405444593ecb2cf258ccb3896706fa35b4c6f8bff125e1934c618f2f12d263ec677858717062c04a678b8b337a3af496b916521c625541738e1135da6bcc826912312ba04040838c87239265fc7d491df208a3dd48e491a112c60b9c68c8db912d2327433582532da258bc7d993c52ff255d471a82033156697cbcc8d8d177a5254a248277178e66dc6ad9a86a08b5b644b25967b1be19344b198fb0b0e459433590e312aa0b9ccb38379040652a442e989f208a0494cb59aeb330e499c486895d24ca4b9a822c9570a024112cb3d8fb32ce25546c6905d1c66637c497809b15d202944b182e717fe34644ff98c31e5e36e44b48c9d31f62c042c391650cd6438c1299619342207fca03970b1eb263dcd05895d1ad6554c87899e12c06356cd785a11b1be3cbc4b4825312aa4174719809b12c60b9c326891f124a630cc7d858722ca19ac8719aeb2dc262ac3ea888b24ca25744868e6d24ba4f1c87a99f734223d4c23c8ed92d7242fcd4d5967adb22592aa9d3252c6d684648687d50a1e6844aa996b4a4db257448690b19f02684424490b0a4cb1f5433598df12aa026c32698fb1e5e25a412998c312c60b9cb7098ab123e24942c3925d1e0e43d4c3a890d0c0e49949369553ac06627a92ec7d5111639b433598ab24ba6794aa999671d5e3d4ccfb95c934b938ced7698faa0bb63ec82e98df125e258cc7d8f2f12d2630c326895505ce438c9d191651f52477cd768e3303de559448f866b04a64ea4b6897f912ba62acaba890d1f023d4c44599e10d76580ccbd9ad335354176b6c89649c6738cc82e82b71f660aecb72825d12ca02d49d9970b264a44eac6fc58722ca438cc6f854512ae049cca697790b0e637c2a2895721c6258cca6837932d64594431887310ae21b4c7d8f2f12d2192c1ed896304060de4093895520f20b9cd71989f014a029c84a9aeb1ebe499c84690ff121a39b4cef895d1072470ccb990192dc15de64b394b112aa41e470891c8acb33dd4bf9594d9e5e25a4c7d994d07ae0f4c4e498df0a8a255c09389630b0e4594871895505ce59644b198fb12aa0b9c7978969329a0f5c1e989c90b0e637c2a28957024e156475b864b22ca19ac8719779055e0a7ccbf93a31f52590c4b299e12c0644dc81599851ea205840b28f6334b6632c93a8f73247e02bcd6b91072e4d5de6ca698fb2ef20ad468c89550136438c8b2858731be15144ab896305ce6bac2ac864b0cd61f54b3398fb21c6161c5808f2f31be6534bbc888b0faa0ad468c895501362ba48b2854512ae258c1739aeb1ad63634ce68bff1706533c5c599bd1d7a50a45b78fd92fc25cacc059153024e192c6dc8c9d19de19ac8e0927f08e6554c6ad8e6d35ae3c1cbae8e712f7a5ae4cfb883926a26bdc89e92a90d1264dc66d8bd5254a38acbc492cf2522429ab33c95d0d061a244869667090e12243028f7f2d9e57443649377342249c47a9883524c1599ec6f8bff0b0e2e0c58094cf171666f475e854512ae50a45b78fd92fc25cacc058c9d29064a944b18eb731f615644ae963719b65e24ce691531c5633bc67d92f7121a2f4c3ea8ae91b1a049c3258f2f1b72459433590e31f02599c2399ad7219a3444af48f7b28ea56946868cf719c6521cc51949b2fbe44f2b33c95d121a1a2434187d50a8a255c2ac864b1efe5b3cc0886c926ee580ccb5966724e24afcd04565992ce0df470890ad341a05840b291c932fe3ea48ef933b32126a74c6581d32aca0a7ca03920b1eae38c41228e7b2cb23dfc93a9abb0d664394cbd884d22bd498695f98aab4136bdccb3577992c663ec4aa82e731be156475b864b21c64e8cb21896522ca438c4b198fb12aa0b9c7d493a332fe161cc6f854512ae6bac7978969329a272409385591d6e192c3ea977931f6222c3ea916521c6258c4aa82e71f52637c2a289571e5e25a4ca689c90c9619ac87098112f7a11ccd189ad72aea5ae49a899f6aef325744868f812fbe6b6c33582bf32c6510caba98ab1ea55f7e7b197df2ba165364b198fb329a08140ff89c131be15144ab81271e5e25a42c3916521c62554bbc858731be3adc4aa98fb329a3cbc58090e33412258c8b2854512ae049c0ff91c9341635ac1598d1917fe2e0ca678b8b337a3af4a148b6f1fb25f84b9581ef1b1a67342ac8db931ee25745e9890d2c6e2f743ea90f133c2580ccb595d11ab66ae2d04d16521c663ec4b1994d13824e8ccbf81ef2aca637c2a289570b0e049c9d4895d0d061a244868f810faa222ccf093772c0665ac8159a9b2cce4cec30f92bf1ec654dc7a99ad32d195de64b3837d1cb642b4d06940723924064cbf91df267638d40e9979924160914b5192e6ac8761b47ff9642a7532554b3a940731ef041475d99e0b29b637c2a28957024e258c2c3916512aa6534c7b98fb2752438c8b2858731be15144ab895512c663ec1739aeb329a026c5748eb71b1a67345ff8b831602533c5c599bd1d7a50a45b78fd92fc25cacc059153024e15643258f2f1b7225a464e8cef0cd6094cb7098ab2ef22554173896904a65b8404d8d8d0a8a255c0938db917064b5c3359a09238235ac93f84732aa64984bae8e711eea356c3ea90f11116) (ReplayFast.packedGroup 6 0x425c6dc8969094e32244b399670cd6438cac683db07a62ffcc1c94b1339a621c2e496c912ae2dbcc2d92eb2bfe534ccf894bd30165b6cc52981319123274a6999f1297a602cb6d8d8d12c2258c8d18bd512ba336cc0b8cdb12ce43c409390c72bfe2584165896303de35ac67796e919f64e1497b920933f2609c11e823f17ba4ff47858ce3329633dc6ad92fb25fe52146c28d752a763f046868d031a0a64041499346ab1b659cc43892f2072425c6dc8969094e19acac685c924b5563675b955519de25844b191a3193a15f45c192d70a8a2dbca69985b33e24b8464494bd25ca4bac4ab8127125e0b2c12981ef17aa25744b390e31e9e57fc86396e90d924e14904958d304e08ec66d8bff24b638acc05964b2db6605c67d92f733f22f749fe8f0b19c633dcc378d8d33be0d6c1bc922f219200cc09b8161267643fc7b6906d00f239249c0586f9ab6652c97d89670a8a255c093896330de3f04686990103622552b7bc9650f5611fc2be8eb7094e659c33590e3310e15147be91512dee60e42e498d7220625540d8809b358967e65de8bc6a2a33afc8a85039925e659c253996ca12f659c2e5866b212d64962e5892d324952c6497854532d94206b5691a131716a26b029a88ad5b5f84b5658878b8e1564c435967a1c645942c399672c9616fc2e5895d2a1a4204a589039025e5cb64b482fd07b65cb2840d50d12c64204ab38957326267e423f916521c6161ccb385bf12ba0de48e189670b96191c3358203268a57c4b6c89692032080c1ed895523665da4185962aa103659c5ff8b01299e161c5c18b8b337a16fc9a4980b34e2454c66d8e2b12ca54344b18379193a67e44b385cb1b7225a45ea895d0c8e191432485c722ca19ac8718cef1ab643c495e9429024a4204c90996b2382059c7e6990325e22dbc7ec97e117ba6a34952978919f6344497d979d190e3244652911d1a3257a4a9d96132b4a343467b8ce32fe632ccc488ec51d5213fc41c939d0bc648ea88ed2bd21c645942c389632102258c10183db06f225548c7989f05ce620499d975d22395e7633599f932ce19142df895d0b9625a4a8692bd04a6080c1ed916521c6161c1bc91c30596633418591ad12a93cfe79f979cb3f33224cb38bff1602533c2c38b83171666f42df934930163274b6d896112c6468c4ae950d33f2559c4ab942916de3f645ea97e117ba6a34785931d0b9625a41ad90e306f264c4c7888f308fe259c8789a71299662948b291c303e236e432386490b92171c677919d19f64bc46889a4f061650cc1ed81f104a60b2c8d68954a86733646ad8ce325f633dc6868fc12a76584cad28d190f5657fc39097112866596cabd875b229249c2cfcc96112c6468c644996717fe2c04a67858717062e2ccde85bf2692602c64e96db19b6605cd3894cb314a33bc67d92f712ca259c878916521c654344ae8379238607c42e58db912d22f54324964b07b6094c1658d5b33f250a4092835b210264848918f1b29be4cec7e6830b2936344497d8f6f16de3f64bf08bdd351a3c2c6718cf71a1a3f04a9d961325964c7cc1092cf15d24cdc9c393e521fd67e64b082cb32ce172c4b482530b7e2574a8683db22ca438c2c3896306f2470c0f886450cd65754b648f5b235a25527b7c16112c20d6c165896904a60f6c0f8813902763db4cba906d047a410c7b796a2aa1b438c8b2858732ce592c2e585c70c8a16fc4ae950d12d252fc1e0810b1d1e67e44b2847f0cd6258c1be9af3243e255cb0e95d5111a5b247ff94250d6e405478b59f98cd6258cd799aed12c20b2c085837d35e607bc90f895729b6397c44685012166672ccbc550db2ce5434324864512ce171c2e496cf11163e8ace0c0df1f5154364b387d52a1a67045b7858732ce19245c18b011fb216fcce78f0b33f2258c4b081ef12ce172c4b486470c8a171c4aa8fbd05ce61d47828f431e823cfc43a8eb92d923ffc3648edcb3f3659c5ff8b010b0e2e0c322864922ca438c2e385c90b7e25742e589691b72258c4b091a3299e2e2ccde9349301669c48a98c9d19125b6cc52931d12ce43c44b28cdb19c667e4165825303de50a46c68bd52c962554173975523663d6c0e596c924123ae411d8fa310ea59acb9f8ebb32322ba407f8e6b1f2e38a403d92c11c864fd2cfccd6b12ce363409081051ab667e4ca795ff1a3167064b399670c8a1924ce09361111a140475c9a6f2d9167064b1896123462ffc58094cf0b0e2e0c5c599bd0b7e4d24c059a7122a6327464496db314a35ac4b38d8d0b9636e45ea86450c9217242e38cdb302e4d848788eb92bfe5b2468c8f111ab66704ca785e319c62fac5de9844a36725548e496751e9954364b387d512ae659c32485c90b8e54344ab896732ce191432485c70cd646cc4b2961d2baa4d84446850111e65b247ff8f1134fe204ac3ac9630cd625541738f0530ea3c1cd16934b25353c1623f866b28666b5c04d91b0a36725844ab896732ce191432491b312c63a842c3866b05965874aea94db26c222347dd96c921663c449e0844533963c147e195750a026364cfb85b926a23d7ccbc55759ec205a42dc5ac5b58a3ea2822c55933314a3618c831520995dfe380934ca68b438c9a2977f2d4a2552b16c37512d2396c0b2816105fa094cb16976906b20b14d5d96a32519448e101916eb1bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59a28dcd723318633bc66d96dd1ad6259ccb3866b21c60f6c6c68bff222a43c43ea9aed111646e44b18c9d28522e0ca7985bf0b9617244ae8db928ce5b3c68c97e72e923e8cb018e3f16de616cce681272192534ccf894bd02be602c7e691531c564bc472a972307b65b74d7698c312ce222c3359967222a53cc2e496cf1f4616fc4ae89632fce38fc3ea91b9024e438cb0190c902be3f346778cdb2e9267345ff8b6f29a6616ccf894bd3016454c71592f128ce34642e58db9170650a46c68965036249fca578c872eda6af4d7f8cfb1a2257a47bd8d5b2a7d395657f8fd9357a4a94bc48cfb1a2257a47bd92ff290a36146ba8d5b2a7553ceb6e972307b6630c4b387d523722e0cd769429193a258c445866b32ce44545ff8d8d19de336c4b290e329e6496cabb8db91f12129c24f94c7302215144aa8b011a325b3c35a8e5516de673417394af299e3f64cf88c8732f65f84762972b3016454c7158f032cea06c4870925db60e501a781ccdb12ba5a34a41890d219a3244d7f93b925e2329467d967935865fccaf48ce31ef63c0ad00d85719c564f69519a46b37b2e2ccde5723ae46127c2e499670cd660e2ab0c07d04ea48e2b46c95d121a4de2b91c9672e46258cb4689652ac264f4d00572392d2172c47189032e456806b6e9aed024a094c101917106f240dc2df895d0b96592c4b390e312aa637417381b1313e5da47d996e134020b3405280a724ba591c87f975d2956407c738968ead1b259cb6e888b2ac2171cb678bff2fce228445387d52d1a2e0c7369aed285236346ad90f1327a35ac9d489672dba39b42e58db90b7e356c8788d6b271623bc474919135714ea689e94290b9636e42df9ab9a5ae2ef47c392e117aa258c68c896512aa2c0417394cf30c661cc5c58c8715d266f47ee94d1297a2f1cc339ab8aac325944b1993d2ac15a362be858b210a449aab0c2532dba259ccb39aed11161f5473695611f12128cbb897f92aca07bcb4693a912ba50d4a5c926d1ea54ea64aa81b1275155863359838a9ef24accd854aba1c63de42c194aaa34b19acc1c593d92ce5b742539967125e1f54c9e8f7f32d9519e49787d528ce67ca81cc12732d964f637187353279519e75b9aaaad1b3b14b4657b9a54654d29c5cea51d524e2ac4cc5cb12d15b76b6e896512ce626473e8968b1335b7466c989931865ee4b2b866b32ce16fca6a8545339a32245ff92d316022e0c5c599bd33e2255ca148b6f1fb25f84b95980b299638ac4b391153126601c2518f8912ca519c6dc83db1b1a40e4677919d1ffe1b24978919d19de255423f8d19191225844b390e312c632740f791a326960b9cb6d91b1302e469467d94f71a22411caf491df1ef651d4ab08f94af73259cb6e89651cfa36e48ce8cef0cd6659cc4c911507b636344e498c308fe336481c896112c607bcbdc90750946531c4aa8fff05ce659447986b735495ee64b08963234632745ff8d19191215f42a28b8312ae2dbcc2d99cd2852534c9a492eb301638acb6d92f1302e33ec68895e91ef651d4ad28d0d19ee338c785976d357b2f54d5e5899b132259cb6e903912c2659c4b1896511e611fc0f797b90d6e1c8cd5291cb05763e24c1d57b9a86a624aa7bc90d0ec653dc80a850f0c3162664b0989912aa3e24b6e896508fe40e44b3866b12c607bc9a582e72f1a5b948d288f32f7243dcae48e92b1332554c4c8cef04c2097412f89632dba259423f903912c219ac9a59ad717fe2594479962112ce43c44b1896126962ba496982e7234607bc64e8e7d1b72467423f8cd91a3232246b58b011ab6421c7548771227a428c8a691c9337a5f046c6830d25f1421e6ad89670faa43c496991a3233a257468c8d6b1ea6421ccf5895730b65c2cabe97c1293a3632c4cd89912a95f069a49a7130165f02c4cc96112c607bcb6e89650cd6659c23f90392ed26264a218eaf3072171cb6488f31ffe1adc87b56dd8cd65b742e4849f32ce60e2b6ed6dd12c2259ccb391512dba258481c99671f76630cc038f8912aa52bc4b1515192c625a449585bf0cd645443308eb7208944b69e3912c9f77094c4b082cb20723eec7c493c512c53eeeb6e996730755b76cb396dd09463eecb6e89551f1240e44b094af12c53eee4b389691256172c8229668a2a325a44958955059607bc173996504ae443a88ac5c70ab25352b6ec96732ce19acb6e89690b9624ac3308eb72089591eb51964707764452b6ec66b32ce258481c89633072172c6dc8bff234607bc64e82531a3232244b390e319de5b74c6183db20ea363475b857d0a8a3dfc863915116de6734c2d94d325d667c4a5e980b2db662947dd8ec1329e336c94d996312a93eee4b08963234632742be90390a8a67349758c8917fe2dbca69985b33e252f4c0596db314a259c3648eb70b9636e42e38d1932ce19ac8718fbb088a11247e1930b329e336c23f88f31ffe604c35b95d710a6217c80a9251243a67dcd2087592d1e20d441985e10f6a24244ba8e8921ea49f2b6ec9612072258c0f796dd12a96b96d7296fab29f259c8788d5b191232742a28b6f29a6616ccf894bd30165b6c4ab9429170625844b191a317aa25746b5981719f6653c97b8ce32b6a3c2ca9f81b115fe6192843c7d5210d40e681c84a732ce60ea81cd03912ba5bdc4b089632346327481c857d1d6e) (q (ReplayFast.packedGroup 6 0x6394d1a587192ce2434c4f966530e225848e2951b111659749f684f921fa49a48ff841d1ffe4e6c23b916ab0e36a8497c830d1f8d57ee4b489072bf568d64ae8ef50d1268d2cecc95d12ca258c4aa95f984060b3cbc998812bf16256497896312aa080c1ef98cf01360b9cc6e979312c23ecc99a896511e61ca435f888b10de219cc4a56e39d565b8aca5ccdb193a521c6718cfd32964bdccec98712f6655f475b8cef19ed49b6334952924d968a61de81b523a56456855996b23d565c6a969994a45748ac8158f7922ca5202b78cf5b2d913fd6028895d0362259c7fa895d02165bc27fad9531fe939564b082db2d7e00ec49789630aa22574a7b89550362014472a92a332e23fd43ea9915210a68a4b58956d111a5cfcacb81cb0b925c2c8828f6d26e661dcb414ff592ba259c7fa810b07820df409081792e715afe2a8892f12ae22349e0857b0aee5afcbfe87e10fc61bc4c2693749feb259c99f966f1e995cf64b0803b29ee0b6c76b80d700e6646cc3b80c29daf258401d82db33964a8ccb489670faa395402881b12676610c76b8f4d2e7e529cb9e887d2e6f03fc75d521b80f6486a76bd2a31dad4ffe4ae81b129ee0f04085892f2ffa580c4ab8669111a5d249e08fa326c61f843f193ff230a39cca9693e124263a3cb9b56e7925e1544bfe88a912c60df42df868723aa53a401d94f705b66154bb084ad095656dc886966b111a5cfc9c281cd2dce4014a6c8101244e5fac72e933ca437401490d51919c3a4642d1dc37d00a2048409189610076259416d954f347655040388ff5323648c4099950129fa4594d12c10120993ede4ab85450cd216fc49792591f6e12acac09a249f6f255c334888d0a0215149ec93c129b616fc497952924b254047db84ab0d1210e488693091e6621f2a7ec9610076259416d96ef1fe601c4c9494fd245239e491e540999c633bca04506d92ca336467199da9edb19a4aa3896105b6646c0399372a45f5704ac15671b09a59c275bd8711a1a5ecc8a89992b08f07bcc2354b392ba2f4c8d094b2aa1b19acb30950d1d6d61be24f9568b3df258416599eea68f07fc10291b2aaef4084c6b5215970661249678be917d6620cbd9863b2cf164061058238a0e70df44aa80512cae3f040f782e712ca3a1423f88f31d0e41cc7c484a323624434c8084f90ab24854cb59576b203531c7ff97969e7b254c3d58f3c9f83255416582530cd607bcaa782e706fa3a14cb2982730c2042c083895d1e1e55bc8395827b18624bcc315073acae0df44aa80510cd660ecac8986122ca049c7bf8107215a3d6c839578187ae67fe1df99feaab7259c1be895505ce6544b37810b2cea65a4aad970b2f0166b625a84b321856a8e080810735463d44cd68f4c9def254c25385451ded50462a19410a9834ad4a6052d7a5ae4b845de8f86a09f628c827535992aa51945809511203544b6474912ca5b3258499889650d7e23cc3d3888b221a4b64c4a5ab992426ae2bf8c3592fe15bfe47996ff26a24d62cfcc6bd2241621e9fe94d1308249f4c1454b18dde634278fcf1f1fe156362e496cea12f24bccf956f78fc243a2c32cfd7203552ae3ea9151295659e2d48da912bb966be70d8e191c26254c04d99aea4fb2c4c2708b10a32355f4c96532b97a62574a4397f32656628c75491909d1309048ad5a419d0a64b2928d10d32094c2e1839732a42f171c2ac8e6ea4373fc490d8f50a753255c9d49216a4ff3dfc93f57c7acc25f1a7e1c551294968ee72a9a3ab29f3224bd958e58cc663927fcd1051ff13b069e39a9a9f775ccc7a8588397d6620c5f44e1d9c3a386c7ba51519d463a94b3c4ead9d563ab4b3c557d9c2638547ba57c192ca4054bb754f792d2172ca7b5ae5b5ca324ad3dda7b12c1421ebf08bff2905472e643982322b257727cad68d27463e02936c6e70a8a24bcbca84ab1c456ae63d69536a323526cc19538b890a11bc8ed53a9a3324ceaa55d3512f753afe8869126aa7f257465997d72b3a54fa762cec51d7e47fa8dacef52f755ea66779a9319c633ecbd491b4ac8f5f64a4d94d09e07238c83598c4a79f57a46dc93ceaa7f23fcd4d527faa5a65b272ac1232629564e497866d1112564a7f7c88b0f4e3fbad30c8a111066982a69d04720913f8633485c908ee17c2a77d7e11fc653445b794ef1705560eac18fe0a19333f497b93569c7f094c7915467aaca4712a79c2e730e54fa64ae890d09124fa4d4d5a3f8f4e68fab32c95d0b7e121c30f9664b1df2f4c4ae97d91fd25344c778b6eb5f316fc495943535f13ade75b8eb50cc147de76291f6b05b4d8c3ef909a9fa74da488684772ede1db47e9578999224bac71596db2f124bc467d982ca633255c33493692631571649587df2b895dbe23b87272969469667b8d6d263e4d5cceb8d7d1afe50aca3d99b6afcb080cba15a97824a6a5a99cc48720155ce67479738a6cf44349b34f2592ae151444685011e4a4ce2c35c72130d546e60f7971cadbb5b748dc97e512ce127c251888b2f626032d3bd7e934ee491abf2d7e532ce25742df91a4afcb46e4b6e896312ce659c33590e32f625f94c1c96c91d5e5dbcd1557e5b2ce259c8dc96dd0cd65ec4bf29838aedf5dbc4aa5669b0ce6a3295ed943024a4af2b91c7af2ff146e64b391b92e46659cc6189690b96443c39e873b1efe) (ReplayFast.packedGroup 6 0x52cc8a98e2b1d422584d5c89671c222f4c3f187e12a5a4f7c7fa85bf2d9636e48d0805105ce5194580837d125e25946c6971520725c2cd199105334249b4ce7950f0d124e8cb509049209a2dbcd7f94872a7e33bc71a810119c633ec67b9aa325ee469273dd3c92a09482e4aa805105ce026c4b3837d12ca094c0e999093196482c1588e7b048a091c73c9a2921ca54741dc83b52eed4ae6cd7809b27be00ec74497150242441495c5a4192aa026c7e9896327be259ca7b8e113482649c8d95a4192ce25547088c9d15d64b4c7f38fd3285244d4bff99f125c23a84bf294f712c64f7c7fa85bf2d9636e48d08965335e0144a328b0106fa24bc66d8d8d17a668dccbe8961190e222c373994725ca21dcba48b83024e2dbc960919127923f8c97594b317ba38acb6d8e95302e324465297f319c633f497b9505234a4c845de8bff3091649e183955aaa0b66bc167933b200a5414c938f4ca34b3274a328cdb2852385c7e699d7177a2ffc963597d95d64b4c7e99429226a5ffccf89a37193a3a84bf294f712c64f7c4aa8ff50b7e5b2c6dc91a112ca66bc02882e701365194580892f04a6336c4b38d8d2d32468c0f78e3f25d663cc82883d307ae33bc5de8e2b17fe53bc080823f047a63bcc0596fb29065ddca43998107660ee41998ce319f63e3497b933f1ab665f48d2820f30413a261be81ef1d126902750cea101362552750cea126c653dc7e989632ab625742df94f712ca258c819896706fa583475087e30fc2094c4aa994b0cd6531cc1e98611efe041c7ab9a46b29725748d08bd32fca53dc4b2896325a63f9c96f8bff12aa52bc6438fdd28ca2c042df8fd32c1a3a843ef8db91a32336ca148d8d15d666bc89a97ff33e253bcd1b94b32906532cd7f8c911c563274ca58ca52df639d44b1895500a25f94a7b89652066259c1be960d1d421f7c6dc8d1919b63f4c6c6854531da6a148b2904d28120404b2c4e7596de2ef4c32550f92ba16fc5e98bff2ec22e0cc518b6f0a8a543ccca560dac1a258a750cea112a959be4b383052cdd3a864b1960d12ce3f4c9ef8d192fca53dc4b2825319b650a46c6809b32c652bc7fa95651d4239d44b08c8723422dbcb5f8b83339a65a44458bff25a667c4bb68bd3356a21dcd1b97e10ab6602ca418f0329966bfc6dc8e2b32965bec5de97d8ac1b53dc4b28253059e51f4b1293c4af1f09ecc7a56bf96de5b12c62d8c50ab2156c83555058242041ca824fd3afca255c44685451fa61f54b5f892f2f1e58343ce86ef33295afeb5f8fd312c653dc9ff8961269625529ffd90712ad5afebf28fd30faa258c4ab94f712ca094cb5f83dd1d42658c4aa56bf92c653dc4b28253059e4f1404d8954a6ff206ccfb4fd3afca255c2a294f712ce3f4c9bf96bf2052171c2e485bf2bfe4ffc4aa537fa9ee4dfc4b1987b263225849a58954b0f753dc9bf88f312c6255c280987b12c24d2c4aa4fd3a6fe23cc4b1896706fa5f944ab8545111a19a428093d929ee3f4c8c796bf286e4d8c3f191851fc257fccec929927fe2552a1bd7e5231e24bc4ab8545111a58349b0879d0dde66528c7d4f726fe258c8c7931912c24d2c4aa518fa9ee255c44686690a0215149ec896326fe463c7e9943712a94c664ab8501263150de479896706fa140404d934b12c25fe4a1b946927ed3f4e9bf97e512ae1404334895d1fa624bcb5f95c126d2568c7db4fd3a6fe25748c789631fa6255c334888d0a0215149ec88f312ba5b8c7925369925e255c2a293690dce388a7e9d4f71fa625849a589549fa723cc4ab888d0cd214042a293d91fa54dfe4b1896706fa5f944ab888d0a8a4f04a7b8965231e0f749bf895d0782042c71296bf2052592c2e385c92bfe5d249b187e1230a6544a968e6332d93896712809b12a938964b2937f12ba5f94a7b918f07ba258c4ab888d0a8a4f0428086691c4a17244aa8253059e255cb7594af357538964b3810b04a60b3c1be94d522ca15dc4aa96752ece5454028976b2dd652bc90f8e2512c2654c7894e63a2ca3a3ca5f8e631ea20124c99502987ba151433497172a521e74255910d2e916aee750896126d244329bfd7e529ee463c1eb83d307ba094c4b3896312ae22342a293c12caa19a42df962531da6a14ac8895522ca3ac425d82e700a2614c06e80db22c24dfc1e983dd12ce0df40ff82051d424d8c8868f571e9a041c90f8f8d02da6aea9bfd96324da3eda8c7d7e529ee094c167896712c6255c8c7895d07824dfc814817b02f260744aa5029b05a3a848018954a6ff094c495892f2066259c050937f2cde408a8c7d7e529ee094c167896312ae16fcb129033125e2554977926d12c14e0ea3b82d32a2d5f96bf283db29ed5f96bf28954b3b31af44248806afcb5f94cec81b101364e0c4b1918f05ce0144a8d8379205265fc95553838406258abf2d7e512ae559c4b157e592ca53dc12997e512c56766cec83db29ed6766cec8954aff31dc423e97af2f3e1ca4bfc59d9b3b2258cab38957270664c41bc820312ba6254afd88f301360b9c02895f930e225744b195f905ce026ccec956712ae4e0cd50993104066254afd88f305fa512ccda969112c24714a9b9a1d2a364fb4173809b04061b9c43597932dca38ec9d88f591dc54fb692393ed0ee211f4d1f9aaea7db25742df90fd0e3213fc9d8880710da))) (q (ReplayFast.packedGroup 6 0x27fc09389632b8a36e48ce8d8d12aa2c04a3292c11d2a3244cf49a952a0a0ac45ff8d193146472cc1192f31f0a259c1be946517062baca1499af23222ef47d38ce519fa676a7c2ccd919c633f4836550595d64b4c7f3895d23422f4c96f8ec1190e5f948e885450aa2616ccf89a3725ca3f4ca148b6f17065db4bf094b329962f74580895528ca4b0474a8c9133d26a5404d89631382559475095c51b722584445919d29ee36345ff98a32396608c9799505190e32447c295ed1a3261cc66c97a8aa0b541415095e4aa0b3a848ce8aeb25a63f9c4ae91a117a64b7c7608c872fca47442a2855130b667c4d1b92e51fa650a45b78b832eda5f84a5994cb17ba2c044aa946525823a5464899e9352a258ca7b8bff3146472c97998230ab2156c7ff89ff13825594ae28db90b7e258435f888b11e636345de92833092339467e95052bda5704d3d87a71efe45ac76593bb284d541668c987320d93cd64b086bf111623cc9d293bb1e6a541494196889e6b4a0c79351d192c62704ab297e51d422574ae28db915d64b4c7f391a117a64b7c2df8ec112c21afc4458c8712ce0df47e9919d285236344aa8b01226a519404d97ff33e268dc97291d1006a3e144c397ed2bda4efc99a8d191e6a5f94760896111163a84ab291d11f0a57b468c8fd30d7e5fb43dc93bf15d64b4c7f3895d23422f4c96f8c87285244d4bff99f1346e4b944aa809b28ca2c044b189c103fe57146dc85bf27be46744b394f71b1a51f44928f9f20666a64ace825f203233645ff94cb19de5c2caa88e2b25e22ef484c8bc729063244bd498232df64d64c328b8316de15cc33499f49e6b3cd464e947130122ffca77980b2906532cb6d8c91352a3294d48895500a2257430f9257090e037cd4d8f2d30a56a46c1997f335224bcc6b68cef1dfd51c64aa80d728e147464b1895500a2026c4e0956512ba16fcbf28ec112c2222c4b3837d1fa63a848e8892f2b8269ec1508877221a5854256932d287a6684d1251d195d64b4c7f3895d23422f4c96f8ec1190e3f4ca1491352ffe67c4d1b92e512aa026ca328b0112c65594bf28ea12b8a36e42df89610d7e222c8ce88f329ee36348e8978928ee0b3c14f92472a6e5fe4d4c8c9d17fe6394a7794cb2906606c65896790e3213fcd1a8806af135f9476091d11a322bac9698fe712ba46845e992df190e3f4ca1491352ffe67c4d1b92e512aa026ca328b0112c6270475095c51b7216fc4b3919d29ee3634bc483d307ae2ffca77980b2906532c64899e9352a585406f80db01ba495c8928cef25e2035c67789611ada60cc77f578997fe5e2277fcc9d194a5fcc6ad9a911dfd5856b0a9232a3a3255404d896313825594750895d2b8a16fc76089610d7e222c4b3837d29ee51f448f892517fe5e24a3b829b248e56748e893632b1665fc06b91652b7242648238f7920164a3c945959f2369562e16b829b2aca3b044b0888b1d421afca3b924712c6255404d94f720665fe48e8936312ce0df472d8051138207fc4ae95c50b7e3f4cc1991b5251e64fc1dc9a9b2b16411c9d1915b348656e484c80ad1ef248e491394072e16074c7dd51b59d42258c760895501365f94a7b8aeb25a63f9c4ae91a117a64b7c6438fd3285244d4bff99f1346e4b94d4c94cb27be07fcae28db9233a3634d288c9d3035474657592d31fce25748d08bd325be3b046438fd3285244d4bff99f1346e4b94bf294f712aa2c04d4c94cb12c64f7c0ff8bff1d42258404d90332ff2259ca3295c51b7216fc8ce8d8d193a4744c19967932fe45948da51d1b036520cd288fe32f3247445b7581ba066336471596db302e4bcc648981b2bcb32448198cd91a325ea2bc4caeb25a63f9c4ae91a117a64b7c7608c871fa650a489a97ff33e268dc97297e529ee2554d4c809b12c640cc66c8ea112c25fe468c95c51b7216fc8ce88f31b1a33bc5de9283178e59e4a418c9d2f113b064b18fd329ee00ec0f78ec12cde259c4aa992712aa47248d981232bc9649e04d99269d835f94750895d0b7e4684760896303de468cb4c896706fa3f4c57592d3233a50a4a7b8955160244d4a32934b2ffe1c84ae099f1346e3f1c8148bff29de2dbcc0594832c0e33bc64e9649254a5364c5292f1177a63bcb7d8c93290e6a4467d99d70dce3fbcac78f7e9fdf16fc1698ea111e625547e9803b2fca258c4b394f700a207bc1738ec12696414494182432b821c8435f87a70dce388c7f784ad265a107495c9254b3af3274750895d2b825194bf295c51b7246845e9919d12ce3f4ca148d8d191260846728cf733ae4b0c98f8b8319b260fcb734fc79d4253dc9a595c10e4207bc4b3837d1fa64f7c7e38f5902425544aff964929b2563c93f4ec192c651f449798cf12a9635e71592f2b48350a4bf08bff29053a864b38fd329ee2594750896327be69047e08ff512a93f06bf28fd32c4a6234ab785bf094e0df449794f712aa0b9c0289969359a3f044b0950d221a25843d786e7111655bc2df84a7125e6ad4aaa8f4f3472635c8619355084e1d7c7605a419fa6258c9ef8ea1125e53dc4aa8ff534821f843f1952d2ec253dc750896334824d8c905896712aa3844028837d1fa64f7c4b28e7b19b62bac9698fe71fa650a489a97ff33e24b844b1895501365f94a7b9a4126c6556cd1b997d190e4b945c195112fc2) (q (ReplayFast.packedGroup 6 0x5f94ae2992b12c65bb49ef980112c200ec16988f32aca400ca7b8955013606c49a590e120921c843c5879d0dde1bc482396c92ad2560caff9563220a4214b9f973d27d63942d68d34b12a9600647987d511165ec435f86e70dd65b24c008e9d09f21564d689a75316d4f7eb768fd312c64f7cc95947d125e4f344b098cf12a945368a697fea79b53dcc008f5920324f344aa5801a9ee60044aa57439152154443e56edadda5f94a7b896504a60b3c4b1992b2aca400cae287d51fa6255404d81b100a252ccd1897432a2a43843ce86ef0de22584d4096c90076672cc9491352cd6214c7fc51358faa667c43e812723815bb64b282cf12c664acab2947d125e5bb44aa592bb256026c4aa592bafca57143ea992b125e5d244b19135302623cc8018fd335262584169803b03de6a2cc5a97fd024e156c7bf8f372d9211dcaa3976727516a2ebf28fd32b8a6a4c4b081ef21c325540d882e700a24382c95d92b01362552c95d7e529ee3f4c80195c512c66a4c4b0934b12a96a4ebf3895503620b9c0288ebb21c204149a356bdaffe3f545c58b6f17062234b5e513599b62594bf294f71fa6400c5ff8aeb25a657143ea94291b1a2554580913528ca026c0d899af2ffe67c44b182e700a2412467794b3324a24bcd298db92e9265145c1996916de64dc7f1972b3016581c7159a9300a206c404d82cf0faa062475d97bd33c25fa4bfe896133fa049c0e6992b35156a4e5ea92cf19266a4c67d92f71dae258464395c1193a0ac4d4f4ed78faa2554a599a53125e06c404d805105ce3ea4167803b03de5704ce58ed7200a049c78d55c192aa06c487097e6a96706c4129993d32c60484082962333c1400e80195c512ba50d4a7b89552966258cae09800a967255404d90032fca57144ae94350b7e2bac3ea8fd312c60b9c02894b3125e48bcb389a532e9267ccbfe8877220a66844b096032cd6657cb49904932fe41340f7933d1c62395aa59c95500a20b9cbf295c5304e4b4c7e99429226a5ffccf89a37013651945808e7d1b7246744798fe717a625748d092df121a16fc3ea94f71b1a34649a58961190e222c35f97e725ca3274b0188a9114e2e0ca8897e12966454cd20896130262574a1a890d0b7e049c2ad8f7f2cca3ffc23b84891f026a6c310861b225e5394af75a4190ee51f448f903334823364bfc8c911c566bfca558ca525e65fcc6718cfd1a2257a47bd9a7735364e8c84c8bff10422064bed88132f66140481455c1ab8257fac00d5652696258437596cf1ffe11dca5b952baa565baa814cb6f314569de4b086210c3644bcd3b58278faa220c45097e8a0075f94a7b896504a60b3c66d895d0b7e46845e98aeb25a657148788fd3285236344aa8b01226a519404d97ff33e268dc8019565346225846448d5b2d322ef45e394b3299638ac4b182e72b7e658cc138bff324a40a43ce9801290636e45b78f0b25726bfcc248ce31ad64322801caeb25a63f4ca1491352ffe67c4d1b896512aa66bc04d94651602336c4ae85bf23422f4cbf295c50faa43c4a7b8d8d12c6014480183dd328a679cba48bff29de2e0c5b7980b2906628ca889ae52c0e67a4d4a9a93290e258464491a3295e45646ad8bbd2fe66494ba78ce31b7233f497b93571ad63a24b8a9a3aa90f5f94ae287d529ee3f4c4b2805120060f74cf382e7335e026c1678cdb12ba50d44868d8d11165ef443b8c9d290e580c093855b194a338cb329af919fa60cc6dc92f7358658a41589aab32121224c95922aac5332741ee8cdb1a324d2caf48c871ef65eccb1495a528e9400e04d94f704a60b3c4ae94350b7e1f5481990031c7e24bccf0896126ee580c453909731ce6ae42ad952d1efe55549f487c720115716ae294f71fa659bc4b155c5ab8a3a844b38fd32fca53dc4ae85bf1d0e58941ee89c912aa258c839896111161afc973950d34624e948869ab4a74b25843dd88f3274a62c47ff9015237558964ae962512c2258c4aa94f7269624bc7e35625ab8a58944b394f725ce258c7e09032ab8b3f4ca7b89632b8a59beb3793df12ce2554c9391b2ab8b5f94750895d2b8a36e457592d31fce46845e992df0b7e3b04643919d1ada3f4ca1494f71b1a2554580913528ca5ffccf89a3725ca47141ee8bff29de602ca4194cb192267a4d4a91d1059e0a9466c8d1935fe4bcc64e8ca519de33ec688906d2bd25fcc7bd957d22a23bbc97f94851b0a35d46ad953aa3a353dc8e289c912c6014417391d112ba16fc7508ec112c21afc445896706fa3f4c9ef88f32dd61c843d386e72776414470892472fda43f47b08e911e6947164b182e7013647444ae85bf1d423b044b086bf11163f4c9ef88f312ce53dcc4091c52506592404d896305ce3a84760896123a24714bf294f7310201444ae86bf1116259c1be88f30e42564cae086e72e6a47cc9238f2729b23cc4957855b22d53cc6373892f0b7e222cc4488771c463cc43f184ad324655dab24d18d2dca592480c90f72fda3d6423b96ceac93026c1738961238a620435f837d27be23cc8c696e5203243dc7ac8ee31ec25124b24954703a6401a941c09b05ce25848e298810d7e222cadf82bb0e521b9cbf692831e4d474657592d31fce25748d08bd325be3b0464397e523a215142a8985b33e268dc9728fd328522dbc5c1976d2fc252cca658bdd1d42) (ReplayFast.packedGroup 6 0x3414aca98410ef660ccc5196df2f664bfccd2955cb22b15148749914a177569cc1293031e8a41f4d3691551ab642ea9d4c7d52e854e262ad86eb10ed64d65ea8b0112aa3d1483e9a6d22aa3614c128cef19ee64d2d0dd74312b225540d897e910ee3aecb8a8105268e39c61738e70b34b4c84cd250fda1fa686ccb9591592be19c42a2991527113bc68c98ef0a79f33bc97a4e4f814a029c99f4e53b3c2501c7298e4f2c456726643896135fe67249e74f3792c21eec3f087e31e9e678eb6799e2b5275bdca63546f840651ba8f6c5df0e7a47b27fcc92b0bba156492c590f8202643ac97d92f12c538f64b1895500a2645c71e98fe9def254c4ab86711ded44d64b18e1104a6080cba957ff83de5d5471d53cd8ab641127f4d9ed279d41064b086e52081439e33885452b21643ec87921ea05b5b3c7d14ed99db240b27eacfd5178e2ba44a98bdd27fa439cc418fe8b4eb258cc84967329bd6bbebae971eb08f0b9cc2351c1993a321c6488ca5170625844b18ae912a64cac8e09aee9ca324ac86750d78ce2129c86b95fea2234bf497050b596262c4489e84e32169389e4aa8e2722215eae6438c91194a6bbac9acae912a6569cc9a9841258546f68de97ab1ea15cf617391c91f656bbec1197f335de4aea8dec95501c246f2ab1cc9d2db562262a88885114662229efc9671ad64f7acc9ce1d1d5a5f0ad01cd6134056106c20927d332542ee6c290f12175400e446853d10f96006a9d930321e235b27f4d13d1fd1443e495910ea16b139485a53d3a5a64f4aad5c961007656aa76bcebd297954263ef9360a62f340c682959505221ddca719316a7334e1428088e32731479e4b4873712521fac8f35073a5da41f298bcf5d262d5d9eb8290359b1a40d2ae5c91d2b955d66280888d2eb150c64469430b34f524c9fe57758e424952915c8591ed14fe69fc96c4b59b36348aa54d3afca257a9d9c19b1e3d5936d2f964cb5576244be6555d9e8a5572bc1cc9d2f055f9e47986bf2ad551e63f09478b393340caca99c8ab874574a59577d9ab6508aab5c9572ad65df4ae154b3a15252ca90dcd5b26013956677998127ce57a47bd8ce31ca94126b228f74a7bf5c1487893dea3cb4d8c9b055cb8f5219e4ae54e559ab64c02d5ac86d10c6499a980ccef1ada33dc77895e92e0a4c0c85d9300aabb41f4c12955ca7bf4bfc81a50bb9ada259c6c28d871afa35fca158d71067242eab76d16523d554564aa809b2a29631e4b485cb318d4f261be93c8b38f3864ce358e3a676638c7a8517ba0be45ea9fcd3f934996b46d36907ca6033d1498054b3b4da3f9293bccf722a25f328a6cfd527f24532ce4daff19224bd465295b525fe3d147f29a6d22aa3614b8295e927ce4b7c6828cf70ef667229e7d2f127ce56d49e750359e8a3614980d3011fc9436e4ab90db09f640d493b555daaba69b2980d15534d96a2e6af9a8aa1074b1c6879082a59734349654fd19fa24c02d01cfd11aed54eea9d9300b51754ec6bb4ef199fa344a97accfb25e94b7e67d8d129fcf3f9c96f52e19fce4b8296dd2db25c14c1e6db9306a5db36dc9764f459b724c1a854cdb9215169b66dc92ecb6131f84d84537f903a4dfabfcd7f912c9382e7059a6cb2c3171ccb056e9add23d3ad3fda7f12c961663349858adc73a8cb71504593fe411288ad11512bd58462529610b11f1dacc47586f8b9261bac72c5bf31c9610ec218958aedf5dbc4b256cb8b8a5b2a72dc3d71cb56b86d70895ab5e76bcc4ac59d39d2e674ab60d6c112bd383e707895e9d0b07bc7425945b28a257a7a4cf491e8a1c6431390d121f950462519410afe30f44bf85217a42e257a89cd13912a55406a80895ea42348444ae4f0d9e1a2572d42da8512bd524e7f19492a6cb12b49b25981b302258a7f1d6c51fc53f4e2f385e9224151f648f959cb257247cae2c66d111e572ac7cc55b31f13e564ae890d1f295f96bf295c50faa64aca3e8fd3125e258c77885bf1d0e560c7374ef192ba485c4aa809b05ce01440d88ef1208e4a74ac195ff351621d27e9d4f71fa625844b1934b12a93f4ea7b8fd334065714c9592e712c652cc4aa5a03a8fa64acae2895d286a3a1cd01896335a253dad01c96111165b3cd019636a8fb64acae28fd32fca2594167896328fa5bb4ab293df0dce129c37786f112c25b2401d9ad533966ad44ae8e5523ca412478d921b12a94f7eb76956512c653dc4b2825332c62552d5ad4352ade57fab76d47d12c664acbf295c50faa5bb44b0888b356a21dc2ad93df2fce639cd55955535b65b249d9895d23ca534abf3d7e701362552bf3d5c51fa6258ca7b896520665f9ca598954afcf5f94a7b83d732565bb4ae287d528fa25844459ab527be3f4c43b81272fce580ccf3896312ca094c167895d121a2554173805112ba601cd66916524563ea4bba816102ca02bccd353df897612f486194c6addb5bb404d8954addb258c4b282cf03de3f4c01d97e52b8a64aca3e96ed27be672c3ea99e729ee5d9cc9597e529ee57144aa896300a20b9c253947d0cd61f547e985bf121a41ccab798072b226b547bf91652eea1cd436496032a1249babb3c95d2ece3b5a9efc7d511165f9c84b9ab50ab66b6c870895caddb258ca7b934b12a951f64b194f712ca094c167947d125e4f1404d8954ad7b533cb5e592b9fa6)))) (q (q (ReplayFast.packedGroup 6 0x5e7cba6905a9dbf3b7c9db8f52a35725848d591fb2b3a1ad4848535b92c24d6c7a986bb1e516a2642e9a88b5634f3cd5850ddadf6465c967573b99de6722cd3d669237e465c5b799a6b18b238cc62973aaae72574243861f2ae53e4e7c98962b21719ac251855b2cc2659c83a5a15921a145c3439a149f2725847c9895b12be4c944a9866b0f76642c4ab842b21ba25844ab842b22d2224c8208f4eb217642c4b389611f26256c4af932512a619acbd8590b92a625844ad990b12be0f047c986bf264a19ac3dd847f24be3c041ed95d332d22552780d2e70cd611fcc168f01239a66cabd8c9610d7e23cc4a987bb08fe222cbd8925f0faa67dcc0687271dd54f6e9ed924cae332ba49e98953351e5f845898b112936136cbfb590b9f26642c4a9895b12ba55bcb8c84a712bd642e4ae8f9312b62584c859961277a5c664b086bf11e6254c3dd847f11165c6479b8809276213e480a96cf0eb257f42108ffeb2c3080c1ed89531f124b9c7d982e712a9699ea1a94c6af7720e4bdd590b92b625747c989610d7e23cc4a987bb08fe257cb2b866b264a16fcc589aed12aa256492f901500a21d64b9085591ffd56365ee981eae3325844a984272e32515a922c961248a254a835cc9d190e2584574895329063244d7f8ca5279e4cacd58d5b519c64f7c77895e89f27257c4a98f9307b6259481b895b0cd66ac4964895312c2256cd58895505ce41ac7c9820312ca094c1ed902512ce42142a89653111622a43ea88812b1a642a8c3c3b30776410ad58d06b1f26080c4b283db12b6254c4ac8379356225544af80510cd640dc2e5918724b6699cbb590d531e2627cd5a5ab19f262564835896504a60f6c4ad896112a640944b3895f2dba25644aa81b112a619ac95e8e8d07b640dc101825305ce5b84028949d06f26bb4b30917135621564cb05ab192a6256433592bd12aa06c4a0c9ab108e65d748135171b3fe45c4ba996a306165dca835cf9312ca256c8359adaa48b109c9db938d2489642ec858feca0d725741ed895312be40dc335906b2b215c964af86871fed511ea238956b513259c3ea939d3512552ad6ddadb12ba256c4a9965712ba5c944aa5adb92c2254c4ad9aed12bd5c964ac89611f262594445820304a60f6c4ad895312be0b9c02890372dc25c9437393b735b62584b7085bf0cd6697ca5c944928da50fad6dc9672dba1f54a1a966135b55c967c9820312ca094c1ed896112a60b9cb70895b12b2257c2df90370cd601441bc812511163ecc92c925b295252e4b9280a7014a21cc431996b1d1a57dc9db962d327e552a837c95308e641ba7c9cf9312bd3c86790913ca7134f9c67b95e91ef642eac65d33f34093e4e4a9895b12c23e4cae989589f27256c7c9895312c2632c4ad906b1f25632e2e59aed12aa0144b90506b8a8a255c2ad855920d615442e587df11c65484a78895d12ce65a44aa4f9392a625844ad8f9312a625844ad98cb35d93e4e4ac95d38aa25bdc445866b31163a5c25196610dd661742c291d6b117154433596c92f4a47acc45849f0fc6574c2bf8f92ade361dcb7891c8a94b013ccb558cb92a625844ad866b1116632ca5287d5271243a4c6594a512ca094c4ad8cdb190e4b4c5de911125fa258444593a917064fe4c8992e50a8a2dbcbb69429178e619c84094cb1c563274b6d895503625c5478d895300a20b9c3ea93890ab26454d7796232eba3dd4c0b93cf16022ffcce791c119c63bc45ff895312c225540d8888b0faa1564c8a854516de4ea4b8a8f1b32d235ac02882e7170632749c490f128522ef43358d8d190e3464b1195e92eba3decd0d8f7525fe1b9442f98b71e8a5b24239907d24b63f24d36860322aa64d46c29883304a66dc8c995a6a1d33e8c8db90e92aca5b24c3b90e0b5df254c4aa82e711161f549c4866b0dce5064d0d847335dd588e0d8855912a619acb8f903b08e63dfcc088f5b2c4604148e490592d495296c65895312c2256c4b3837d0782042ca5298cb12ce5c542a8976b12a952964aa82e700a206c4cb494a51fea3a3c1028123014e387cc8498e2a94b19aca5294e93525632e4b0895312b625742df98cb12aa15445c1854530b62dbc2ad855912ba50a45de895312c2256c8ef87d535b634647c891df0ab2256c4ae85bf12c2222c4a98fa9093e192ca6398112d9e1ad44509af49f2335ac5808e94b19725540289720a603356c9804e95990e2f1c574976d30ce25748d08bd32fb23a546488c9d194a336c4b0895317fe4cac6718cef30816bd6453882132f64264310861b35ea56728efccdb190e2ef44ad85510a8a616c5e3942917062dbcbb6986712ba46845e997d91d2a32444a989671ada2c047d484a71a322ffcb7d982319c6327467798409f53254c4ad85bf0cd6396e1be8e5b00a20b9c2a8971512ca094cd3c925b020e459485699851c224724cbf8fa923be64b40e9990931963e44a038e811cf238c4b519240ae43222c335925923d6128c24f8e23221a5b3c8db97212ba61624cb556a5a80e254cb8f84731e9e3d6c7a68f0f2d4a510c8599456b22b3e2424f997f2d9e686aa0dd65711166bb42df90e70a8a506c24f910d2e426452c20ccf719b625748d08ae925a62f4c7f38c871fba67c4d59980b299638ac4a99657170636344b0976d2fc2520cd7f92f51de257a47bd90bb1a06) (q (ReplayFast.packedGroup 6 0x61dca6397c726a61cf4d8057c78b9624ac4ab916926a65b3ccb397c6b4fb256402881b106f2527410185cb0cd624acd3e895732d2049482689672dba43547bc87eb313e5984d5a92672de24382d3ec92b219e69f481b95cd12cd44fe89f941f29996aded5b8960a99332c465994c91e924344c7e89749fab2f545748b6f2d8a2f1c5ee895d12ae4ff4c0f8fd51fae3a9cd654fb192d2240c3eb88e10e4a3ec2d3eda7d206e3942b34d81735fe387475697c33579664e96996c533e23f8cb95980b35fe605ccc99936b10f2ba44a998872cd14ee67f18bdca16319dc28085f0a75f24a49d7505392d2171447194e920a557264b395c912ba16fc8584f9392be3e4c49793b8afc725644ae85bf121a5f8c9bc948d22ca3a344aa53b992c2254c4ad92e72772257c7c983dd04a65014ab091dca80b25844a9895b25ce094c9dc895f1f260f748ee896312c24d8c4ad93b909fe501417e8967107225641bc895312be19ac7c983dd1116203435a92e704a64d1cb6e8ea91d4a422c4ff9a892b925984b648f4f1eae43fca5291d8aac33a444a992e726c667ac1ee892b12c655844aa51dd9d523a9449591dd220e4e744b39a05289d4d1e4b092e707ba40dc4b15405a6c625644b0895312b64ee44af8f93280a27fc49583dd0ca219344b1888b25ce094c7c48955255a21ec84584ff05ce01449a38f951dea59344b3540592c62584445895f1f2627fc4a993b921164d8c4ac895b25ce094c27f8ea91d4a19ac1ee9405107257249ce880d34be580435a96dd2c0a5984b648f4f1eae11ccb5c887b2c06255402891d922ca65ac729989f341d50164ad93b926c62584445895f1f26254c97382530cd60f744b39a5f289a16fca02895ca89f513c4ae572992a63a8c7559728a7733e4c4af892b12c64ee47f38f9307ba25844a9895b25ce094c4af82032ee2255417396e13292256c4af93b91fce3e4c1ee896112a64b9c129902512ce4af484294470406255417396e12ee219ac9b1830d06165d4c8d691c90f361e4c3cb98e7248a3b9c7a98f1d2c0a410c13a905921fe4db47aa99bf245a3b647a759499f260f744b0895b204a259cca4895f34923a9c755939cb493254c4b0866b123e2494428886f10ce692476f99f7248a108435a94f92d9211e4b8999e49db342cc8374ee7b3ca3b9c76c52bd92aa257c4b0895312b64b9c1298f9307ba3f9c1019771277240944b391870cd62564a4e92bd03620de4cff8051313e6584746888b1f3a3de4cc4830b1cfe219c42e9266b31325844a982e72dc25d4c8d6879b33124f4476f59619116219c7365a49b492254a9dcc9631fce3e4c433886f10a2257c497895d12a6256c33583dd12c2080c4aa82e72772259c7369961206e094cb7094b9248a3d4acb0c96511e66584be453b992aa0b9c7f382031f26219c437885112be254c4ad866b07ba2584973903704a6697cb7094b927714e569ca8b6e9fcf3f9c129979f12be3e4c49583dd31964d8c3ea93a6b197258c4a9895b1f26257cbcf8fe7319625844459aed1ab6094c492891f13fe24bc6c6866b07ba59d47c9895f2f3e3f9c497892b07ba55844aa567592ce35ac7368c9d12aa6b644ac8b832dba59d4b308bff24ba5ec4a218cdb15d24b4c4a9913d16024534cf892e1190e3f744b09aed285243c4445892f1a32249448f892b0cd65344bf0972b3016532cb6d8e2b271a2ba49698b01229a67c49708c871fba5344bf0972b3016532c71589530cd62584d358b6f326e5cea9c6d6791ea6605c2139245271a515c42d84dd1d9a43d47b48cef1fd159d64aa81b105ce59d4acd962f360e21ead6cc88b12a619acb0d90852d9e11ccd6c971ea4bb06c4bb480a524ba6782ab0da05060a0c1c12991c92e7a4f141029560a80b254c4ad896112be6bb4cb48954b19725844459aed04a627fc497892b07ba3e244aa92ad10f6258c9a3c2531f122554956971d278a0814ab089672c3625649a381b1360d5586bcc956131953f9e4a9896125ce256abcfc95f12a6256c4b0979f35d94f6e4b2917727b55e7e4af895b12ba16fc7c9891f1256254c33583dd12c2222cbcf82531fce4d8c43287e30fc24774c4995af220e2564cb39661221a11cc942940535a665ea7f3c95b1f260f744af892f13fe2574bcf825312c2222c6ad8953160225548d08ae925a62f4c7f38c8717fe3f742df8d19124a247c4958d8d0cd646acc1d948b0d0625645c1942932ce4fe4b3099f1346e602ca6593df12b625748d08ae925a62f4c7f38c8717fe3f744a9895f0cd63e4c4ff83dd12aa24bcbcf825312c224ac8d5948b12b22e0c9fc99f1346e602ca65983b22ca222c6ad8b010b7e34646c69a5f177a65dc5e39483192267a4d4a905b0f76510c66d976935fe55949e7887b26b656d493e94d120365becc118ce32602243440d881f1f364a3475d9a2721354f7e4b397b11cda336c89e8963193a38aca6897e1290641ac6489aff16de32949e785012b6a4f7caf48ef119c65fcc896d151225a5f5a82dc95912c2222c4a989631c2201441be904d020e472495693b9a48a4d6a8d5c961111625742df8925123e19ac7c4864d093e128c95691ab12ce699c736890d0d6a4ee44b18f532e464e828d5cf8912c2222cd2f997726b6109c8d5972312c55e7e4a992e712c15f264a9866b12ca11fc3dd97c9238e) (ReplayFast.packedGroup 6 0x144c61964b1d2a049cb904e9592b250a47c98e9522866b3c6b58cef12b2256c92d8f9312be254c8aa895d12aa01444b094c3073a2c04abf8d1917fe630c57492d317064fe466d8c8728362dbc8c48c9d19223294c20932b19c56b3e4aa82e712b20144d069acf31be59da8a1ce9512b250a466d8ae925a62e0c9fc99f125c2321c92d8f9312be2ffc7ee9ab33016532c715895312c245544ad895d12aa0144a6183d307ae0e4c1ca839d160255fc68c8bd3318636344b38d6d06fa450c85699851f9a33bc99d94d1210e3244a0d938916de413a99dc16112ce0df45898b112936039c99d81d31cb13a564ac942924b63e4c4af895312b6630c335964b2dda15145b78e9524b6257cc61915512c2254c4ac895b1f26642c335895d29864594d2b849f335a431c88a98930dca4ddcb2589610dca2574445985d0d6a6bd274acd6b22aa25844a9895f12b6256492d8f9312ba2554a61839d160255fc68c98c325a62e0c9fc8bbd1d2966b66438f9312a625844af915512b625644ae94c32c9619ac92d895531865bb42a2918919222dbc8b291153126695ca148cdb15d24b4c5c193f917fe0e74580957f1a322f4c6b68cef335a2c4cc518c9d3046694292dc95f22aa496c2a8895312b619ac4b28f932c962554826959b02f605e4737962f1f12267c05391c91ee2094ca0396f524b20b04345891f288a15444ad89610faa6b62a22c967267e51141399772ab3741344aa895f24b615444a9895b0cd625947c9964b12c225743438f7105ce094cb2b948b2b365c8c48f8925093e128c4b0888b2bc61ad4861997b096e3cea826c95f29ee256a92dc95f12b625844a99aed19b64b4c4ac8b8327f267c49708c8717fe3f747c9925b209a2ef4c899a4b299638ac8aa895312b6257c335964b12ca05ec4b08179280e5c74c1c895532d25b74b3089671dee5cf47ad8bc71ad650a468c8d8d21e23fe464e8d5b249e2f545ee8b01310e33bcce4524f8cd6180ca1a924f1f9141368268d6b12ce256c4a9915512ba2c044b0895f12b22554173942912ca496c1298ef71a324b4c5c193f90cd63e4cb25888b318a57247c4971d34e6699c95699e12c2e1ad486188a716de65ec25b8bbd1f9251f474a55c992b6254c4af866b1f26592cc1c895f12ba1a24341904d12ce45544b08c9d12a6256c4ac96dd2cc22434ae487d51f26496cc62888b19b62ba49698b8327f267c49708c8717fe3f74d599a4b299638ac580895500a250a477b8d190cd63634b258d5b1cda44f4a689a69210e41ac6489aff16de3294d58941b0a025fcc48f912cb4a3338cc20504d92b6254c4ae896112be25544b28ef71f26222c82691653076127c251971d221a6944d3399e10d6a206ccfb5a5192b24b4c5c193f91f26496ccf89ab33496321c66d895312c2257c8aa895b12ca257477b8955209a4594c1d971d03fe0814d289aff19222ef4c6292e117fe3f74a658e2b23422f4c173942904a634643358d8d2c9635b48cf89ff1ee269cc9568f212fb25becc118ce32435467e4b08f9312b645544af895924b62574c6289531602255402894291dee34649698b8327f2506c5b78bbd1d293c864a98b011f26592c574976d29a23c845b78b130962467a826c95906fa01448268e4d31be3844b9e58c5aa2624acc624ff99256238c7fc94f0a4b7257ca7b895a9def25644a9896112be45544ad866b1f26592c77b84a7125e6b5490b925b22ca2554028957f12ba5dacd778966aaff254c8aa895b12b23e4cb258ef71cde55bc7bf84a7125e55fc4b086e70f5e485c2ad95550f3e1f1c3e489550cd6496c8b294c53572396cd844f2195d2254cbb694d11e422dba8c0c95917d260a40be8163230145564af915512a62584d76895aa2ab254c4ad895f0cd645544b28f932c96258412983db040640dcc1c916512aa0b9cb708fb312c225944af866b2c960f6c81b98390406094c17396e122ca52a437392171cde24bcca188570aa2156c4ac95551f9e540c83c951b06f253647af8e39054e6184726935521fa38dc27f8e671ff639127d9cfb31c72029c87f93b712b245040288e4d2a7145064a9896112be3e4c4ad825304060b9c1ed8fb31c72029c87f91c92d2a19acb259037307245944ac8379024a01448b791411d1a54e489b966b1ea23d7cd3e895906f2254c4ad895f0cd63e4cb25896107b640dcc1c805131e20b9c10182532dc252a40c1989f07b644d2c4fc967121a627cbf18e6d2a365a3c4309972b4fb2574d3e9170a76f254c4ad895f0cd63e4cb25983929520f6c12989612dea473c343886f10a225749db9773220e5134b949458a96725a449499b0a2ab256ca7b895eb18f609498198c722a94ebe3ef93aea2ab3d148aa94b331866b42c63d77d1b0d6ac666d9ab0a1fb43f44b05a1fb43e259a9c4daff279e338c9c4521b9de24f3caf48f7b2435687ed0f98b2a98b1b9c25387af12d253142e5866b12561cdcc63879f12c6259c4aa87c90f8e45a4c4485512ea21a148bd5169a98665a44ae4f9392b63e4ca7b895ea98725644b485cb0cd624ac4aa82e700a2530c4b4895922d2241c2e5866b125647c48f6949f1efe5bb4c3b98d3236e411cb01904d1ef2062494394810bda659cb3085fd30f26882a61d4c30ff21fdcab88f4f1efe5984cb38660a2d3172c335892b12ae45a42a288932196))) (q (ReplayFast.packedGroup 6 0x62344ac896712c60b9c0289ad527924554900896312a662344ac991703aa24bc7fb91652aa2472471e53279ada35846b88d87264e570ab76d9b307ba258cc1e896722aa254c4af895b2cae16fc335895906fa014490082e72dda254c4b3983d12c666cc1ee895b2cae25948aa8959233a33bc66c8c9d234665a4a8392eb1c564bc45ff92d317064fe4cf89a373016571c4af92e719125b6cc0b93e71e16520c5de8bc69e17254c335896508fe66cc1ee919d19b235b447998b125ce3c2c6718cf72fea3decbbd8d1907b6363485d56ed92ae1514b7698771c7a643c44693c0b2ff25641be895f0b7e3fdcd6a82b522ca65fcc96577b92ca254c3d58721094e5d34bbd4f8b883610ec7c555d58b7e259423f867111e614042fd98b1111a3a1c2a296552baa51748868f4f278e405485586bd224217fc25c983aa8a72594479872b28a564061be80512bbe0754c8055218e4a1f7c470892b2a41571e4af8e870cd616fcae38e991d3663e2d09c965202a23ccb109a1320cd4656b229194afa33224be8583db07a257a727c7211c9d60d67ff94c7306960f6c1e8962af37254c4b2847f21ee44e4bcd595b92ae259444688f32b1960f64a9983d12ae66cc4b3895d12ca4554cad837d0362014474294f512b665e44ad914b307a255ccad895d12ce0df402894f533660b9c8aa81ef12a6259423f89570ce22574446925f11e614048a38ef92d7640542f897112d92393c7fa514b92ca60f44ab995b12ba259c1be805129ea455474299b30362254c4ad997912a6259423f89570ce2451ccd9895312ce452c823986f12ae223492f93c1221a15ecd40597992ba042c90f847f12ae19c41e0888d0a02451c9e08e8f321e65e2cadd83d12b2254c898995b12ae14e4173915503de19c44b299b312ce25741e0895b08fe4b9c479988b228e5aec49794db202a393c85190b324a658ccb1080a5014e4e147a9933f240e3d7cb8c588b92a644c44ab853922aa07bc338896533662234b5d94db24be4054c4582610e465dc4bd25719a5123fc28a3d64b228d622e4ab841f12ca23cc23f958d24a612e435b97a4b2b766cc1ed83dd12b2254cc1e89570ce22594446995b226240544ad847f24be622c3918ff58d6e3c5ac1ed9b322aa60f4baa8ff4b07b2574c1e89672e3224ac49782e717fe256c4b288f3204a3634cb4896512a64b9c8ce8cd916024b92727d1751c9e5b92812c95312ca11fc335915503de66cc4b399b5204a5abc095964b26865dc416091e9250a577cb189765270a285cb6a5719b3664554b8c97551fe95c664b2895b12a64b9c173895d12ce65a4cd9983d233a0f0466c8bff16025c646c68fd511e6254c23f915503de1c949e597c51f120aecd5298bf1d253f56972896511e611fc2a884a72b265c44bc5996d323e228cbfe52e5a7a62e0476b92d719124b94c0594cb1c5633bc9788d19193a2ef45e38fd51e163952b8cc9530cd645540f799b312ce0bf4cda96af2ee262148e75025b36a5abc812583db3664554c1e97551fe95dfe8aa89530f765dfa7eacbd517ba3f544ae583d92b625744b39969307a5c645b7915512ce48044ae895333660f6c2a8888d1df260a44b2919d19b24f4c9698bff34e22e0476b980b25ce3224a658e2b23463274b6d981725e63a5468c8d8d07ba2f546b68bbd178e2f749fe8f0b19c646bcaf48f7b217633bc67b571992ca467466c93d325a666cc5ff9a7117023b5cc05895312b64b9c64494cb1c5645548d18c9d2db6605c979895d12ce65a474a8d19307a2c041ed8d8d07ba2f546b6976d2e322f74c0f8f0b19c646bcaf48f7b217633bc67b4e9592ca23cc23f83db0aa20f7425395932f165c447fe95572ff93ff62a886850cce41d2c1ed9b312ca23844ae896732d21544392839b22aa254c0f782e712b611fc2e596f532ca6a94c5f86b7307966cecd9895a9cd3220c734508399de420a734c8a31cd1391e0199544ab5325544ae807b2b52391c7fe525ba0421e943cf59b3a9ee257a8dcd1552372254a77cc6771df156364b2847f1f5e4dc480b5887993a6602795cf2b24a53f567ea91bf310d591e5ea895d1cca3d44b2396faa4bf255c33b925eb51f6a3ca68958c9f975f0cc515393883e4e4a8a6d14d27a53be62cd842533e9497e2a495d49f2725a43ef8725269d45568aa8962a21f443c4b455d3b1860f6cae9515592c2455435f895b11e6257c99289530cd611fc3dd8f932c96497c77c8fcb336545564a9896122aa256c92d895f1d2a630cae94e9592b625844a9895f35da336c57492d312b22e0c9fc99f125c2321c92d8f9312be2ffc7ee8e9512a625844ad915512aa0144cb4896733322ef4c89980b299638ac4b28bc73186642c129817b02f22c04a14940717aa2f74c439aff279e0e746b582e72c9619ac8a18d8d11165c843ea97150a8a156464e8f1b16de6454bd5976d35de338cbec8d192d4a3bc4bae95e91eea3decc6399a5242a5ecc93e91812df5501e8aa895912be496c7c9895312c2256cc85895512ca3a54028996912ce6664129817b02f2501c1ca82e72c9619ac8a1957f030a557c8f08f891fb64724b8a85592d2a3c6cc5796a4b333592c33598c32286642c4b49999208a1fac7ac8fdb236e637c87051438362255274ac95f12a625844ad9aed12a625844af915512b6256492d8f9312aa) (q (ReplayFast.packedGroup 6 0x3844c745151aec65ad47a99151211d3a1674283c12e7145463da974cb38f258c4aa82e722aa07bc4a9896508fe257c9e48959210a3ffcce38d5b1a3233644b2919d12a64b9c6448bff25a64f4cd3893493016532c8aa89632346257c4aa8959193a5b6cc0b98d72b6a2c0447993c9210a3ffcb108b810faa43c473e847f0cd645444b288f327921f548aa89632346254c5ff8d1912be19ac2e492a91e4a33bc6ad8cd912ca46744a992e719124b4c9e99a712692602ca6596db302e635cada88f3279243c44af8e7d08fe4f9caf4953b1e8a3f94d3692f53516569c67b97cd285e42c4a0051519e9e1adcc8295d71e2e255c5b78771202a50047798cef285e45449f397cd1fa1671e7c499c7298d3f4699095e92b4e3f42858d0b116dd5ed65ea895716de50a49675a7f92ca23ccc0986b7109e3c5cd3f97b520293efe6ad98d71f7d45465ea8ae912a6454493e974d259e1eecca752efa86a5e5c7a758c9a86a6576c098f4eb3f3259447999f8a21325949e48953206a23cc7f5576b92a6259423f93c9210a531c78a9796b53b3decbbe5393894a4e4aad4d53b351656a2906c95d1fe203fc9d9920ca59b5c149664fbfab6a3efa839d5b52bd241cad4bcd5b21e254ecb8295a99e8a4b3697a9329b4da60067f2893120f9680ed018d5b21e26004994519591521f54801540197025db49e98959357a50048ca4f659e5e6294d6895b519b64bfc8ce8f64a32b2e04574976d27a625645ea8953303e6af48ca93b8a6534bd499492cca1af4884d0050358faa5bfabe8c965233a336497397d12ef93f46d458fd120695cae8ce972a9f7f4f9caf49766a0e75c14a9d930725ea41cabb3cd5b21e25d9ace8ce1d1d5a6742705d221340233daa5ed2d3229a67c4a5e8bd51fae4ee4c5cd6ad232e62e292dd6db285e3cbcc52925b2b6a336c97f919d1c15496ebe697851de2496abeac76f0ed6555cbea59b3a6066b34cd95ad19e5e5f34bc28ef135a161fe68c987f30494f269e48954b32b336cbe651f991de47e2a58c95f125e255c92f94b10a8a1f84cca54b192be24bc4ab925f29625d22b60c95f0a8a5b02966d2cd1b023efc83e59b39f7e4b3483e59c7a3625e5a8aecd8122b95e166779784a4b756d492d5767a5fe5d9a92dd2ff24b56b46ada95e935a13caeb8292f4aefb60949818f4520fa69b4bbe9acc9ecb4f9c7a295e91e973d2c83e5ad1ae0a54ec85492f535a1382e9f3925b9e8a57a47f28f4bae0a4b5697a9a6cb06360c495d8c9325a93d1e7a38f4b24b5574eae9895ea993454475694c89c1338647048e0aa7f34b4c9fc93d2b37b5d1ca6799bcb59b361cd66515d9b0e4572854cd8521514bd66c29acca653357c9944fbf9b1a3efa7a2cd8d1e894c1e6c69306a59b363496658a5b14a4bd2bc2d78525e94bc6c5292f0abbb5e1497852f3b14a4bcab95d78525e53f8e7f1972aafc35f84b955857b0ae5772cd3d85719c95fcebf98ce4b32366444a95a69b4d2669ad86db0d12a568562df9a14a37b46f44aa5b03b6063d92a5ad4b51e55389e7138962a3f324748fc50e7a1ce257a709ce13338d479617e91e4ae975d2c8aa51ef924647baae5c8912b956396c72895eb3a73a6cce95a69a29a69a29e4d3c93366259c86b89532b5245549a0895b05fa257c9e584a712b2500c1ba9a9712ad435e8aa896312a666ccad490d727926a74707976b2796256abb5c92912ba259ccb4976b12be255c884995ca1af4554cd993c9353a258c70795a92d96256a707c2e730c565fe46d88f911b147be45691eeb53b258cad499b3279245544a9895b353a4f2cb7a8f89295d6a764ad99b307ba6a74cbf8956b2bb657470790d6a3f31ec444491f8ab5356a44af895b12c663242a892eeb193258c4ad98c912b14bbe9e4896733664554aa7895f12a619ac12982cb237207bc977948b235a029cd74895cb193259c1be93c933664554aa7895f12a619acad48253059646e417381ef25de618c8d680a7125e0c1c083902331926182cfad36d3369552633b97fd2b6e129420f95490af267d2ad4c9632b52256ccd983dd12a645f4b2b895f0aa219ac9e4915504a60f6c16582e703de65947f690d932da5e1c2e48e072f16576cbfe85852a9156a69e48967336645544b1954f12ae256c1ee895322fa595c4ae83c112be1544335825307b60f4c1eb82cb24020b9c0f7996521b25e1cae98e072f160ad4bfe95a92c0664bc9448103060e5d04909900f03363d3478f8e469c0f259c4b1954f12ba0f047038f0f060e3c34944807b25a145f64ad99b307ba45f4d4ec95912c601444b3837d12be15149e499b322aa254c12982cb353a0b9c0f7996521ce433ccd0895d2c960f0408594bf1d1e487c72f9112a2fb256c4ab997f92be259c4b1996912ba16fc4ac837d279266cc8aa954f12a619ac1ee825305964804d4e82e703de65fccb28f0f300e45f4d3c53c9a792257ab72c7212dc94f269e4983d12b6254ccc1c9570a8a2594c5899832baa10943919a12a7274e4c4a953c992be66cc4b193c905ce45540f796ed307a256c2df955112b21a1c4a9866b0aa23dc4b7289652f1a259423f97972b5d55464b399b32dda4f248aa89631c225ffcc1e81212aa23d640f782e712b6254c33585bf12ca11fcc1c98931f121c8cbc6979792ca23ccbcb53c992b660f42df892f12a6) (ReplayFast.packedGroup 6 0x41d48b2895d31864b4c8888bff12ca4c946448fdd22aa468c9e48e7d233a336468c8d5b21e2497c9a687b50f7e6bcc9e487d512a6257c335907522ca2574c6193e107a60f5c8aa81ef11523ff43458581211e5ad482883c102163a3c9065af397066bcc9fc8d6b2692602ca658eb317fe4b4c9fc93493016605c64e96da9d67635cada92ff1e8a41f4d3692f52e0a57a467793e6a69b254c92f896511e6257cc6193250946156c8aa81ef08fe4f249a694bb21663acc50b97fd1f464484870966b270a5f72b8bc96312aa254c4af866b239a156c25195e720ea630cb8b8bff22aa468c68c89591ffa2c0457492d32222257c4b2932519123f749e993493016532c4ac868b279222a45c089530946156c5ea919d19b219ac6ad87d511e6497c8ca93a92ffa5e0c5b7888311123ae47598c9d31ae50048bb934d253650bcada87b521ea5f34a568f3f223646bc96e95e91dfa3b942f09001177a44f477993232842569cd015783a5a64f4c9a4980b302e3274b6d55e79602258c4aa82e712be25948e693251912254c251855b1eaa45540f7895d279239f423f8bff1a3219ac479925f2bce06c402894292f061ca450b96e5361a5da4b6a80a51d66106c20f9477270a1af4b5e8b6f238e5d74d0393c90faa254c23f91551d523d84a0f96feb40f681c6b59901267e408ad03cae925a644447ee93493016532c580895f2792259473e919d19b2254c89e8fd7357a6bfcd03578392aa258caf3805112ba06c48e6895324be259447993c90faa2c04173895f264a128c7aa915503de468c5ff8d19297658c48d89769014a097480c8cef26865c2c082978312a6497c5808ae925a644444af8965264a32247ee84a31eaa25749e48e7d233a3364335915524fa106c8a68c9d25364d24975975d30165b6cc0b8fbf1ad64cfcb9998f2af075e0caeb90bd270a4c147ce805112ba06c47424f9db3d63e72bc1c95312ca23ccb108ae925a644446448fdd22aa468c4af93c91cfa467423f8cd9202a44f47a98f17229a3d7c9c293492412602c7f894cb261635acbc15a0799de3efabc1d7831f7d52ee4b288f312a611fc3359155238e5d3480b94552eba44247b0941f9fe259ac8c155e792ca23cc9e487d512c6255417391cd1eaa45540f7895d12be254c23f866b12b2579cb1891b12ed2098412e96212686507ca5d84ff33d60f04d039696a977254c4b288f312aa45544b181ef2bce58c4bb482612c42507c8328d5b1a322ffc4af91cd09462c0492f9395233a336467795bb2b6a3d544ae825d26860b9c8d88ae925a64f4c9a4980b279225645c090f1264a32248d18bd51cfa11fc3359015227a3c5ca689385241208ecbe19abd35fe3efc9f38d6b2bd20f04b4b953b29762ef47a2911f2e5e3f9428096fb34da32745b7922130424bd496397cd26424b2cd45541fa39a3d544ae895522aa258c0f789652bce58c4bb4825d268633bc4a982e723621efc3da8bff15d24b4c9e9934930164f244ac88a912be128c580925f272a2e0447993251912156c73e919d19b23464335927d283e10ec20d94d125366af426e8ecd2f223b3cd7f927b0d1669847df963521ea45dc4ba8d6b24d60f0431e9696abcf2ffc57492d327a64d24c0593c912b222a44b2895512be254c8e684a31602497c9ca8b8111e61f546ad896305ce4c94644855b1eaa45540f791a317aa257473e919d08fe336468c866b22724d34ba68b6f1d663abca0098b510ea609cd7f891f31ae56d4af38729142e67e4b6a9385230608ecc0797c3259e4884be691af2bd25d9c6b58e4f2bbe4d0aaf3c95912ca405c926991f2bcd3fd67fa8964a2232ef48885395a5a64f4c9a4980b34e2581ca659401272a32228e6c95f12ca254c8e699c712be630c4b2896312aa0b9c8aa81ef1a32254c7ff95632552254c9738c8917fe4b4c5c193f934e24d24c0594cb12b2259447993c90faa356c8aa8963234625744af8e7d233a336468c9905193a255c5b796db32d250a4bb698171ad66af467798d727ce56d4af497d0a553531c7a7895325ce32245ff92d317064fe4d3893493016532c4ac896511e64f243ea90f11ab625744af8e7d233a33643358e9f0b924aa4c688f2516de65a4a14976d1ad66af4d7f98d72b6a4bfc7a2907d34da4bd4b8295e919de4f9aab1c95f31864f243ea896522aa254c2a899e72e86220c44495631f1246c4bb55563b186259423f866b2f4a41d435b991f1e2d671e4a9896512be47344aa895f12a6671cab1895325ce32245ff92d317064fe4d3893493016532c4b288f327921f548aa8963234625744af8e7d233a336468c9905193a255cb6d996919de55a2ab1d4c71e9e254c9738c8917fe4b4cce38b8327f269c49a4980b299625944aa895d11e64f243ea915512c6468c4af8e7d233a336468c866b0b924aa479299691ad633bc7df9563302d55a6c0b8d6b1f7d671e4a9896511e63ffcb1099c712aa257cab48b0112be254c4b288f32c42258c028895d03624b9c64493c90faa0b9c8aa81ef1cfa467423f8cd917fe346457492d31eb61adcbcb99052bae46c44ab8b6f19de44f405280a7239250a4b8596c51fae52f49a1810534e26af4a6598871f7e35ac1be8e84aad3531c7a793c9115223cc3ea895308fe19ac8aa8e9f0b924aa4ab497a530723c948238925123e1a142c0975522a2))))) (q (q (q (ReplayFast.packedGroup 6 0x679c4ac895f2e2e52c44aa805112a624bc2df93c90faa55bca1a95ff2e92255cd6a9827121a19ac8fc84a722aa07bc1738e6f300e648c2ad8f7f22ca1a24b7495550d925fa4b0198f135d649c4d8488351e8d5fa6364892f0faa5d244ab89592fd22004d75926ea963254c4af9717094e52c4b8b895f3176171c2e495ff12ba679c4ac89550362258c0288ec727921f548f3892f12a6129c8aa81ef0596094cbaa978135de65a42ad97152b063dfcb748f1b1c5d65a64ae99e712b225540d8971712be62ec2e38963279224bc0288953094e6bbc8aa975503de1724aff99692dba3b1c33597fd1f46438475d966b020a46ccb7881cb2c224c6ac5dd71712be62ec2ac855b2aaa2574cf3895912aa06c44b18953125e6b5478d80511d8e4f243ea91e7094e45540f782cb04a60b9cbaa978135de610c64e99e717064fe4969934912b250a44af98bb0a8a2dbcbb696ad12ba5c5c49791551d8e258c9e491e712aa673c95291a3036215640288953094e65a43359aef191250bc797978133e24b8497192eb35aa3c6c6b58d5b23f264943d5878b19b6609cbc297cd1de24becd4b9709316a0d841af88a73606405ab84d15503de5c247e69016b087610c4a984a70cd611cc8ed946312a611cc83790272166672cc575843abfe560c7bf96e91c5f3d6c9c291b3241238bcc215017a02e5fd2c5dc95312be5c5c49798baa02f33bc67b59e792a6257cb8b93c90faa24bcbc599e69d8f4f243ea895f2e2e254c253866b22aa2594973945308fe3cf43d58721322223cc4b18ec7249a405c7f5910912aa62c4792888305ce2574a5d895312be19acb8b91f927921f5449785512ada647cb649750a977256402881b103de52eab8bc95f29ee4554b8b895531423e24a578962b143254cc50895f3186257c4a993c9314219acc1d8e872b22156cbf085592c6e5c54343895922ca2554b8b825322aa0b2cbde89632c063e6c0f78e0f05ce44dc81590c107ae6beac61c95721ce630c9504e8792be2554b8b91553186383c4b152a1a2aa5c5c4aa8e0f12c55f8664492d33142257c4a9983b0d0e2e0c9fc99f125c22ffc7ee89592852439c5b7976d2fc2602ca65866b2b225c54344868322ca25549e491a12e2e34648aa8d5b21e24a8474393c912be254c33592a10faa43c46ad8ae925a662843438b8327f267c49708bff1fba2564a14976d2fc2602ca65971522aa2554580890d0b7e34643038963234607bccb48d6b193a5b6c93e86090ab615649e48953306a1b24c09885f35b949f666d9ad1285e64dc5898b11293649f426d8e712a953a1e5e9955927fa5aac4b191a303de0b9c0288e8719b663240f782530596553cd068f0eb19335acd688c9d285d3a1e9e487d50ab625644a98e8735d663247bf885310be1b2490e985131656286b8b915531423e244aa94af12c562869e4895f12a619acc5098c325421f548788d5b17fe3464969915535da4f244af89530cd66284c6192a121e2356c7ed895d2e2e094c5ff92d322aa50a44b181ef12aa06c402894af05ce029492c85510ab215142ad9715170665a45b799cd30b63c6c6b5976d26926af4c0596072f6a5ef475d8e71020a5d74b5257b596020b9c028895d036245540f791a31a322ba464496ab19de3d9491097b5293667bccac5aed92ae2db4d76925f0a8a14044469a81232a4d84b628c89338a2e0c4b18c9d269269c47889a6f2eda468c975980b26fe336cb6d8d6b35a26b84a1759ef9fe267ba92cc96312aa0b9c7ed805112ba06c48aa81ef234650a49e4895f12a619acc5098c325421f548788d5b15d24b4c888971705962ffc68c925927c2171c2e48c9d2d2e40b46b58c8934ea3f749758b012e6e2c048aa896323464f244af89530cd66284c6187d5193a2ba4969911117fe49642e385c9205a32247ee92eb2e2e25749f092a11fb625540d8969732da50a46ad8d1911526964cf597430d1616045b788892d6a5b1485a94bd1fae5b6cd5e942f1e195cde5c193f92692602cb6d8cef1eca50bcd5e976d29a22dbccac9737350140b6445902ca543172c9508ff90ab64962c50d1552e2e258c7078954af7b4f243ea895312be19ac8aa97bd236e1becc5098eb30213fe62e58ff89fb75c5c4af89591fb6255c4aa9a59a79222a48aa87d5350269648944fdb92be25642a8895322aa5c5c4b189551c1e630c58094af1f1219ac7ed85c90b8e5e1c86c93c920aa468c5ff92d327a64d24c059a71115234643ea9127232a32245b78c9d22a65004b6d942f2d2e356c786cd6b279243c46778f64ad2f52bc05380a51c1e0f4c1eb82e703de257412982cb2a9e0f0499f8f0f2d2e63d478683b300f6031c78f9050ae2f254c4af97172f7e660a706ce0d014a45e2bdfc9532e2e25544af97bf12c60144173915503de259497784a30cd6156ca459591123e3a6474d98930d121a0c8b285bf2792243423f87d535d66144d0f94d932325ad42ff8fc8b0a34f244a990f530a2423a977c95f2e2e5efc4a9895512ca3a1c23f93c922aa50d4c6499831ffe3d3cab292ef1eb6258c3da87bf05ce01448d88f89014a4724c1d970b22ca1a1c341868934166c22bdfc9530b7e19ac9e489590aa21a1cbdf948b27e6254c4b28e872792128c863847f286a699c7ff9a7eae2f25544b1971700a20b9c4a9895f0cd647342ad84a32bce) (q (ReplayFast.packedGroup 6 0x646c0bc9343239e550470f84a7246a498cc9481a501ba458408192231d064b14cb7904aa9f73e2425392629f8b25a417e89612ee63f1413e901129fd63064af892d2fca2564964922512c2646c13f81f929fd41564af85cb20aa6302d6ac95f125e6b54a7d522592c2258c91281ef2e1a2552912c95f2fca2564912855112c2258c8d1896505b6336cb4c8c8917022ffc497895516025194ba399252ade00ec6ad8c9d25d63d4445499df21e242149d487d528b65ff47d68b6f2e7e55b4c2695b10dde5e2cce58bd51dae5b245758e653016473c89f8bbd2db6621cc8d942f00e609b4be6978529c6340c778932325f6420cbfa95a89ea3257c4b089632fca2564912892f12ca55bc01d992512d215446b68f511e9664944b48967078225844b189652a9e257cbf28959244a2554497956f2546154485c888d2a52592c2e385c92bfe5ff48f295db2a92580c9448f551e9a042473990889e972dbc7a5866b094e5c9486c978b23ae5e1cb434f5192c625547918960ad0f259c1e0895512be5f944ac855112c20b6c0f783d7013654541e999cb2d0e3d44081928929ae5d040cd8f1f2a893d2e4af97e517022c047ec89612d32468c64e92eb12ca356c01d99bd12aa519416d8cdb191225645ff8aeb1fc62ef4c059a692db66bfca1797cd2f0a3bc40f79515335e4becce594e330124aec97f98211e8a666c7a5564192be24bca9485c70b926214aff9640aa53257c334892f0aa24cbca9497950956576c886984d200615fc9ae556f92be5f944ac895733be64944b0896312be5f944ac922512aa35b4644969917fe2c04ba38b81337a255cd60980b299642e4ab796ab19b66bfc3348551111a140464e93c127b250bc2cf97852f463bbc6ad8cdb12c2468cbe68ef112be255c33496bb0aa2140444693d9219a24bc97d92ff1e8a41f4d3692f52e0a5fd46778cf6b24b257cc92895f2fca2564912896312ca525c9e5895512c224bc2e59a450fbe238c01d82db12ce547ca599685073a0e5c944950933965594a73568592aa3c8c4b0550992c24226cd79112b277257c2e5892f0aa264eca7d90892a1215fcb42984ca92f257c2e5892f12ae54a4bf2895929f612ac7cc85512c1548964b18965244a525c4aa59df92be421449799dea44b25544b0896512c607c4912895729fe072c01d997512be0b6c8fe992512d25fc4b8397e512b24a8cb2897b926da4d0c8c38fdf32aa0f54ad581ad034a598ca85807300f6065c725964f2e4a44627efc1cb12d2255cb289343230e4a8c87f936d047e08f4bf8803b03e25d6caf983771fbe09ac13d967aa41f25841ad90f91e3e483acefd5231d2e3a7c25598d0a44b257c497895f2fca25648fe922512be42142e49522a44b257c3349085239e12aca9151fd92c625948fe896312ce25944b095eb03e20b6c912896907820bf4cef83d507a253ac4b28963244a677c4af97e512b214e433490b90a024c544aa54eb92ae00ec1ad94ff32ea08f411f895525465944a9a934329d6410cbc790f904d64a528fed49712a94c564b483d107aa259c17e83c112c257ac0f8833f06a2223498a91fd268655148c39289291e48447f859df92ce25a417e83c112ca258c4b095eb03e20b6c4af97e512b2677c97497731f8a621481199f5220e0ed401889570a022234ce586692a4e51cc9e090612a02167c261916512aa5e8c70491d32a82662c8b095e0a44b257c2e5892d0e6e48941ed87df269d48964af85cb12ce24b439b92b112c60dcc4b289612bd607c44aa922512c225944b1895f125a07c42e589670e6e4ac4bf2895933be4e64a7d952929fe12ac7cc960aa44b255cbad92a3336159ee94a81a52cc55ede9a08954afa75f4c86b97b72f99561e4b4958733621bac372967ab03b4a8cc0e58ffa70a3c5accec95929d23b8ac9cd03b2f2d5b8eb719678b2b7131ccad56e38a0219a4b715187a30e25a29c8d37b2721390672099390aa2259c9448ff11ea2539cab2999d31fd539e4b381d329ce445c9128e772e7d63fec9c8e41325d601ec0b9806a0e73cbcbc2999520e5662e4b38f8d3316040cc7f5991a076130ccc852038a02259444d87a70d7e480c92a5479911a23cc28094790cd21bc4aff96c9253a3b4c2f85329a84642a48ae9328a96b17a4a5a5a3d925e12b42559a3caf1f099cbc75493a9264ff2ab7cbd512ba2e044ab8b6d2ade3f64ccb5493acbe524abd1c0d9006e0904bd150ef88ee52d2bbad77512c949de4b093a124a94b7e66c9aff285e33644b293e725be49dc87753d592ae10a42cd93d52405648eb7b95e2b00f5e14be68ef120e5480e9018956b04f255cce993c10cd25b242ba8660a1bb4f4c5c0895929a24ee2705cb8112b2382c86e5ad5895612b47cc546b96025d1c5c089592a224ee69dc946b2ab1382eb2f972eafb36bfc9f395e92e0a4c0c7a28fe534da4bd4d66942d2fb2508abddc7d52f755f66ad397d91c15480e2149202ae931e9c23b8758a86b674ca0c59d1af9a674486b556fae8e2e044ac895716da46fc7ec9558a96346748d758c192d21cb4c6051f98cfa47e2705d6fb1c155e364b2847f1f12531cbc69796a727254c3d59392ae2f5cc47a85a8da7f23af2cded9bd1d796bf6d7e9a8cb33733bcbf95995a7ce3bc48ce9994afe75fcc7788cf73335679ecf3895aa07f1f2481f59e792c6) (ReplayFast.packedGroup 6 0x48148cc91131c32040c9d99212ae575e1c9b1896112be5f944ac922527f6259ca3c803b125e15444b189552e5625844b191a31f8a33644af93fb2fca25642a88c9d19122ffc4aa9465160239bc5758b81337a54a45b78fe330165b6cc0b969925d648948ce92f31ab64f2c6b68e151c325914c049937285e5f348d792fb25fe3d14c009a6d25ea5c14bfa8cef19ed5caeb958e171c3608ecc97967305a64812bc3c95f2fca256491293fb12ce4f2c4b483c128f225844b1892f0aa225543908fc52f0e592c2df85c70b92280cc4292892bfe5ff4b0195152226386cc97578792be5f944ac922527f6259c9e5896928f225844b1892f0aa223cc4aa87211f8a54a4bc3966b06c243dc4b0896312be4fec49797e512b225544b393cb12d20f040818f8d05a63c8c04d83d722c244048e784ab095a1e74adb50f7ae56385c70d992f2c0659cc98297fd0fc61f849c286f11e9e11dc3c590f6af0f257cbf2895927f654a44b0922512ce4f2ca3c803b12c62554bc389610076259c4b483c102063e3472e83331cc248640d381a505a63c8c1eb9490af0f5cac1699198a2272554802895f05a6026c88996832f0e53ec3c799392a595cae4b0895f125e5f944ac855130ab2554802895f05a6026c889985522ca5a0aa3cc95f12ae54a42e385c928f25caa9e5d2251f8a33644b193fb12ce257cbf2895912aa4674390993b17024f2c5759511125e15442e5967f11ca2c04ba3946512c2468c6b6969919122ffc6ad95293362564c3ef945f2d9632745b799fb32fe24045ea94bd25d65b6c82f9177203a4374c0b92f31ece4a9c926981f08fa50bc77997cd259e46bcc1092fb26425fd4b8299b319de4c7acd9d2cb284666cc6c08d7d1afe0cdc79183d7315964ee4af97e512b264ec4ab53fb92c2258c4aa93fb2dae25a29fdc95f125e172c4aa896112c65b5ccd8512592be255cbf2895935aa1544b0556d787b63c8ace8d7cd33a2387475696d6b15b026c6be8d7f06724014c5681a7034a44927e2d22512c2257cbf2895905b6258c7e28551125e25549fd88a92546667c84287d52ffa5cfcab686ef2c9d4a8e7e2895f2fca25649fd943112ad593ea96978b04fe5b24882964ea7f7257cbf289591f8a25549fd8969254624bc2a8896312c2259c1e0954f0b8e1724aff97fd2c06672c0f9903d267e33bc0848e732111672e4b0895f2fca25647e2954f0b92171caff972b0076258c16d99cb19de42264af97e5170225647e28b01211225844af97e512b23f14aa785c90b8e57fc9fd89672c965cac01d85bf125e1544501896312d20f04aed9641095a65b4bc39686a1132dbc4b0954f0b92171caff93fb12ce592cb95803b17fe5d1c2df8ed7301632244978c9d2db61544b4c94cb244a2f544b18955233a35b44b4946523460b6c97890892bfe24bc6448f89095a129c709910d34722bac5de94e31eba4b3cc18974f30ae669cbf999951ef65bca844d96d22ca5a1c791572b92be154449797fd12ae2234aed93c1095a15d4cb6554fa44a258c4af97e512b23f144aa8967233a4fec4b489612a9e35b45c08b01337a5194497855123460b6cb4c8c8917fe39bc57595112e56257cbf289591f8a54a2b95c95716de00ec7f18d5b177a602cd3494cb193a5aaca178f2f2e564224c8d8073050209fcb9f8cef332a4beca53956503e6528cbe554a792be5f944aa9465160225848d182db17022ffcce594a729c6602495d92ff30423d14bf992cca1132ffc4af97e512b22554a328b010aa239bc5758b81337a3f8cc058c892a2225845de9a692d56468c4978c9d285e3cbc6ad803b05b65404c3b86871c262f547059821334e3bc497d8cef03de672ca7196f3993a25845de8aeb19125fcc67b977d25964b0cb799088a7f7257c9128e7d244a1cb44af95f512be172c7e2892f244a23944b393fb12c65f944ac89550aa259fc39693cb12c20b6caa792b112ae00ec3ef959328be3eaccfd997f1202417c8bb901d20424154aa3991b00e609fcb9f88772aca544c90482431fe2492494480df060e550a82ac95f2fca25647e28551125e258c958895712c21f7c9128fab0b9600eca8092c90f3a45944aa89611e460e74b4352b192be5f94c9d89589f8b25544b1896103e23f1401d9975047e08f491294ff04fe09bc13e81cb25620b6c4af97e512b25944c8d905512d24a8cbf893432be6461c1ea95ab29ba4a540d681a5241d3f164af97e512b2255ccef92b0a0ab257c4969054a56325844b181f1244a259c958896905fa3f14a7f92e904fa6554c7a964b335225527e2c95512be24bc4b3895f12ae19a4bf289591f8a257cbf292b112c648944ab998d12b214e42808669262a258c4b392b112d225844ab850112be19a4bf289590a720bf41e095eb244a462cbb999bb20463b84a39912b04e209f4aa6888d28265c6c9c78faf27b23c64cc54fc5a13a473a958c96312ce0dcc4b095eb03e248944af85cb125a1cb49588fc512aa630425584ad26666384951975a9f8b257cbf2895912ae14e4d6a960aa5d34ba47e259a9a44a259c4b492a31f8a0bf41e0896105b6257cbf28959335207dc0fe901106860d3c9a18109261663d473990050502646ca7d91ceb35325a4912896725463f141ea82fd07825fc44b0803b05b6257cbf2895929fe66a4cba81cb04fa09bc13f936d2086))) (q (ReplayFast.packedGroup 6 0x257cbf2895912ae14e4334909d2a01480e4b28721240542762e485c7213a50d44b35971b2e2257ab1ed3cb12be5f944ac84a72f4a58f421090e3338268aac40d3cb3102257cbf2965312b1522697894892bb94a7694e875d2e914ace1ea837725654c5e9f38ef12fa62ef498b588192ce258c17e83c112be5f944ac868b0d0a45949e5820307b60b9c04d9515310262f44b2998b0f4e1c84d5c97350d7e23ccb4d96c32e021db4c478895272267dc7d0922aa797257c9e58e41221e258c4b09a5312be5f944ac85511c8222a485b895d125e698c2df932d218e1a1c83b5a53a6962552887c9690b961cfc88750b792c2258c85b934b12a942de7208963216e694c4af97e512b225544978e411152258c2a893cb12c20b6c84287d5333e3eb4bfe956d33fa1bbcc2682672d92646c8e75a53b4a6259285bd3cb12c642dc4af97e512b22554bf88965125e39042a8908530be54b4cb6916512aa594412e95ad055a5abca8a901933564d0cb419716afe3594412d82592fe243fc9a194ff06ee5b2a85bc95f2fca2564720895712c62584cef934b12a939064af93cb1c8225a439f95f4a3df259447986b723de42dab65d65112c207c412d82592fe25d6c9a183d529fd39064aa93cb04a6259413089c912c20b4c4b1895f2fca25642a898cf013624bc720895f2fca25644b093cb1392258cc67892f0136094c4b2826103de0b4c4b3855107825b2c33584a70f565e2cc46847f32da55ec86c91650d0a1a2c3e388f32d065154b88876f27ae5eb490497412e314f5e4ab93d72b195b2eb65896127960984677825312ca33648ce89c912c6633ccfa946512be5f945c0895916022baca68993b0076259c900892f01360b4c6b685511ab65a642df932d34c6505cbf595e30f1e4facbcb569992c251944af97e5170225649e589c912c6633c5808aeb29a233bc1298cd912ca4674b4c91a3193a4bacadd9747125e32245ff8bd51dae51acc05981f2db659a4a1793e72f9a5bac97d8cf72efa5c149659303263e3d14c108fe525aa2bac4af97e517022ffc6be8d7f285a51eca978bbd2c8d39064ae85bf0d0e42e49969a63282e54044ab878f2a8e00ec9f597972bc55b2e9e58cef04a6259466c919d12c227244b198cf33ea51944af97e517022c0457594d13276259c1e083a1074a257c2e5896100765f944ac892f01360b4c4b389630aa25b2c3ef92891c826154882879d29cd64ee4af89612d32258c8d18c9d25d656ecbf28b8112b22c04cde9747125e35b46448bff12ae64ecd549ac1357e4884c109a0130166bfc990931f29625aa49659a9cb3eb25849e589c912c6094c12e825f04c2259ccfa9655279633bc1298cd912ca46744af89612d32258c8d18c9d25d656ec5ff97e512b22e044e498cf160266f4ba3896704ba097ccfa89573582602c64490b916da3f648df9abd35fe4f9ca1797cd2dd63dec67b8bd524025a04732912528ca35b45759aa930424c7c965982526064c9c5de914ea24b25849e589c912ce097412f896333ea4494c674e1d91e625748d08bd312be5f945c0895917fe2c04a3593fd285e3874be696e316dd42a6854915d20f94ca66ad90f1265156262df9588acab257cbf289590aa259544ab866932b553feb28896106b600ec0f8825b05b60964a7f8ff332ea4db41338263047a08fc94a973121f15baebfa8cef19ed4f2e4b0896327960b4c0f796eb12a94f2e4af93cb12ba16fcbf28959125e4cb4d318f9912be5f944ac93cb12ba24bcd3185512d7e22a4c4e895f2fca25649e5895d2172255c49785bf0aa25afc45494e112ca2584343996d2b0265049f985172a02258c01d81f12d193e664b48f9920a553864af97e512b225549e5895d125e698c2a894e131395afe4af97e512b24f2c4ae89612172255c01d85bf0aa25fac343892f31ca4cb4d3195010cda5afcb6b973f125e16fc343855123aa53a4479989d221a578c7be88ad0d6e5f5485b573f92be5f944ac895527962574343892f0aa265b42df950112c6258416d991b04fe5cfcd1e56d792c2258cb6b8954a3df47bc8bb56bf9ada259c5ff93cb12be5f945c0895d12b242e4b5f8ebd346e602c64491a117a616fc2a88e6f15d62554a32946b27fa5aac4b0969929962c04343892f32da255cbf5950112c6475401d8b6f2346259466d82db29c25bbc91b991b3326356c5de80dd347a5cbc64e973f2df650bc0e6826d34026084bc294e31a063bc49909083258e4beccd997f5304953864af97e512b24f2c4ae90b912c61a1c2df89612a025facc8d807300e2538270ecbd312ba5f34d008e1d1d5a3f2ab46d68d0e42426480a85e7296940fe493903ea797257c9e589691256172c7c99224a7974f2c4b089552696258a928c8f324a14d9e4ab88f32caa22349b393c0b3273f645ff99932cd2595c57553cba7964fec7e2922512c6694e4b0895f2fca2564497855134a665b434294310076564aa18c9592862255aac9c92f207e1c844548551333e23cc84287d52b265ff47d6966b2faa43bcaff5a5392be5f944ac95810f3a694a9e5d3fb23ce25544b096d712c541f6d368fe59fca655483e509f8456427a9fdc96312c207bc4b0895f2fca256491293fb12ce4f2c4b483c128f200ec4b1892f0aa225543908fc52f0e5cacb2585bf0b8e172450195ff05a63c8c1e983d72e82) (q (ReplayFast.packedGroup 6 0x663c7ad9b04ae5b35accda81292e594dc64a9866b094e4dc44b299110e421eac23f915533ce4e4c1ad81f125ce23ccc6d97252ef6460c7b098b11fe225744aa81b105ce5d12b92c95312b24fbc9b8972512ba52842e4866b094e2594c88939322aa11fcb7c8f3d0e421eaccf3835b03e24b9ca2988f331b64dbcbbd91832e06475c7b0823b0532459498d91bca6e3679c8d483db26e24554cf3939306b6254c253866b27de46a40f893c9259211fcb7c8e7d21b2255412982cb2b7e5dfc05380a5263609f4af952c9a6e2254c25393ef0aa219ac9c999e7259262344ae91a921b25a7c4aa93c9115245540f887d52ec6094c16595bf207e02941a6936d1cfe3d6c7c59518a07f4f2481f895323f2129c9f785510cd663348eb86852942172490b87d51cd267b457493d325a662345ff9a7117023b5cc0596531912532c66d8b0112aa677c5b7940135fe635ccf399d521e246a44ae916525664b2486c969f1ad62f548aa835b03e2468c12982cb2b7e5d5c8c394df1ab6029473295f321fe0ed49cb99bb177a518467797c330625d3cce893e733364c8498f92fb2a765c1496593289f173e2cbd258cda2aa679c8d498cd06160c34d828954a6e346a4cf383db33ce4e4c4ac915523526334186830b360a25529c9d1a933ce0f6c4ab8953094e4fbccf393c927264dc44ab99df27914e4e4b2847f0f561c849c995672b962564454903f2d825e2cc6886852af61fb43e38f3927b54dc64ab8953094e4fbc9b8895912a6129c4ab93ef2352679c8aa90cf2d82485c2e499672bfe5044c688f5b12aa5274d825371a1ce25729f7c95f27de4dc4caa91a922aa679c0f893c912a624bc8528f8923725dc424f84a312ca098412e825f12aa5d4c1738f59061a46c4c36975b315261a2852c92f22aa679c0f8937127de42944aa82e712ca1dc44a9847932aa46a497388f3355a029405390ff2ffe098412e975b31fe626abffd9e722aa07c49b893ef214a5ffc4ac8955125e254c23c89650ee246a4173995511e66ab405280a721fe3a8c75593c91d5268544ae8925123e2174433866b2ed25b1c862938521ea388477493dd35066214b8957ff925e4554cf3937132aa46a4c66830b061a5ffc4aa50a5925e65548d49155214a618a9f7c95f23524dc49f79035203e5b344ac895505ce249448f89530cd63a94cf3887110ba21bc433885112ca11fc8aa835b32aa07c49e492e711e64214c0994c72b5e5d34d6b895d2c6246c4bb480a5014e098412e96af21fe40649a1835531364e14a28965d33ee4ad4419924321d66472b66d1a926e2407ccf3915532aa6334185830d2ffe255280fc92f12bd40d6cf3885127de259481a93c8b37766ec80f96ccaea74554cf381f12ea638ecb579756a7df257ccf39155235224bc9a08954aeff254c23f866b0f565d3447993c92efe4fbcc355371b2aa679c9e4895312ae21bc438937123ce65548d49155206224bc4af5031a14a618a8f3c96523ce257cab389592062657424f84a326ce531acaec95512be4f244b2895733ce559c4ac91a912a619dc23c90311ffe4e2c9e4895324be65729b8d9e710e221444a989570cee4f249b899e723524554d86892f12bd6c369a08954a6e325944af956712b24dc481a4fffa2aa679c0f8895304c23ffc20f9b0ca3cf24bc4af56d592ca23cc8d4915533ce07c44a98f53202a588435e82612da96c161299b04aa3354649e451a992be25548d489690b96254c33593c9120645543f591e7279a24acb369877308d46a64b493c91cfa2592a5cd6df301252e48d480d9309d6816d02895f2fca25644ae85bf2796698c4b19a0512be5f944ac895d0d0e16fc2a8892f23aa3b6c4aa99a32a01698e2a886e7125e698c9968e22b33b4f2c4af97e5333954064af85bf2fca256434385512a0219b449798e5265a42e44ab97eb34c64f2c37392d9221a578c01d967d23dd6816d02872112be4f2c84e892f0f4e5714bf2895912aa1b9c2a89889212e651c7c197fd11161afc47996f70fc6259c4b19603115a54b41e082e72c7e5d84cb6982701361f1c94e91650d0a647c2c2963d12ea4df4b1c95ef234e3dac81d999124c60694c8680dd305a4a2415890df200a074c8fa5a05b40a0ac415a82a9275e336c4b2895f2fca2e044ac909d160266f4ba3895528ca24bc9e586e70aa262245ff8d5b212e651cbfe9ab911165bdcae989671ada1f8c4b18c9d1c4e22b4575952d2a2265145de976132da609cc899a6917aa1a142c299af3016581ccc099ed19de6024c6b931725f64bfc7a28fe534da4bd4b8297f519ee5f4c7058b6f26ca65c29d7c95f2fca25649e5909d275d6b564af892f0dce6b54a065a0592ca257cbf28959213a255449793cb0dce154484b93af1f06259c4b19a0502f2607284ed09d12a95286a50895eaf5f2c04ba3509d92be5f944ac8551213a25949e587210d7e58e43b597af26625cd44af9ab90f4e6204bf28959240640fc84298e72832434ca9693ad2eea4d44286915724f25a2c452863512e9480e84e89652796257cbf289593102480c99887212f5e1afcb1c896312ce0dcc17e88f30d7e257cd5c87a707b6080c373892f32da12b488697a11df6555c1aa967f286b5abccdd529d94361afc479929ca13b668c4b15419a10a5062901d8812796257cbf2895912ae14e4a1d92032796) (ReplayFast.packedGroup 6 0x53dc4ac97e512b552e66be94b91dde4584a7654f7a9ee256cd02994712ca094ccf382cf2a42679c04d8954aa434f144b1594792b653dc4b2895f328e25743438bd32a42222ccaa93a91ada32744b185511ab62ffc12999e719b65f94d0295d30b7e4684a69958917023464575981516de5ebcaa39a8d12aa2c04ca29ab328ca66bcb50984730164374c048c8722a65b6c9fe9aff285e435cc0390493145651e4ad99e7328e026c4aa5947a9ee68144b2895f2a42222ccaa93a912ce0f044b1855107ae0f4c12999e7328e4d8c4aa9a3105ce658cc9e88792a660424b019161213e4a2aca3d4f712ca5484caa825333ce651cd188954a1af336c86b92211de25e14af492faab135f94ac48958ac7758ecaab54f792b653dc4af55f5abea257aa90d3cb12b54bee97d9520a2ab45549df89609dc74f2c77197b6ab0f561c9e5592b8f7264aa74dce9b1d3e4942a5bd3cb296e5edabd7d7e52f5d6516ca297b6ab8b57147a29306b54f1e9cd535073a0e6633c7b25807b00e633cd685a69b4d2256a86dd0db2795685ed0b93caaff35fe49e55a85b50a5762ab5d56b27955226a448962adcb5b948498968aba7574c9e557e7afce4f2abe0d7c127954bd616799e6b347668cab353d5a7aa4f2abddd7bb27955dbebb793caab3b56749e554d3a9a65eda973d2e7279550eea1d93cab3a7674c9e55403a80625a2c83d90727954bb61309a649e57559c04d8954b097612c9894fe5b0664bfe97f98171e8a4f9c7f295e91e564bb2b82cd6d12ce33644b28d5b2e0a4c0c7a28fe525da4bd4d668d7d1afe50aca11833935564c4aa90d7052aaf4bfc7a292f52b8b4bb47f25335afca256ad36c26134c93e1e5de895b2fca2e047c353cba7965eda976d2ed319e69b2becd8cf2fb13d16c678f44a4b7633c92d560bac1625a2bccd8cf2f314a5ec679296a3531f7c4b4514591c625a2c67c95b319e45144b0895f2fca2564cf391a9266a24ac16789652b8a239439285cb0aa259fc3ef91b72aae469a8d4d1a912be24ac4aa97e512b215444b1952105ce49ccb07514592c6633ccf391a926962552a90d8cf33ce026c4aa51a9b40a256a989ccef233a4c4ac67c9552ace257cc678965235254844ae58cfb346258a8d4c95b2352633c4b3895f0b9624ac8a251a9aace25944b199a312a96816d0297b6b19f559c4b198cf2352670c4ab98dd12a9633e4b299a312a963764b183db0fbe559cc6e98cf2ca25abc4b090191116530482b50e7aca24062ce1c96307b6559c8d48955319e670c4ad51a9aace68144ad513392ca1db489951ff92be47fca7b895aa3ff47fcd02895aa3ff5edc4ad50a1a6c642828a6c955160251948a65467925225a29dfd3bf28ce47fad42c2610e424f12806c9590b363b1480657e5afca5edabb6d6c5278655645df976d2fca2e02a49cb6f2925534ea699a8512b15f96bf2895eaacf256cbdbc96312be254cbdb896508fe467466c956733ce46a487383db1a3219ac9f7915503e24f2457490f125ce42148b988f319125dc47e1895d17aa5d7cb5d8ea91d561dc489e925f12aa2ffc17392f9160233bcd568b8127a64e5486e94d1014e3b5cadd98b9303e6bfc9f395e91ef65cb492f8ae92352439cbdb896522aa679c0f893c92ace42144a996bb0cd60f6cbb8895525f24f4c7548eab227a2e049f78fc3160253445ff8bd521ba607c9738c8919b2468cbe68c9d285d5cb6b968965233a346467b95a725fe61fc8548d5b2845497ebdb89652d761dc44a9915533ce07c48d490e707b64f24ab390852ee211fc33593ef12ae497c4aa8fff1fea5e92b5dd56712a64554cf381f12352439c1ed97b727924214bb8866b27de3f0c4ae89652d76473c4aa9753286a46a487395672f6e2594b5d895322aa679c0f883db27924214bb893ef0cd62554ba999eb2ace254c8aa99e703e246a487383db2f6e4f24842977127de154433589652d76475c3458955239e0d6c3ea88f325ce11fc280888d20f63ffc9b596212f36204cc2c963134a967ae173855123ae1a2c342975f0faa22a4479847f33d65b54ba696310f7e46c4bb49851014e0294130825d2d5e5ad480c975b260a3de492193852a4950d6a1a99b4aea7679c1ed830b061a5d4a97cc2e733ce0f6c8aa92f92eaa383487f56bba7921f5447989530cd6255cb5d91312eb15dc6bb8826112aa0b9cbc657b7b3ce46a487397b722a9559ecf391a921ce0f6c8aa89592ace46a48aa99e721ce4d044aa556792ca559c97c895706160c34ba98954a1cf46a4cf383db21ce2ba487d916f319a4f4c4a993711d563aa489e8b81094e4fbcc46895d160253445ff8bd52772607c76b980b2792594c64496ab2716485ca918b6f21e24b4cd38960733ce19acbaf96f52d3e35ac8aa835b1d4641948668f5f03e2468c16594df1ab6538c967922119de2ef47979785332a5d3c97d99a72fe64bfc67b970526524b2c64e92c2a2df46a4cf383db12b2255487399e722aa0d6c87d91a903e245bc185830d3609439e4a984a726e24e2c9e4895721ce4214a9150e7a352679c1ed895712b2254c25393ef21f64dc44aa938b33ce439cb60895d32ce527489c50fb92a64dc423c89650ee21eac39090faa7171ce49c5513992a6129c9f791a922aa44e43c589552822663a89cc95326e211e425393ef2352455489c8955331f)))) (q (q (ReplayFast.packedGroup 6 0x3ec46b68cef29ee467466c964517fe559c969895b177a5f94ae98b8115d66934a889afcac8b257cc6a91ff1a325764b22942d1eea4bfa754cea912be6354caa825317fe559c4ad8bbd2fca574c8f58b8115d64fe4bdb9afd160246fc8cb4ea992c647fcab3903301362552a44cc9d190e2ffcc89980b2db66354a7b919d19de258c8ff8d192ace5224ada8ea92a7a51ecab38c9d17fe644cc0596792cbe3aac7518c871f0e50ac57592d325c23f744af98d523fe3464a7b919d19de5b6ca4495b51d5254f412982cf285e25844458fb11ada259c4b195d932aa0f5c1e9895b23d6419485089551602026ccb181ff040a5cbcc9e9515268654ccc0492f1252e0cb4745572faace026cc6a94f712b623ccbf28bbd233a33bc4af8fb11ada259c64391ff1a3257645ff895d17a616fcb9794b92df551ee819809b12a94286129895f31aa15447d889672ace4284d188954acf3257cc6a91ff1a3233bc6438ea91f6235b4aec96df2cf150ae64e8bff3226602cc6a91ff1a3253dc8ce8cef190e5b6ca4495b51d5254f4a1595d312b550ae4b191ff2ace40cc04d8954acf359e492d553d990e50bc67798d512c23ec46b691ff1a32336496f953d31aa3ec46b6896323fe3464aab93031afa35fca15942328f66242cf1d4f712c21eec74c99e29d536354677895f12c23ec46b68c8712c647fc68c95d91d5250acc19925ab2273e1cc8993d32fca256ac89cbbd32253c56ab28f15296e0afac25d3fd30954c0e9819acd2b8963564b198d504a62594d368f2b340a5b944ac82032ace2554a95934b12c244cc479895aa267259435f947712be44cca0597a712b56356d02956731aa2552795cf2b2d5e559cd0298d512a95b96bf2895ab40b68144ad4f2b9e565f944ad4f2b9e565b944b382fd334625941ed956712b64f2c4b19a05040651bcb4896090d7e4f547ac81792a6645d49bd8ee32a5625529eac3db2dca259c17e895b12c651bcb48895f12b21544cd189652c124f544ad8963340a439c4aa53d592ae4f54a1d86692f825f9ab72c9632ace080c4aa91ff2a56635412e825f26960f6c04d99a312ca0b9cb72895b2fca5fe447997bb342e3e3acd1c96333462552795cf2b12b25f944ad4f2b92c63cac17389549e57258c4af83db12b668141019567231a69b479582bb1d232574748999ca1cf559c87398d49da33b447644f8f9ea6559c1ed896105ce080c04d9aa70d7e25644af855111163b147c795351eb23b8c4ad4f8f92c21afc7c7895912ae589ca1c8429201a19cc332924b0d161c5c7d0871b2fde1dbc8d34ec99d924552bd3c9570a72255c3349626abb357644ab97a70a8a46a4b0557a7af4e259ca7b95d912ae641c4ad525ba4b6655495257a7abb2255c446854529ee5e9c4b086bf35aa249448f979925da094c4ad866911e655ac23b90db1e2d5e66bd3979929ee258435f964b2bb2255ccee94f6af335e64aec895729ee3a6c4ad5799b5aa6554a7b97a712c21afcaec89572f32441c4ad866933a65b24ade956ab3bb256ccee8669335d6b56d6a97a722da258caec99e712aa25844ab85452dee2234a7b96312a56559443c895b2fca674c9e096c912b215d4997516d92b657644ab888d2f4e53dc4b086bf22da1514b7b866911e65b24cee956ab5ab57644ab9ad512b55e9e4ad99e72f4e2552cd7c8f32ad55e9e4b19a05269557664ad95d912aa679cbf289590aa25e9c2df8687335e3364ba359afb40a026c4b19033335e19aca6a5747afca25646ad8bff25ae57644aa9a0533ce258c9a58c871fba4f2c580974717023af468c949b2b2a57d49738aeb2a222ef4c899a693016581cc6b95b5190e3ec4677959535fe4f9caf49705193a50babd3cbff25ae57644aa9a0533ce258c9a58c871fba3ec46b68d1916025f94ba38b812f4e33bca4d959517aa3b5cc0594cb2bea3364add968332aa356c97395b515d66a3ca888bbd2fb15a0eaec895533ce57d466c8d5b12aa679caec9a050136258c4ae968322ca5f944ac855132da4d2c6438bff25ae3f745c08b012e8e3b5cc0594cb27963ec468c8cef2b2a53dcadd95b511161afc47996f71dda3274b3494c7335d59a65ff97e517025d1c76b980b2db62f54d028d1912b2258c9e58cef293656549738aeb351e5edcb349084abeb681404d97e512b2258c81995d3335d5766a7b95d92bea256a952d2a520e5648ebf2992312b13bb62e38eed2d394216a1793e72bd25c127d8cfb112b25f944ad58d7b5fe635a7d8c9550faa257c2a889631f6222a4a7b99e712b64f2cd0290852c36449cab287272d5654aa978d4f71eea46749788f2f2c753ec6a7b8fb112bd5aae23b94b6adf75beca6596ab285e615caee963aa0e750bc83952d7afca2e0496b5197a32e524a8bbd1772edd6a3e5ff97e517026a3c4ac57b7afca2e04a8897b6b14b4bc4c52919d31f558eeada963ab5ab5f949e58959340a6b544b454f7a9ee2564bf2895aa9ef53dc4ab8eef25ea500c4ad5891b12266dcbe752f59dde4bd4caa958712b54bd697a8eef34ca57d44ad52f5a9ee255c4b28eef25ea46a444694f328ce1e7488b54f39f124f144b14eef92be3bbc497896532aa679c4aa94f312c53bbe777895f29ee2594129895b23d7255c2a2888d33ce4f2cce993c10cd25bdcb6491eb12aa15d4d1888789ddf2564bf2895aa9ef) (q (ReplayFast.packedGroup 5 0x3a742448ed52502255478482e712b664ac78a86212b3a5b4a8fbc96112be63542a899551f62259c7c383c112ba648c4ad512792be63544b08fb112ce3e1c1e0895d0d0e58142a894f70d7e222c4b191ff2ace449c8fb995513925bdc43c91b72aca1bac2ea84890e4e5684a078ed512aa68c4a959477273e3b1487651f7a24e257cc6a89611f62259c7c383c112ba1a1cb02855129ee1afc445896323fe559c4aa809b05ce61cc8fb895b11e616fc9d5957329d25f047a98ebf2d9e66e47578eb52ffa57f49da948b124a4d7aa11d313284547de4b091f71d8a5594d53512792aa2ffc64398d512be25847d889671f0e0f045e994f7224e69b496991111fba15443f091b7124a247ccaa87e31e9e5b3ca0e8c9d12ba1a1cb02919d19de1afc4458d6d12c647fc68c95d92ace026c173987319b2256cbf291a10b7e5fe4ce993ab24ee2e049e9929330665fdc3d98ebd35663b44975980b1ea656ecb6d99b9302e41fc9f38b6f28465db4c255a6db1aa50744af89611f62259c7c383c10aa2222c4b191ff2ace69b4caa88792aca2554a958e9112b569b6c6a94f712be25847d889671f0e0f044ae96050baa1a1c244940f0aa21afc445896323fe559c4aa809b05ce61cc4ad97e511e64a4c76897c0a24f50744af98d512c21544445887b12aa258cab3895f31aa47fc7d889671f0e0f04ab2952b1d22256aa0ed8d512be25847d889671f0e0f044ae96050aa253dc393941d224e257cc6a89610aa253dc3938723236e6554d368c9d1f62259c7c383c1233a33bc643896323fe2ffcab38865221a4b4c8888fdd231a27044aa809b30e66a1466c938316de5b14cf89ab33016532cb6d95bb1fca5fe44ad4fe5b1aa257c4b094f7233a33bc4b191ff1a325764c19981727ce57a47bd8d5b1fc9449e89385d3215d46368c682e712a950764af98d512c21544a7b87270e4646dccaa9a6d12c647fcab3941d193a258c4b0895f31aa57647d889671f0e0f044ae848730662ffc6438b01299e44447ee92eb12aa559c04d94f70e4e15448ce8cef23fe3464ab297fd312e65545759033229a3364cf89ab32b76602cb6d981727ce57a47bd8d5b1fc946de44591b70fc6573aa11d8d523fe3464af48f7b304a356ca1193029f0f2ffc6438f8725b63f74c89980b2996356ca4452dba5b64b5c5df5489a9124cd49e95489a9123aa4ada8aeb25ce256aadad56712c233bcc6a94f7233a32746438bff3226602cb6d94891d5233648ff8d192b7656d47f2965f2ba63ec46b6964512b6258c8ff8bff2ace5f94bfc8b81177a026ca4c9afc9fcb63544af8fb11ada258c8ff8d192bb25b7c7f255d3b1aa) (ReplayFast.packedGroup 4 0x257c7d88967078225744b195d93066532499c5517b1aa257c7d889671f0e0f044ae95170b7e256aa8bccd931aa2584caa86eb29ee545cb62895f1f62259c7c383c11d2e3a64d5b8eb10d7e222c9d0895d0d0e58142a891d9281e4a044ad90151fa55b7ec6a895f1f62259c7c383c112ba16fc4ad56c599de6354a7b919d17fe321c4af89611f62259c7c383c132aa3a5ccf18aeb25a644447ee8b6f2d8a67c4d59980b22a656ec64e96db12ae257434396051ada258c8ff8d192bb2559c24396df30662554c0b946527ce57a47bd9557304a4c4c4ad85bf27563872caad8d512be3ec44b38f8707822574caa85bf12b56556caa98d5224e32744af89611f62259c7c383c112ba1a1c5e996050aa233bca7b888b190e258caec8bff2ace606442d941515d64b4c8888fdd229a256ccf89ab32fca46849d59573301660ccb6d9153314a33bcc6a8fb11ada321c4b191ff1a3253dc5ff956712aa2c04a3282e730e6437466c93fd285e4b7cbe69422a82b258435f94152e9612ec8ec5819b2aa635489388a3115a257c4b08fb112ce3e1c1e0895d12c647fcab398192066256c2a894f7325623ccb3f917732456556c6a9127114622b44af89611f62259c7c383c112ba1a1cb02855129ee1afc445896323fe65544e496f72b4256647c494d523ee))) (q (ReplayFast.packedGroup 3 0x551c4aa96a13012356c92d53c584a6559c167896323fe4f1404d89549d33545cb6f825331aa655474b8e9912be3ec44b38f8707822574343855129ee258c8ff9567356e3ac4a3f91632da22552ce9d9d312b5545ec6a895f1f62259c7c383c112ba16fc4ad56dfadbe635489388a312be25847d889671f0e0f044ae88ad29ee545c3dc87b3233633645ff8c8732aa3a5ccf18aeb25a644447ee8c9d0d0e4674677896323fe3464ab3914d33e26accc0596db22a656ecc19981727ce57a47bd960527fa50bcb82560587822f4cb02895f31aa5764ab393c3177e5f94ab999d317025fdca889558b0676354a7b87b30f72) (q (ReplayFast.packedGroup 2 0x62648ffd1ff12c6559ccaa934b12a96556caa89592fca256acaac95f32aa674c5ff8c8731aa257c4b08fb112ce3e1c1e099551d2e678c57592d322223f74ab391272a2e4534cf89ab33016454cb6f88a3115a32744ae86870aa233bc6b691ff1a325764a7b8e990f721eccc19919b2c0a4ff49e294d5302a) (ReplayFast.packedGroup 1 0x257c8d491ff12b662648a291f0a3ff47fcd0c51f1a3fe47c28d4d1ff235145168ff9144b133)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000000004000000000000010084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000000004000000000000010084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000000004000000000000010084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 100, 158, 206, 215, 229, 235] 0x82000804000000000004000000000000010084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

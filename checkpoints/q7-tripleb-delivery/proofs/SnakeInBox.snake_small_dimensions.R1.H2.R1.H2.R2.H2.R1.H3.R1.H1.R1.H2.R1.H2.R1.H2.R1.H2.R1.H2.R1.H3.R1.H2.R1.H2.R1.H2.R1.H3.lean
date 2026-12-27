import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xbe15c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xff5f725e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x120890)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x114e2226a)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe3dc037e)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10a60d418)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd85a9248)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13ee76282)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb956b236)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x12363f272)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf15db256)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19623445883) (leaf 0x15e6b5568)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 25 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4b817) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd159b244)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xb155b2b4)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11b62f26e)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3344e88d)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10fe18268)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdedb624c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x146685286)) (leaf 0x1f63cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11e88c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13c848)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1656c3298)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae2644b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xcd593242)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13f8ce)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ea3946a8c5)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x14785e)) (leaf 0x1f23dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10d613266)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xdbdb035e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x14267d4f8)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x126e46274)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xf55e3258)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x161ebc296)) (leaf 0x6704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x132834)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd4da2246)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13b66f280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb5563234)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11f637270)) (leaf 0x1ee37c6b857))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xeddd4254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15aeae292)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14227c4e89b)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x111e1c436)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe0dba372)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14968b514)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d8ca)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xba16c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x150870))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13466127c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13683c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1288a0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14f69728c)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762744d81b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1338b6)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12581a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1428d4)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbc5712e0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x125643274)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x12c8a8)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1622bc1882f)) (.fork (leaf 0x13225c4a889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x105e04406)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd2d9e33a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13a66d280)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1388c0)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12a824)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x149862)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba3544e895)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdfdb836e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x148689288)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xda19422825) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xfb5ef25c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14d8ea)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15a29416825)) (.fork (leaf 0x16e27c4b893) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1035ff260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc6b8d3)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13783e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe7dc838e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x153ea028e)) (leaf 0x1fe3dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e440879)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x10e615266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdcdb2362)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x144e82286)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc05792f0)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x128e4a276)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xf75e725a)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14c868)) (leaf 0x7506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 34 4 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10960b414)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xd65a5348)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x10216d) (leaf 0x141852)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11b806)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12163b272)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12b826)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15d6b3294)) (leaf 0x2023fc7d8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da394568a5)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x113e2026a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe2dbe37a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x14be9028a)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758730c)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12f8ae)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 10 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2744c895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xffdf825e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec578ab)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11562326a)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe45c1380)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x14685c)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x10ae0e41a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd95ab248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13f6774ec)) (leaf 0x1fe3bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0xba56d236)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a8c4)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0xf25dd256)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x15eeb656a)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 40 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xde1ac1782b)) (.fork (leaf 0x10d197) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x105603262)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd1d9c336)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x140850)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11c63126e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xeadce252)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f88f)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x110619430)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xdf5b736c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x144858)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc357f23c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12be50278)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12e8ac)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x165ec4298)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe260)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xce595242)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11862926c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x152e9e28e)) (leaf 0x1f23dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xee1cc33863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10de14266)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdc5b1360)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x142e7e4fa)) (leaf 0x1f63dc798d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbf57723a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13b8c6)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x12d82a)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1626bd296)) (leaf 0x72064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x108e0a264)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd5da4246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13be70280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb6565234)) (leaf 0x10e1a5)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x139842)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xee5d53a8)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14a864)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec4f89b)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1358ba)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x149e8c516)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12fe5827a)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14e86c)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 17 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2744a815) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1308b0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121812)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba354668c5)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x116e2626c)) (leaf 0x10f1d3))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0xe65c5250)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x15069928c)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ce12266)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xdb5af24a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284)) (leaf 0x1f63dc7a8f3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbd5732e4)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x125e44274)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1616bb296)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x106e06262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x123896)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13ae6e280)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4561234)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11e635270)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xecdd2254)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x159eac292)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be35c4f897)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe05b9370)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148e8a512)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16228448889) (leaf 0x168eca29a)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xee19c1b827)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x103e00260)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122894)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x137e6827e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc738e3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1298a2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x134838)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdd5b3364)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x145e84286)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc157b2f4)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x129e4c276)) (leaf 0x2023846f8a1))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xf85e925a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x164ec2298)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xde1ac2784b)) (.fork (leaf 0x13e2744d893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x109e0c416)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x124898)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13de74282)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb8569236)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12263d272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xf05d9256)) (leaf 0x17a2ec5583b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15deb4566)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2dc578a7)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11462126a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe35bf37c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc8589310)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13e84c)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xfedf625e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xff5f73ec)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xc9d8c240)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1622bc568ab)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x114e22442)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe45c124e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10ae0e264)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd8daa248)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13f677282)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0xb9d6c236)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13a844)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf1ddc256)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15eeb6294)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xda1ac1682b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1318b2)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c244)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1386694d0)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb1d5c2b6)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11be3026e)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xea5cd252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x156ea6290)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3345688d)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x110619268)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x146685508)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc2d7e23c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12e82c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1656c3584)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1422741081d)) (.fork (leaf 0x16e27c4c897) (leaf 0x151872))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1025fd3f8)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcdd94242)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13666527e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee39c6b8c7)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x117e2826c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe75c7250)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1478de)) (leaf 0x1f23dc798d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xde1ac33863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2b5))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613424)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xdc5b124a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x142e7e284)) (leaf 0x1f63dc798e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x11d88a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13b846)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0xf5de4258)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x161ebc576)) (leaf 0x6a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xea1942a845)) (.fork (leaf 0x1722644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1328b4)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd55a3246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13b66f4dc)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5d64234)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11fe38270)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xee5d5254)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x15b6af292)) (leaf 0x2023f47d8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17a2ec4e89b)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13583a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12781e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12f65727a)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xfcdf225c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x130830)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcbd9031e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1346614c0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xe5dc4250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14fe9828c)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10c611266)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x12589a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14167b284)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbcd722e2)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x125643484)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xf3de0258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x160eba296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x106605262)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123816)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13a66d4d8)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11a804)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11de34270)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x12a8a4)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1498e2)) (leaf 0x1fe3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2dc4f897)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11161b268)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe05b924c)) (leaf 0x16a2cc49833)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x148e8a288)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12d653278)) (leaf 0x1e639471863))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfb5ef3dc)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1686c929a)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 73, 25] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1035ff3fc)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122814)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728e3)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1378be)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x129822)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023f44087d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10e615428)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdd5b324a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x145683286)) (leaf 0x1f63cc718d3)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc0d7a2f2)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x103163) (leaf 0x12964b276)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xf7de825a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x14c8e8)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22e44c889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x109e0c264)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x124818)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1418d2)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb7d68236)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x121e3c272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x12b8a6)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15deb4294)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3945a8a5)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x113e2043e)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe35bf24e)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x102175) (leaf 0x14c69128a)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc7d8830e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13165b27a)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x133e604be)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x115623444)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x128820)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1468dc)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x133836)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd9dac248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x142854)) (leaf 0x1de39c5786f)))) (.fork (.fork (.fork (.fork (leaf 0x104127) (leaf 0xbbd702de)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xe619431843) (leaf 0x124e42274)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14b866)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 1 (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1622b41882d)) (.fork (leaf 0x110197) (leaf 0x153876))) (.fork (.fork (leaf 0xe615429843) (leaf 0x105e04262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd259d338)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1408d0)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x138840)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x157ea8290)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17a2d44e895)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x110e1a268)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xdfdb824c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1448d8)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f2fc)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c651278)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14224446889) (leaf 0x165ec4586)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x102dfe3fa)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xced96242)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe7dc8250)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x15369f28e)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10de14426)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdcdb224a)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1438d6)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128649276)) (leaf 0x3bc3f8700df1b43586705e))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x12d8aa)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x1626bd578)) (leaf 0x73066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 3 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x15587a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10960b264)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xd5da4346)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13be704de)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6d66234)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeedd63aa)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14a8e4)) (leaf 0x2023fc7d8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d4568a5)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11361f26a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1458da)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc758723e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13065927a)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12f82e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x14e8ec)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x13e2644b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x101dfc260)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121892)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x134e624c2)) (leaf 0x1ee39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da394668c5)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11762726c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe65c5388)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x150e9a28c)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0xda1ac32863)) (.fork (leaf 0x17627c4d81b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12422)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xdbdb024a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x14267d284)) (leaf 0x1f63d4798e3)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbdd742e6)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x126645274)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf4de2258)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1616bb574)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644b889) (leaf 0x154878))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x107607262)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd45a1246)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13ae6e4da)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb4d62234)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11ee36270)) (leaf 0x1be35c63857))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xed5d3254)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x15a6ad292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c5b897)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x111e1c268)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe0dba24c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14968b288)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13d84a)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xfbdf03de)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x168eca592)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x152874))) (.fork (.fork (leaf 0xb615429843) (leaf 0x103e003fe)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd0d9a244)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x137e684ce)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xb0d5a2b2)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11ae2e26e)) (leaf 0x1be3646b857))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe95cb252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x63e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1348b8)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12681c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x145e84506)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x11e80c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a64d276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x164ec2582)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(finish h)⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x15687c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10a60d264)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd7da8248)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13e675282)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xb8d6a236)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x122e3e272)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xf0dda256)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15e6b5294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c578a7)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x114621440)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe3dc024e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x120810)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x132e5e27c)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfedf63ea)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14f86e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x387e6278c5e9b8b37145604e1d9b8a2afa70dcdc5157938666e28aba9c2f371455c4d979b2e274a70acd9713a1384e6cb89ce9c23365c4e64e0f9b2e272a6c9cd93138938366c989c29c17364c4e04e099b2626fa703cd93137936666cc89a69c0b36644d24e039b32268a700cd99134137fe6cc899e9bfb36d44cb4dfb9b4225126fccda1128537de6d089409beb368449f4df39b5a248a6d3cda7122537c66d389109b5336a44824d9d9b52240a675c8f519d636744734def99d6238a6f6c7c50c8137ae3e084b29bd31f142114de78f86030a6f2c7c30181378e3e1804c9bc31f0c0254ddf83c60c926eec68505520a0a6edc293050937661178d6e9baf1f2419f83490fae375625d85349ba71f4419f8dd183a207fa6e7c53b094e142a6e6c48b091a1f9a6e5c6310e4219626e4cad315aa371e0e987d09b8b2ad46be8ab69b8726a425789aa9b83043c3e44dbf8f86365405f4dbd923624746ddc40d0f9536e6210806d0f9936664cd8d7b1339364e4dc89bb1b2b365426384c90f9a02f43eb4d958f9202e405d87cd09961f5a6d1c9a9103226aa6cfc9d513ae366e07180f10f8e13a43e44d97938e360c4e44da5889202243e74db39312261c409895e9b6f02644b94db59b6a260c4b98dab1b6a36bc6d089831b6e24d44a289571b6a36846d689831b6e26144b5896d12be254c4a18db3126536ae4a48811129536de4b9892b100624b26dacdb51b6e36844a38daf127236ac4948da7123236946cb8d9b1b3e368c6ca8d9318ba316c4544d939b2622da6cacd951189368e6d188ce9b3f367c46e4d9b9b3623b26cbcd9711f936966d2890a9b6f36846d78dad1b4e36a44ad895d1296251449a8937125a249448989051b6e36746cc88e511ce238446a8ced11a536de47a846d11e136d66d08daf1b5a25bc4b8895f1b62255c4a289371b67248c48d87ff123936c64af89491016252a675cceb11a235dc4694ceb9b3223526d0c93b1b0224f26d7cdad1b56249a6d6cdad1b5e36846ce8d9911ee23e447888e511ce238446a8ceb11a536be6d489069b5b369c48a4dab9b5636a46d289089b57369c48b4da991fe35fc4804da7921a35e44874da59b2e368447d4d979b36365c4754d9b9b3e366c46d4d9f9b46367c4664da39b46369462d8c59114d36966c988b49b4736544614da19b2e36744744d979b36365c46c4d9b9b3e366c4654d9f9b3e368462c8c57114936866c988b29b3f36544604d9d9b2e366446b4d979b36365c4644d9b9b36367462b8c55114536766c988b09b37365445f4d999b2e231c6cc8d9b18a6314444f4d9b9b2622b26cccd951175365e6cb8d9918aa314c4504d999b2622ba6cbc8bd1b2b1f0c45c4d938f7e22aa6c8c00910ba002a6c7c00910b6002a6c6c00910b2002a6c5c00910ae002a6c4c0091096002a6c3c0091062002a6c2c0050fee001a6c1c0050fea001a6c0c0050fe6001a6bfc0050fe2001a6bec0010fde000a6bdc0010fda000a6bcc0010fd6000a6bbc0010fd2000a6bac7c50f821f8a6b9c7c30f7e1f826b8c7c10f8a1f7a6b7c7bf0f861f726b6c7bb001535ae3dc800a9ad31edc0054d678f66002a6b2c7b10015358e3a4800a9ac31b740054d5f8db6002a6aec657000d356e32a80069ab3194c0034d578ca2001a6aac64f000d354e32680069aa3192c0034d4f8c92001a6a6c647000d352e32280069a93187c0014d478c3a000a6a2c61b0005350e30c80029a83185c0014d3f8c2a000a69ec613000534ee26f80069a7313740034d3789b6001a69ac4d9000d34ce26b80069a6313540034d2f89a6001a696c4d1000d34ae26780069a5313340034d278936000a692c4990005348e24b80029a4310ec0034d1f8872001a68ec437000d346e21a80069a3310cc0034d178862001a68ac42f000d344e21680069a2310ac0034d0f8852001a686c3f70005342e1fa80029a130fc40034d0787de001a682c3ed000d340e1f580069a030fa40034cff87ce001a67ec3e5000d33ee1f1800699f30f840034cf787be001a67ac3c7000533ce1e2800299e30f0c0014cef8782000a676c3bf000533ae1de800299d3001c1dd800499cf001c1dc800499cb001c1db800499c7001c1da800499c3001c1d9800499bf001c1d8800499bb000c1d7800099b7000c1d6800099b3000c1d5800099af000c1d4800099ab000c1d3800099a70e840044cd1873e0022667c39d001133361cb800899970e540044cc987260022663c351001133161a7800899870adc0044cc183ba001265fc1db000932f60ec80049977075c0024cb983aa001265bc1b5000132d60d98000996706c40004cb1835e0002657c1ad000132b60d58008995706a40044ca9834e0022653c0d1000932960678004994703340024ca18196001264fc0c90009327605080009937027c0004c99813a000264bc09b000132560398004992701c40024c9180de0012647c0630001323603080009917017c0004c8980ba0012643c05b0009321602c80049907015c0024c8180aa001263fc053000931f6014800098f7009c0004c79804a000263bc023000131d60028021000d31ce002801f000d31c6002801d000d31be002801b000d31b60028019000d31ae0008017000531a600080150005319e00080130005319600080110005318e000800f00053186000800d0005) (q (ReplayFast.packedGroup 6 0x2514499894312b225ac6db897e9bf337e44a98dfd1b66259a6fdcdfd1b6637ec4b589811b6a26626d1cf9713c13e8e4fa89f31f46278c6d189e49f4738144d98e0d1c2a36a67cb89de9c0b38146d48da713023e8c6fd896c9b5326546d3897b12e6264c4c48815130d369e7d1896912ce36c47d2cdf7129d3e8e6fb8df912a937de6fb8fa31f4a369c6d48fa119d53e966de89209f473e2c4984fa18fa23e8447883dd11dd3e863e488f1009223ba6c3caa71b0e2aa27cfcae11b0a2b8a7cec7d115de07dc5784f9b97223b145c94f999f321f545fb873f17e93e665fa8f3117ed3a6e74d8c211eae307a74dc7d51d3630847b08c1e9d373a6c3ed4df3987e363c6204d9f988e36446244dfb9bf225646fd8f8b1b5e24d26fccdf91b3e36f46f94d9f9f1624ca7cbc9d51f2e27546cf87cf09de275a7cbc7c713ae039c3ec4f9582b61f327c9c7cb0efe3e46256858a9f1f1f3426286050b413e36057811b022d3e2e4958db912593e261eb87bf00713e1e3e4810f1942044a7c2c7db0efe156c3b74f83839207c40db4f818d8e1b0c3f34f7f9afa079c0dd81b69efb16443e54f0f853a0a4c78784589ef72f641868bda9ef31a0c20083f89eef3d547bac43d087e35c27b9c7cb0f021632694c7cb1a5a34a42c64f719a1235d27b7c7d50dfe22443804f6d8d221f4a7b5c5890f9534ae3e48f2f1a5614ca7b4c0671ae53d9e52e8a5f0b6e1f2a7b2c7db0ece225c3b74dd9845637627b1c1630f99377e3ec833f1bbd3d861ba8f570fa93d7e1b387da9ebb182423a4f5b83a20bda7acc5090f8d366e6cd84ef0f9d3d5e3c687ca9eab11e47a18f53890635d27a8c087050d3d3e3ec833501ba0c727a6c7d5065e0b041764f4b86060c146b94f4985ae0b546b74f4786520ccc3f24f458cea19dc6ba4f4388f2344423a4f41824614643e44f3f8d261f4a79ec373057e0db279dc6fb0fa93ce624984950fcd3cde391871f0e3a1c846ba848f09221f9a79acbd90e4a2f6a799c6bf0d8235d2798c3310fb13cbe29787c89e5b1f64191883d06393a9e10d8ea69c5b38b418e4f2b94ba05ac52f4f2988021152793c54f0aa61f9a765c7c90fa23b2c1a38e9f03fe043c65d8f25994235ca791c79b0f3e1f5c72e87cc9e431f5c3e68ef7098a1e7472687109e3f309c1c88c289e2f1f3c2f98f169d37307c6108e9b0f061f4a78ec4c50fad3c2e19f8f0a9e371f3c303856f0bc13c662f985dc9e2f1f3c27284410c123a3a78ac81b02293c4e393872b0fcd3c462038ed90fa53c3e20387d29e1b080c3e84f099422289a783c485090e3b0a63cc02f18ee00b40188c791e0e3c22785c1d104153c263e38e751cee39e47848ed90fa53c2620587ca9e0f0a943e84f058f9e13942f24f038fb20b24780c33f1dd93bfe34d87d29dfb1d1c7774ec185763b0277dc7d905923be61a08eec9def1f3430784190ae63a4277ac1790f9d3bce18787e49ddf3bbc3ec4ef188c611b422b4eef8636213c18f4eb38fb20cfc7594dd7868e375a776c31b0fb13bae6878d1708f53ba66048d8b18153b9e41581789d071f3c0ca8e829dcb18fc3884ee396ca09dc5b34ee197b22f6c39787311ae93b7e6ba862f0d353b7610d83669db71dac44587709db30a1c42082829daf2d0c5a94d89973a36245cf4ec998563b2276ac22d05053b4e16483609da3210c1b44ecf8b461f32766c2bf06c53b2e3e8834704053a6674c8c349d933a646194ea39d461f4a763c71f0e3a1f9a762c2b50fa1396627184c11cb13b0e3cb87910fcd3b061b9836a9d7f1c5c3eb4eb59d6a11ea75ecd571ab619a275dc7c70a2e14742844eb98be6110422b4eb79a9635343344eb590ca11f2757c1c11d5d3ace15c831a9d631eac3cb860b0f793abe31c87d49d5b1f1c2848d310a0d3aae3eb8713113a1c5a6aacd1b1aaa35d2748ce910f993aa621e83f89d4f0dcc1b24d559aaa35643344ea58abe1272751c2511066094a6aacd1b1aa93a8627286010a7a14d274fc7c9068e393a74ecbd9060e2f6a74dcc1f06ee308274ccc2f1b1a30c274bc60f1d213a562bb85751ae13a4e72687669d231e7426285989d031a247404e8f8bbe222c2f24e8d88ea21c423b4e8b8ae615c46b84e898be6110422a4e87908a0a12742c4c50f913a0e3e7813f1cc93a063438d709cff04643e44e7d9a3a34cc6ba4e7b8a5e220c2984e7988aa21c42294e778da20a1a73ac5fb0f9539ce3e3850711061412738c7930f321f9a737c2ef10660bc2736c6c90da21f4c11082849aab35546ba4e6b94ba059452f4e698c6a1df437d4e6782f61f3a720ce410fa539960bb87ce9cc71f342b7879d0b31398610387d09cbf07940ef8d6e9cbb1f2405b83411b8138f60f68e3c9cb71f343cf85989cb335ec2b384a10939395e05b82f69cab130c6b84e5384ea09c46b94e5189c638ea727c1130f91393637686ef1ae1392e6a48d710de21bbc37187db0faa0dcc1b14e4985760db2723c2c91c8b0e1c1b04e3f8d6e38fa721c237047235ba720ce2b0d2e38fe35d8d749c7b07a46b74e3b89821bbc24e4e398f9214dc43f85329c6f0e241b04e358e421bf2719c6790cfa35c2718c3611c5f08d41198d6e9c5b0b1437587d49c571f4c3498d550d2d38a66ed8e278446087c6b74ddb83d6376a712c229044e35ba711c34906493886106820f1ae5) (ReplayFast.packedGroup 6 0x27c2861ce1113dd387e61d8e1e9d3330b474c4e9b983a3a6a860cc1b1d353f9660c8fe4a17f305c7f24ee997e63ba285ecbf11dd13e865f78fa09f372fb47d04def97d637ba6cecb8f1b3937c65c68df09b132e2c6c48f9b172d36266c48ba29f932c4c6e4cf9d15fd38065688e009c132b3c7044e0b959a382a7cfcac91c253e7670b8f9d1f3e2b1c6e48ad69f3f3e7c5724f9d9f3a2bca6e2ca971b89387654a8e1c9c372a4c70d4d87951e386270bd0bb1c2e361c5468fc91539361e6c38aaaa17729dc85cca61216f292c85aca3521672894858ca0f1bff27ec703cf9713cd383e4c68f8a9f2f3e647cb8e0f1c0e26b44c58dfe9f2f3e5c4ec4f9992ea37ce4a689609beb23846fa4d9f91be37d270fce1f1b3e37cc6224d9f9b3e313270fce1f1f3237cc6214f999b3e312a774cee9180e3e645fe4ee99dd230427d0cfa1180a3e645fd4fa19dd2303a6f7cdef18063e645fc4def9dd230326cecd9d1f362e6a6cecd89174d37c66f88f9b173137c66c48ba49b7b36f47cd8b949b7b36245d04e019c0236f46e48ade9b7b3e7c5764e019f3a2bea704ce091c02372456e4e019f3e2baa704cf9d15f1382e7058e091b922b6a704cf9f15d1382e7ce8af69c27384c7058dc915b1382e7cf8ae69c273e7457a4dc59b8a384c7e48aa49c27361c5594e1d9c3a384c7e48aa29c27361c5584e1b9c36384c7e48aa09c27361c5574e199c32384c7e48a9e9c27361c5564e119c22384c70189b11c1538467cb89dc9f173e2c7088e091c0226ba7c5cf9713b537d66fa8f8b1b7a37c46ce8def1f4142be25887caa15b0b3c3eb82c50dca1f52855cbff1f7a3002854c6e9094a159c81b4f119e2239e2718c7db070a38c2853cd7b01d602c40514fd7852e1f4c3be8fd69f771f5c1c28fba9f0735f47c14f799af210f47bc4ea79d4e1f6a79bcd7900d2019279cc71d0e3e3ce479b50a59af603a405980a29e5311147944eb19af23aa26c8cd911d61373e6e787c6a14737f40d14dcb9b0a372a71dcd7b1c7539466bd8e509c8f391c3ed50a1931212244c34fab9f561f6284fc26b1002099284ec45710d21172737ce6f0fa939663778e589d433a843e44e8f9d1e1f3a84dc5330f91426629b87c8a12f0da43ed509586c21f6a849c36b0fb5424617b87d6a11f16843e6508d8b3a1f32845c58f0f9542262c687caa10f167c3e650858b361f32841c5350f91420628687c6a0ff09343e9507d9afa18826c5cd8b0e9541ee37e87d4a0f31c4c3eb50778e361f5a83ac7150fad36366c687a6a0e71c443eb50718e321f5a6c7cd8f074541be2f087cea0db17743e7506b8d321f4a834c6950fa5379e6ca8de69bcb36546f250679afa06da6f4cdb91bd1419634b87d2a0c735fc1f950619af6028a82fc24f0fa5417612a87d2a0b7094c3e950599b06138282bcd7900c941566bb802aa0a704543e4505185f21f5a827c2ff0fad413617e87d6a0970bec3eb504982221f22823c10d0f8d411608387c6a08704243e3504182161f1a81fc3230fb140f618e87d8a0770c843ec5039863e1f6281bcd7b093940d60af87cca06705743e6503182c21f32817c2010fa140b619287d8a0571bfc3ea50298e021f52813c5050f8d409628587c6a047141c3e350218e061f5280fcd8f0f69407610487d0a03707fc3e850198ed61f6a80bc76f0fb540563b387daa027178c3e750118b161f2a807c6f90fa940363b887daa0171db43ed50098ed21f6a803c3630fb540160be87cea00705fc3e74fa59af20fe2800c5e50f9d36ae2ef87ce9b4f176c3e74fe39b220e92701ce031fc626444c3848913113f8e7f18da712e636ac6d389731fc640047d28965129a37d47c58dbd1be236747d08def11be1fe44704dab92be258c6d58fa4a003252403c894a9fff1f3c2ee88850bc13ff608287c69ff707c40fc8d6e9ff31f5c1c687d7016e36d27fbc085010235ba7fac5ef081611627f9c2a1050d3fc63e480eb0162370275cc3d31d713fbe5058543141939a673487d49fdb0b0c6b74feb9b220e926eac7c90a7637527f4c7c91c7234ac29f8d749fcf0c8c3ec4fa19f4223ca6d3cda712f53a6e74d8c249fcb3a6c6114fe39b4e25f26decdbd123d3e2e7c5892e9fc303740728dd89fbf1f34035819f1f293f763e986350d961a4a7edc5310f913f663e585ab0b1d3f5e3e982a11fab18d434d4fd3964a08445934fd194ba16bc52f4fcf96ca1af45b34fcd8a9204d46ba8fcb9b0a35ca7e4ca9b1bfa2a627e3ca6b14da297452f8a51105e29227e2c5990f993f0e141880905153f0630485da9f7f17b42ee4fbd86921f427ddc1d105fd3ee605b82fc9f6f1f641668fb586823eaa7d9c1170f913ec63bd87770fcd3ebe10b82889f5b0a2441b82829f570c8c41c831a9f531ae435a87e69c8b39143ed4fa7851e0a8c1454e5b8f9a107c72d4ceb868e035c1934dfd8c1a1f3c0cd86110f9936de0a481471add36c615682af083e11d26d0c7c9098a3cba6d7c2050fa136b63ea82bf065a0bb26dac34b1eb537e63e5859310f6163a6fdc7cb0efe3666252858a9b271f3425e85a90b393a5e74b87cc9b2f09cc13787e49b472c9410a8b269f473e8c6d18d971b2638144db8d991bf637e46da8dad1b5e36844cb8987133225246d88db712962624228891c9b6f248c49b8db712962624230892c9b6f))) (q (q (ReplayFast.packedGroup 6 0x48bc3e652318dbe4062917c79d230148b620f85a4a457084c6b952298f8e14ec2538dcf10c642028f0c7cf032a4782913c53b1ae948965f08be31d3a2f1c5e652238c4a41f2910ca0b025e283290fcfef13f23f2290ec7cb0b5610247c5521b969a2d6c5b54f8b8f96422443b908a9b6710647e24e059c0a36cc7c5521994161534506521797b21cdc5ed52159416048c506521396ca09fc5b352118f9212ec8388d392105483e5dd8bcca41b1f2c3e98d2108123dca905c63d1ae947ce3e48da1098a47ca904ca0b0a922832903ca33147548160e8838504d53cce5b28f3316cd480e68a8d0f20c934866908d1920c934b68438d2d1f89346e77f8d1b1e7d48060fa81ef1add47fe09d813d1add47f62508d70a3f7282c2a38a0ca3f32b0c7578ac4a3ef2b0c31b8ac4a3eb29742d98a5ea3e733ec84151e78b4e479a8f8c7cf00fe1f44152828303e61f628f7c4ab0e46403a8c0c7cd0b5246028f6d0371ae147ae69a8f7ca3d3366c3e351e78b5a1f9a8f2cb5d16dd478e3ec81f3233d47860778e64a3bf0cfc81651dd808a44e28edc1cd20cd476667f8cf708ed475e14b8284a3ab408c6809024a3a72efc8e8cbd117c1473e1568fc29a0f42f47cd8e99217e38547648e0299fb33f46838476a39b16ac6ba51cb83ea07bc6db51c9851220ec14251c789c6139c6b851c59476294289fd13f0fb1470e3ec8341234147062d59086a37f129c80851bd87fe3e928ddcf3b1a6a4082802c7cf1cca208480251b98f9a12e48dbc5a9211d34be69d8d2f211d46d623f886d08f1340e3358d030ce53b7e3e98e411c7e102476f51b387a2120c22d506b9c7e35d4317906aa3631f6407091af8fb20cbc79651ad865e33aa8d5c7d30c6a1e2c79f519fa33e1f628d4c3d30e7a19aa8d3c33b064d469636483d32347102c2fd8454a3431f640778eeca33f03bc8cec3471dd9466e3e684c5083e1e8c7e2517f8be645fa8ccc7cd071a02dc7ef4f578f1e3d5c3e951979a0e340c22b5195a02234647be51938902101422c51918faa451c8af518f8faa0cd43e384ad0e8240a28a6d14d0f9946360ab81591b81462e8b482609e1f0a6c2408f0ea31342541c487cca30f01ec03e8d6ea30b05140a1911ca30744f47d95181897a423a8bfc4e50bcd45f67de9038a2f71f1c8228817208d3be606b8ef8a2f303dc07c8dd8a2ef42b48b7517589ea03846d351738f161f2a8b8c4f309e235c28b7d13f0f9245b627a903ca2d703746b751699b7201ac23a51679df61f228b2c4ed09d635c2893cff7224d34766898d1d08f5458e3ea878b0c6a41ea8b0c407090211628afc7d5204240a4318915d895635d28add0291aae3cea8acc4ab2111455e37086e31ae14556315907ca2a71f4c204908b1a4241928a8c0ef01ae1f1c2f68d9b2001453e196913ea29b104c2d5914b9d9e2204843512380fe448a80ac389072240528a4c1250256394a853c13b214d451e39087231ae9451607780d70f8e366c78c51438efe40228a0cdfd032a41ba7b1c7cd206220147b14f158f923c54727513fa07a20948164fed85823fb289ec19103421f9289dc1b920cd44e6019807d01aa415289bc1cf20cd3b0676087daa26b1f6c1c49095226705140a18d6ea26306f4833512f8c0617a4837512d8236047c729512b85a60b446b751298236047c6b9512785520a32892c37306d9448e0ca818501a606027abcf5706ee1f52890c6df1c5a0cb43ea511f88963e9288ec1fb03fa35ba88dc6e70dd235c26a3cd411a8e41ca6a4cd491a8641ca88ccb6f16e23b8c5ad8b471699445e19687d90572377a88ac7d7071a02d4848511397722f3a888cbb9179536f65d68b891b79443e5b48b78a21b2d2c5ac510b96522cf2884cf9d1629441e5808b149f3f2c0458d4d879b0e3e7a882ca6314f1440e5318a7ea16742c452650bb946e293270bca3714a537fe6ff8a269f2f3e5c5014e1393d2280a70ccf9713f93f264f489fc9b9337247e48b2a9b933e746e48b169f3b3e7470c8e131c2e2b2a7cecf9d1605386685c8e1921762a4285cd0b7217229ea85bd0b5216e299285ad0b1216a293a858d0b1216628e2858cdff216228a26ffce071bfe284a703cf971c0e27fa7cbce0f1f2e27aa7dfc0ef0f9e035c07a8fbf0f8d397e6318c611aee010c72f802aa2033b1436b4fcd8a8e04c47e650ff8f9e13cc304844d0bb53a9627886e31af613042528ea49d531a241ff8d790ad2106c75450fd8f5e1b6287dc7af0c8543e63d78426a1ef1eb425a50f587360692879c39b027143c61cd80c69d370e6c0284df387320dea7ccc399067137de1cc818a9c0b38146fb4f8b9c0a25dc7c58f99131d383e7028e0f1be625e2774cee91d35430677490c0a17b42f486050ef97aa2f9a876cbd717c943ae5ea8be4a1d32ecc5e250e797662f0a872cb811b39438e5b18b74a1c32d845ba50df96c62dca86ecb6116e5436e5a18b54a1b32d145a950d796422cd286acb23166d434e7008b0c9b8b2a146e250d1950e3712867ca5b14dd433652c8a6ea197296c53850c9945e290a7d1cfa3143d431e7d18a1c9bef25dc7074e059c0a37dc4a84e05929a259270fcc391c3d380e61b8e1e9c1b30e461e4e15986e30f2862d0c5140d36a68628a049f4743147d18a089c2338444f650c5a18a36a470a8e0d1c0638144da50c59c22) (ReplayFast.packedGroup 6 0x4d4e5be8df0a6a31e2c8c8534ba6961f529a7c0ed2483011482a512ba25649029a6c08d1add4d2e8a384ab20f54d2691d8d74a68f341467c9098a65b1f2c9969010a68b4a1c87353439e6a1f5a9a0ce071bfe3c2490a89f6a5b34b641ee87c89b132dac969d2d316f6362299fc45910be116a913c53f244d4cf61a087d6a67734e46ba53398f0e407a8fcce9d1dc21f5a887d10f23f14cde3ed9007108e425a99ac7c901de4c4a999c7cf1b4e21cc8095331a10e21f48464f579eae1f2a997c0db01be35ba996c8871ed54cae0fb87d0a65333046b953278f9a291c7e8932594a2299a952c7c707a64a92991c08b22394c867cd91d3a5a2474a7c6cf8d0f9139ae3ea877f20413cae7958e6b0fc93f1e5368fc7148e294298fc7cb0f0210247b5531d84360e2479e531b8fae1b7c98cd14720e136be3e88daf106a3c32779c1c9043244c27bdcbd917b63dec779531794ba4af452f52eb9c9a4baa857d0af095e1f1a98ad2d1177d4c4e1a38dc0a62317c439d901ea61f36e4982530d880e35d2985c7d706824242826c7d706824132984c3090e4a1f5a983cfbd067e1f5c3cd9076a60b099c41a8264a0bb1f4c82e87fd20bd3c663e791651e314bde66b8cd525ee1f3a97ad2f50fa94c0e6e381d126031f5c83b887f20e94bfe0358266a5fb1f443e48041068e3c346448e9ea5f717bc2058454a5f349e46bf8d72a5ef17b48b2906ca5eb41ec43c9020a5e735fc13d8d72a5e31e0480852efa32a49e2938c7d51ae2446c93852e7a5ce1f2a976c6df25d71e6c3b952e98f8e42bc82152e78ac63e4a857c0a9215e1f526acc297044a4722681c6731a0635646ba528da51a05043e652e58fb604fc71b52e38d921b443e98217051549d610b807f054a49d2970ca0b141a04c409a8d72a5bf0acc96ec06b04c13d4e2408f52a5b711e4435847ca27708640e7913a9d9b1f6c1b98ecca5b301243e84f9d88861162749c7db0f3a3a4a713ce2723ad36f66c18d749b4b021c6d29000a2ab446c8aa50e58d8a1b3c3f34d078fa61e0492d52598fa649648344e11888240026cfcd9f13f21f243e389e5242a38445008a14a15742ac6835287a50e43928fcd1f9250e36f26f7d0ab1bdd36269438d88a187367c8614d87a3ee361a6facd9f23ee37d47ce8b1a9c1747dc70550b79b3e37d485b8a7e9c1347dc70450d3a3ee434a6d4cd9f1b514b5e6cf8e109f2f37d46cf8f96a18b367c86251099bea367c8fb9108a167367c6fa90b2a16b367c6fa90b49b9337d46cf91f71b922cf270ccdf51b3e386285ccd9f1bea42e296acdf51b3e42dc53c4dff9b3e37d46ff4e079b3e37d47034e0f9b3e37d47074e059b3e37d470250b19b3e37d48588a52a193431c86450bda15642f2774d0ab1dd1430685590c09f4342ac7d04f9ba1563e6a874d1f921d1439e8fc90e69be34a1c6f84d9da50e2e0c6ce52d3a3f22eba968d1f917614b3e22284471ae14b36367901e9d5f18dc75787d2a59702d48304c859ffa32148204fc19f821f3a964c0b720614b1e6cd87c701c21f62962c7d31ae24adc3148f3ea58703dc07c8d6ea5833f1c5188a3aa57f338c1ec8f54a57b16d42d98d74a5770a9414152b98f9615542d58df8a0cb41a44469064a56f1a043418d70a56b1e74918c77d24613a8e3e982171ca63a8a959c7d9068e03cc7764faf852e3eba958c7cd0f3a131484752af8fa60a5c75152ad931212244c352ab9292110c4a5521b8fa62d24771921aa5531b7c8a39028a54f1f3c077819520054a962fd9022a5472f6493c8bdaa54337d46cf8e071e1237fc7f789f8a53f0cd4070929da07a214c81c529b8fb20cd406b903aa5331f240ca9297816e3eca94acb110fa22cc459992939fa62c64948cafd16094a3e5968b2f1fa62bf48835085a10a221c7e24db38c0e15b46d9528d8aba1f2a945c72506161f5a7d1c1eb05363a1e7438286a50b0a9410b8260a51317b43e550c79b3e431c94489f71b864a147d152899b523e8a6e1d21513c547e63ec8ba9215a2eaa6cfc9a91b3e26a44d591f91b861f2a8fcc0a90f8d367e3ea90af135542ae85587d89beb37d41eb8d9ea3ef47dc8fc87d2a50f2e1c3688b84a50b3844862506ba0d61f4a941c0e125030cfc193527f9fde279293ec7d703a20cfc848527b8fa610243608f6c9b6b36d43eb4ec18fb60e1476052798e6e1cd46ba52779b72107c132507d8c4618ec83e523ba47641c293ac297051949ce3ea84ab24e318ac79d526f83a20a94135526d808649ae0199054a4d311ec67c8474a4cf1f546ba915f0c62356c33952658faa1f2c25590891a7641ea931c48307a246cc930c86708ad47063e684132381497e24284870fcd4976240841308fd496e3e9863708163cfa92cc8691dfd495e6dd840b1d454936926886722b14956240841308f5494e63c803f20a949463ea87cb19c23394255915f1a763df2758c4191d61493e2fd83d31cf145663e585a922b149363e585a909563df2925c73f1e6149263e3873d095a39ca798cf310fa9491e0de92409aa719b46a9866aa48b037c3e352438f9201143e4834b016e03b46e04d33a02234cc84551bf8f9617ec8df52418396419a8dbc7cb0f9a34a48db523f883e3a3273dce7b0f9148f63e4853b09763f6a91dcd5120e548e63ec80e1246f0cbc81e523583e648ce1528fc2a45f)) (q (ReplayFast.packedGroup 6 0x15543e7933727ca1f642aa87cf0aae15646b8943506e61f4c7c0857d0d923db27c0c7c7079a3e042bd8e73249607cc7114f818fa64cb47b685f71f014f9697a90210f8e492c9f254398f9a156c3e54e0fa55a383aa1bc7d70f9a131491d87d1270e1f646718ce7228e35746ab8d5b0faa07cca1b856f0f9e3bbc07c82a528720cb48168fed01163b641438283053a3bfaa1cc2a50fb215bc3e781f31dde03843e380f701f250e415281f31db215bc3e7808b1de550e63e9943901163fb481683d30d92492c33454398fa60a1c14186cb1dff08c477f54378fb207cc3ed82bf205a3bb4a1b85550f9550de3e780f901ee390ca1982e31f060a949a68282a86b1f6415f91b0a8674a348035409a69a0a94a0454318fae1cac9808d4f1b1950be070942d866a40e2a15cebf112641c2a14c0e501ba390a8cdc7cd0c1e466a6dec27b0d7e36f296ec38d25b94b7e0e8838d25bd509e3e785ef1ffd50963e785631ffd5076035941ca847386c5338a7ca843329c6b9541f99323e52a0ec261107e098aa0dd21b25a550663e9840b2831386e8628e1a9b0f43146c34e1da18a3872868d0c521a137168628dc4a21343148844dc9a18a3722a0cc7d30f023cfaa0bc77524bd36f66de8d72a82b328464f9040a6bb1f2c205935ca8271f3c0ca8e64a1230dbc1b893b499471f5c0e88fbb194642426c7c3711b1d50463e6860f098a104c84250a9897e42a2a07c7d9057240ee197903a9917322c6468f94a81b02dc1804c8f9916323c130540ba5b20f6c6e04c9384d6324c13054098526085c14654078d920f4c22a54058fb61e0433d9018a80707cc8e9c3471ddd43665828b1f280243545a090d9169e43745ae934516de43ac9a991d32155500658f9294a7ff11042f785e6a40f29ac7e38fd1240d4a2e3bf87caa6134c249458d72a15b42b43ec52bda57a1f2a9fed24b065a3dba9fdc7d9066a038481e53f98f9e4a9c40391e0a7ef282c2a88a0ca3eb47d43e553f594d228c485d53e38fb213949f1916ea7e7492c196900ea5f34a2c97c533ba3aa4cec81250798fae41cc44d9078a7e3183c26285a49b472c945938da324554fbe3be92eca7db1f648ef88231e05426684c908325b23ef480d5081a102218c81250afa15e1f2a9f5c7cb080615a4808530da61a1f4a97cd30925f139069e18f2ca61b4c3472053e9a70a40429cdc3db27354e963e986b727494f9e3ec833527cb038479653e3866a1f1a985c7d7016e4c2a9f0c5670ad235c29efcb251e8a2c9a9eec4a70b5214ec82c53db8fa20d2c023901aa7b31f5c1a58e56a7af1f240ca80ef1cb94f569cb885f22c14f4e03582a904c14f4624784931dc143165459385151143a687490c5279e2802862d0c514314f3e5058a0d13f220a44fb53cd967608c459c53cba23647b28ebc22123ad4f263ea84ad0c6a4f1e80793c591363cea9e1d2c722da1f3a9e0d3871dd931fe6408c7f208d4efe7de833f20e14ef66ca84bf26694eee2aa85630aca1f343ed838704423b4a72bc7d7070e395a8efc2c923bd49b6072926ca7731f5483d888f20514ede2b287caa76b048408e87e4a76710047d24db58fae36d41a581d1109a41429aec7cb0f0217ec2b3935ca763085c15293a0a75f279470987c7142a285c90a89f71f914eb63e7807f030a3b9e3e78ee71ccd4eae15692011db14e860f093a0a753181c220847aa74f1f1c29d84a920494e963199258a747451c25e9074a7430a4c145539f8c5646a29cec68f1e754e6e3e4860f1b414e6603f8fa2a72f101c240845aa72b0b2c166934ca727049c0968e52a7230f2422e50cb8f9e3bd44069002a19f433c8658a5d14be2954524882f148d4e3e7a49094a71b1f543bf8f3a9c031f2c3bf91949a2f115c68b84549c1731946358dd903920a9413052d184564aea8c1c7c904e609bc8969182a3170e248c55287a50e4b426cecd9d25a1439e6ce90e69c37386c7054da99b522862874d0c514354b4696890e8a3ef4b445e04e099c1247dc7008b0ea717382458553899c122c226f8cb7f1be14d36045934ca70f3ef43ec53858bfe1f2a9c1c7d10fae1c6438a87471b8e07fa765d2fd1d954d2e670934aa25731a4895515599b64552779cffb1ade3fb477952b585ae0b0c16687d5256a1f5a954d2a90fa9484690887d6a2a7454c3e5524783de087c92353618d924d82708c7cf0c12384295fcce1257d49b603a926ca53f4a7c3ec5231a4621f6a9c0d2b50fb532c66588caf048209aa926d24d0f954dfe15e9246a48b17bc3e785ff0bf64914733516789ca366c8b34ef99df21f628c7c32d231d45be8b787d8a313158c3ed85650aaa4622897d12f0f9d447e2b08403223d4df63ed877d0dbe1da29bdc2bd039e44c28a7c7d903d6453a7dcc7d7070e3ee29bccf5706f144ee0f482cb22754dde1608219037a3e0a832d0650fa53cde09e808b045e3cda6d9cdb30f993dfe15e822b039e3dfa88bd1170fb13d867b087511ebd4dd675787bf0385384e8618e12a6e708641365371842e49ba9b7cdfd032e421684287cca6db065c3e6500d8f3640329b5c7c707a639cc39e924b0faa3fb479653698f02402a9b3c2cb059a35ba9b2c56320114d8e0c18f46a6c3102c9afc6350f161a729aec4a120214d6e16487d6a6b31f6c33d879b24614d5e3e5840b0bf63e4a9aac32d2079) (ReplayFast.packedGroup 6 0x361aa7ad211269153ce875931523a3474485554f186220c4c6b950d9a1b235ba885c4031c5537263048fc1111236aa884d1091b92442ca77cfd315f953b6307914c9f171f2c2048d211f154d963ed878126c9349e3ed82211a4d3e463e5878b1f21519e52e946714bd4db63e7928d0ab64db473251bf8f9617ec8df94d5a2a635d2758c40b0f0238aa745ce8b1d61535ea6b884529a953ae0cb80871cc953a61e7848321393fa66ea87c91aea0f647f454e7810e51fa71bc22d1c6d44f689e8f94a9cb1f3ca1c9426a9c73d4c84e54e18c6a3db29d9c56d2765537e256932ca9bb1f1c29f83cf1eb1536e11f824b2935533e4fb94cf0f91536667f84589bf71f2c2058dfa9b33102c3c58d98a9af1b4414251378fb60e1489b8db721294ece20e93b2a99f3864a6754d58da20a1a8d5c40b2355534e9098d7329a32d9413d8b66a7df19ec9f754cf9e1249fca30528f96221f445838b19251d44a66c09128a5e72d945b3921325e63ccaa66c4011d61532e31a8f3ea9934e1480152a98faa338467284ab2551531e3ea863328b153169d2930ca987151c2a48d74a98318b492c54bf9ea64afc1ec94bd90da11faa5dca5d14cd52e67a98458a96f085c6ed54b59bb20a0a7b5cd371ed54aee11892baa9671b24962533fa67e116ca58c3d71ff952be2a28d8aa93b159c2b492c4a95b52b43e74c7998f25272a56c183031e400aa55cb6504f22d9aa54c7290e5a1f9a6facd4f1d7d4d062ac8eb0a55734047ed50d99c5e3e0a85fd0bf1d9134ae7a9846b1a553c7e1169234a79b4f3478f90d8a8c351849559340a543518495592a0a1573c7c855510ba79a442a862d461255643146fa50b7a556518485b50dba79a436a76bd3cd1dad3e5e9558f96a2134aaca309108a1674aaca3090b2a16b4aaca3090b49c334aac70c50b9a556518485c52d5a556518496a4dffa55651846ff4e07a556381a702d2ab1c093c26a308f08a163518495590b0a193518486450c7a8c2431c5178a449d333c7c74c4ec99e3e3b22a53d3cd167d5296a308a2ca947518451554a1a79a2d02a4fc6c907ae11528d5c6c92355527601e9054a9371f6c849882d200d526622a844f0505525e2208f5308bd52567159464a9270a14407828aa92338ac73e548f855a021c141548d8fae12ec391942aa9174a3409f8ffea913059481951cd8b52473272fc0351cbd521e01a80851cbd5216221808720dd520e0559060a9033fdc141547f85523b52a3ed3851dcd3726a3093cd25562c446e4547ba3fe448a985c38d261551e6252938ca8ef51849558e191e12370c6ff5475a176440e8818e1aa8e71f6c3bf9364a8e33d5c1738635204151be1588fe2a8db0b9c175907e9e3f3c7ca3687d7184e1e946144f1f9e3e1f32a36cc27071e30a27e3ca571f8d3d167a287d1067e07cc0e882a52039365e2029393a8ca51a28a4d1492726365aa35d1710c12179aa34c45910c211728f5cd3b23d5519e2d781690f9939f62c18ff508aa33fc73e51fd879247f2a32d0111cfa422aa31c7d30c5e50daa30ca21251a288a71ac7d9066a44fa960c7cd149229549604e6f8fb60dcc1109006a86342b4720545f8fb608b41c48e229d9b1f6c1108ecc9c471f6c71190949aaf355ca2f9445286e1f2aa2fc21728be1f64a21828303e61f42a2fd45f1aae50c43ed85630f95516e28a85192475517ea258d570fae1f3c03f808d0116517c22194430fa21f640f992e328b639bc71a944f26ee514a737c7d71aae512ca2d94310fb6022c04694450ce219cc43183cb0f8e1f2c9f08d7d0c764d349808dcb0e5e1f547f68e6e9c6b1f643e387cb01c240f47f68e3528b215f42bc865d08a9517e9d887d0a8bb4c545e84ea78fb60afc3ed83891d4d516e925866907a61f1c19794598faa1c848104dad8faa06fc6d6516b81ca45aa882d1051b0d515e1ea80370f8d39be0538e6ea8ab365491d54539fda5146961903ca89f1f5439092f4a89b09a4402826aa89735346ad93009c6b38d43ea544994ba059c52f544782d228c452f8a3b264940163e78197010e4012a22cd4f1aba4c02a21c2a50fa151069259038a87f1f6415f914ea87b08ec141543b8fa20d1c0f9901a9dff1b441455387a55625cc9568e069c1f4aac70753b7947a29449fa4d579a96355c9805431a8621f62946d28d276e1f3a76ec3891db950c63e59431270e3bfc9808d5d286d41a69c48b1ca86f1f4c36494369a1b1f4c14586cb286f102c7b64eff99ce1f5c6719301228e1f5410d82bf23124c7494687ce9a4f0dcc15f8ecd105a424a9f2ca750ba629caa18d4310f9539ce6b7806904c150c63eb87d10c7a18ec6a88d4f1b8e4e1c3ec94310eca158c3e7928d1ce64f846bb838906b63d2403482a504c139ce73993e50fb150c63ec838928620afc83d8d270afa3bfca1b8317287235c43e78d791a1a15ac7a4906904363d7c152808d1f020a3277fc7d9057e0b5c83d90211a4e492ca1b8d711af215847fd8f490f9e03e481c4e2390a23d7a739d31d24b13e06121826aa86350c43e7822d231150c611692e4a873157c2b08d70a86f1f6416b83891aee3d247178069054a09829c3c7d70f9a131491d87430e8a1f443ec9387286e4c046a7863b1a9650e43ed87cb110e1554a1887cf1f020afc97a90210f8e492c07081f320713e063ec855d0fb6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f4415291ef29321e741e8931aa3df1f5c1528441051639f41258d4f21261e9483c4d038f9a291c4f292d721d2290452a9207218e433c5188a3b264e387486887d708161e2c36486351f7a1f1c3e78a7529f64e2cae78b571a061f1c07087cd0fae13142058fd10f162fa43648a4716ee18d4995923927f640f45da8afd24962c148f78b1f28024354a5090dd268a539caa0860f21764414a53958916ba44649a9956b182a156c36f879d1cd2453491d93491a8e1294ae84d039a06156c8ac94ed107a1f42681c7cd0f1618d468182212866092cae9883d0fa1574e14582a50fa1340e8ac94ed107a1f42a76c0e10f9a4fec81e924b29da340aae8c3d124ed573eaad87d6ab9b3384a5f4df196d637c2741c7cf269a3a0aae5c7390e3a4082aafc7c90c12557a9d6c7cf01c24eb2ae4d38b1639571e5b68df0aa9355249ef55c5881617bc699559d8f9a12e42d4959ca1b33d2486c54d58f9a10242d594d51d9d570e69b8d74ab831f2430284f307b636828f6d17123d937d63eb90ad057e4d2c6fa54bba1ce52eaadfd14722ae41c2adec7c90c0a0f448f9916f27c6492c33555bb880e1aec34e55b9ab125284ab64df59bea35d2adbcdb904d156d60219054ab631f5c3e695b1098a561c3ce826b1ebe371c9468ebf229a451a97fc38925fd56ce6b89157094a3cea99bcf570efa4cdaad8c7d7282251146ba55af9c2e3a32ad6c555239a165281bc49f206d56ae11f824704cd56a67ab877d200d569e262923aab4b07ac045808d1e924fea701c5ef0ac65094708875722e2350483b4e159c2a380aad1d2e9202156863e785550c0a4002acfc63d20f152ee6f8956a9e7f100479f5535aa6a52eaacececf10de46e2acdd32729f5566636483cb25f5565e42a90069b331f2c2af85ef1b3156562f78e10ab2738147e4559196625292ac7c2212b1b0a4ca49558b845a0e1484a50db95fa529a9facb5f16dd441e50581331419529e7cf94a71622441aa23cd3120f554d652487cd2a6a511c9fa530d99ca337c98653b3888a4ecaa90d52114154be65ec92f917b5382650594c314193b561528ed4a9231f4c2c094909d17336c66a8e8aa1a343447044dc59b8a3822869d0d121a538366e290d29d333a647064e159d323852a50d4a121b55626a508b50a94b52845a74da99b525292874d0e9294938765418e1ca947285ca515587871e1f5c3d283910f9946fe71591be9cfb160473e540983c25022a29d4530fb13e2e7c587d2ab0b42b4796538fa71e1f6aaabd5570f9d549ea9387cea997532c3e94dc99b921f3a9b6c56326d94c2e98587d6a8e3492ca384edd9dba1f6aa17d42f0fb1477e8ef87d8a807500c3ec5583a15a40fa9a5cce52695560613a838d042e0a9403381d104d944ae632912aa2ab335c8aa557fa51a0532abed385031155ee85682d89b0f4a340a55559aab21f3a9a0c3ff268146ae8d587d2a85750ac3eb5247857a491a9bdc21926f5378696c8de09bd742bc6f54ded9b8e37b272fc0df1cbd558eab18d86aa33292496093b7150229f470e9518aaf30f4471f557784420a5c8e454a9a9522f6aabacf39228e101ca3453398d9a4ce296ad2d51b0d55ce2fa85eb1d8d53c6a788bd8aae31ca45ed556f94e653ea70dca6722053a3674693b6a97f338ca5f50b7a16e386a934c41f0fae1e8c92a847b24d2451ca159077097a18f47a954bd9ea652f47aa556da1ba2d749a28b6f26a655ae5e387d70faa2ed479a94f2a3a343ac8e85569a91a559e71f9360aacb3c2470b556394624b52ab0d1cd0b494e8611093a0aabf0f6c797555d8f9e04fc802555b8f9a1e8c20f860f098a42126cfcd9f29454ebe9d794a2a94f2cbca5355598882181ca93555788823722764c22d1d913a36aa28a66a9ab345434e549d8f9638aca4e8d3329a95496a92826aa4ef3d4c7ba845aa13f427c13592771d8a3a32aaad1ab10924d82a23cf091b0a511c9704e5f8106397aaa9d2012a354d263eb9181269155468a691811ae9553e3c087da9ee7091ca264d298f961e0469490711a6a34ec7b951cb854a472c76a554d90d6364a711c7db045a388aaa5cd311ae934166828cf91fb555266c18da2aa8f497ca3455459fa22922aa1d17b208e42bc79d554192be27943e38973255a51828aed15d1edd54fe3ed813f1c4554d65248a6727ea54d498b553d94ba297c98b816902ce3f2aa9dcd25202154e68fb8bd0aa6f060c0c05535a4123c22a6cd4d908a954ce4f287c70f9227e490a951caa632c64a8f552f96ca2d9c13c827d0fc954b67fb947eaa572a0470e55298552021c6ec8facaa4f15542f7906eaa4b324c994cc892651548e50a94a29ce7376473955219f9a2832a8fcb2d294d37366e69146aa3b3f24784551b845a48caa8cd3891c364f32a78d4f117b5545e1548ff71f59545625e8723095616a482c55139e1228f2a88c973255a42c2a87cf0921753da67298f689b7b2d945b392131b793b2615480871f593f967f28ec8aa1b2c1c58c4dbd8d8236f2a85d0bb2209542659694a71699541e6428d72aa0b382c9a65503964a084c593528fa51e529aa65c77d2995480e240920308fd54068f994f4a9ff451c75f54fd941628349708d8129853da61358267038e3da2a7dca7d1c3553e60e48260a9ef257c4b992ad2165378e96c8de2a0cf072483350b9a172) (ReplayFast.packedGroup 6 0x1f6415c8341207d48863a7874d20ed3e962088fa4a05f1f44817883d1cc14b865058a0d25c21f1c7f787c9244257f2893c217224d573e8c38297042e0a12819cca1194e40ca9b2c11f00823c52b11c7cf269a47fca094d8d8f3a104c2d24fb19f623632941c335250532ee1979282abf7113c03f8e8eac2307ccb08560bac161f52b08d6112bf632ec3ed87cb0ac6588c85682c105864d9434184412b9d588e65d87cb2c22588cb02961f19761f2cb0896232c0a113c95d561fa9da4692b11c7cb088232ec3ed96112c4617b4b0f56239ff21f32676c6c907a6114a9e4c7db0efa4f226c5c65b1b154e760779038ab9f1a04ae78f18a2ff18248bf53c9a23640229f5c6d1292548ae10a922a9977546c22091a50f953fae15583831fd53c367868cbb203557ce6fe95f2abf758443ea87cb0bda12b43c595fb0fb64b9c9f593c9215a1b9c8b287d50e7a1f543e595fb0fb6158c2f692e70f1612b49f59611273a1b7c88d87d7233e3be4676906ca7931f6c2b187d50f1612b439e939c99db33b4811539da73a4022afdc7d50f961e2cafd82c927921f5aafdc7d50c6a57eab10c7d50c66513ab0fd1e31e3545ce1159172ac3b319c63582d72bad586e0568d72ac3349b46b75617a30e0a12b0ad21927ee35d2812c5ed095a4092b09c7d509521c8c7b755e583425792b04c19f1fe15846b089609280603cc0758dd8ac1358243ed888b26ae1f52b08d611088246943e5561183e648cab07c7811dbd5836925902cac171e2c9e4560983e608b491a8ed5089e46943e5560788163e42a71c5f329c54f263ea873d279151be1c5946eac0b1f6c2b187812015373623c8f431b9950361c681d12819580e3cf8f23033e1f32826c7d7016e4132b00c0ef064d57feafa8f58abfb04a46b9521d9bfa06549f953698fb6158c9b453f38be6110474753c5a78a4fcaafdc3472bb21f2c2f687d52bf6576c3c584ad0fae3fe47dd900f0f9a1cd42aa921d27da4ceaafdc7d52bb61e2c25693c6a7df158c9f7503b81ae40ea6c6cd8d0fcd57e66cd8eeeabef366ca0155f5a49640b2aeac0f32ba957ce6ca85271b8157c690f95ef9b86548a651c7d7070a328aaf6cbe91f35473e0f991ce99fb33f433455eb8fae0e1493e55e984be097480d55e7a28e4bd26e6c71d0e3e3732af2c38128dd578e96c804708e950b606b942cab671e2cad955e18f9a0e1c05b8f94a5931f341c392c8abbf17b4a1c906cabbb28ec99294fa99d70cd4675521f9c26548c90f94a2abb71d0481655d99b363bb2aebc347256657547765571aae22f62a40c2ad290157560758d6eaba70a941465433857e40b2a76c231246557463e595991b3238caad7ca31147656bc3e5500ba01622748045013a0da21d4809534994ce38728f7d07711023afa68dcce1095656b2adec3d10906115aaccc4472b314fa670793e8a297452c3e6548b87a2115a7decfbd0fb150de44a9436a9b72cc4a504e7da9ee51c68828fd10f9542ce3e590b31fa244129f4ce132a4545ee8bd92e927d1557692f8eb4a7374e6c3e4556b8c6a19aa996c2bf235d34be7e28d2f211d45ce0f790669d231f343eb879d0f92131474892b123e634be6898d2ea9cf4474a73532794764c9a9fdd3fb0fb1573e9a692ba9dcb1f5c27991711c9a3b92a5fd4bf1ae9488e2b79018a23f1f6c2ad9404a59f4b3ca134d2fa0e248ec6978d74a9ab07ec160903ca8331b24a0c53fb83d64fea70fc1eb27c53b3e2098ece9d333a6470f55ab8f9235fc2a48136a8fb0e24717836c9a07340c1a387d09c834a342b19094ab8b57143e5550b96323c24a858b069a071f1c68187d51c821f3ca1a87d09c8308b43e38d030faa0afc19787cb0bde1f248c487d1107a3904a1a8e10aad33d5c3c0949aab3b1f3430285552b395556add9146a5ff08b497f55b188864e14a344d038fb2340c1a387d09a071f646818fbd0f9242b416a82d7062e0afc18c88530fae56c4aaa87cb2ad20c5ca8d87d0aad31b24ab4840b09060f44931845308861104a3e55558f961e2c31a934b071208b43e8951b1daa0a94221934d05161b248d593612aaa498c3e795ab29aa3a942f78ff52b324bec6dc91611ea6447c8c88d710cba488aad8c8532b621f2cae787c8ab63214c15f83171f7a1f343e4860f045a1f5c85686350f961e2c9a595b12a361f42ad8c6c923564d84aaa87d11daa0a94221828b24c6092cad85545a206551485b4d039a061f2431a87d90f8e0e241169173265a1f5cab587d9045a48d43e8556b8d9255acaae956b0f9251c436487d7045a0e248b987cb2312555420593610bde404484587d1054a110414594d51cfa536c1258d5d0dbe0db49808757291551c68d587caaabb1f3caae80e1027e4b9491c903d06da1b7c9259471298e1c8c7a995bd228e346c203824b0d3a3a1c1458d1508863b1475a55bd8d921f4476a844324c61f2aab5c83d0fa150062f78df8a65b1f6419f87d0a9ab371c350826aa5ff0aa497f4d038fb2340c11692350fa1340e3e689e525ae27dc50087c90c6a1f647de895f0d92383c7e494a30f961e2c8d5955508164d841108b651a061f6419f87d09a071f5c2628d030c0a17bc2aa94d5265a422ca00956b2b7a47bc3ce931aa3df1e2c20585550bde422c99686c923de1f42ab5c83d0fa150062f787d726c2102c8d586c92656)) (q (ReplayFast.packedGroup 6 0x11047014da99b52282c87492d713ca278c4138a0cad271f243e380d909ed4b9e3e9821d0d1542c692583369beb0b246fa5631ac621f52a48c5852921586eb0d87c8aa8b55143e550b7a16e37fe6ff90b0ac6f37fcb1b503ba0761f62b12cce12c49580eb0187c8abaf575c3ec4d1b99d2346a944d28925cd594eb2987d49cd30cbc7345365a6ca1f226aecd5d0f9150361a5940ca73b4e743ec561dac3a1f628bfc44122fd4fce9f987ceab2b56543e7542da85a1f62675c1e319d5572eae587d4ab17562c3ed5419a8321f4aa6ad4d50fb14c36673930c9da31f6c7689094a0131f6c80b889920114cc699887cc9db73b6c3ed4e3b89e238ea94dd29b0fb13e0e1198f82a3bb07d48ee5013a0261f3a936c1f924d94ece33e93b2ac835904af8521fa43e4eba806d00d0fb5563e0f5958ead2331c463692e0ad1f31d463992e0ad1b1f3c2b185ef20254cfe22c9385267d5a2e3e791ff23c15a261978fe69907394ca2653e1a7c246f41ff846528d1407680e8c83203552ee5ae90dd29753e961fd8fa4a92b5364a4a56878fb23bb4411902cad0b36643ea56838faa1b7c3bf91909e030cb481653a78be64e9a742c7d91dda467c74293bea8a71f641969452a0171f6c3ec900b20121f5c8568f00a9772ed4a5d541f993a507ab40c7cb28725914808567fa51a561c3ac9094acfb4d1c6ba54178ef2505ab1ed01b1b8232cc64c934ca99f533cb1e54bb96ae446490d94baa8433eccb2f94209cc31f4473087fb2039412e9618eec9a1f1204687847cabbf1f3c8b295deace73d4cb395047990e411a967c7cf0ac64b3a827c7d7209e2074825567b857e46b2b3ccfed235959de2be857928d159d614a828f276959ce35286a908f94ceeb2d933a9ebb0f6c2268f5cace3035c3e3566f8ac61dfc80b524d8f961dfc926566d83e61f427eccfd90f9559ae3e384a1254932ee15c81f3197559a60f9948eaccf498c6ba566590c219ba7ecc4051fb1598e99a87d0acc31f240778347032a586e78a8fb30082586a82dceaf20b5597e7d98c811b8157ceaf9881f209159762f7845708b20f442029146abe357c49d753a78f8e13949d3565b8faa12b43bf915aacb3158cb2bc77f203159563ec80eb05ae3eaa700c7cb0ac61f2c25685ed1c01488e3ed879d24454b9e6dd92e6aca712b43bf9028aa7f1f6c116953eaca31f441528dd2ac9f2f845e8931526a659367718b6e9ca3128c728564b81ae40e2b24cc6b18ca38bc1c482609e631d047985647a49640f2b22cf570efe526a83fc0e1295a1f947a391a6a13b427422e84571b761b4483f56438f9e1104a135641aa463fbc9d7563f81c213d43e753c3a78640f2b1ec9f70f921f1c4f18fef2a3958ee7fd8f02ac73561c3cf90949c7715d471d4e8d9d1a1f2ab1bd0b129f558ce5b692d2a5e34bc43e54f939f261f2a792cc891e494e36256938cac6b53f4ab14e979b723a5ab0ccffb2c3158c69dc9021249658c26aec11b1ab94a6e1a381e3253535760568fb2a307415c3e491831ca53e4e2b185ed1f2558c685784ad208145d606b91750f9133f62b18d71223612948f65183815a460a8ecc7cd0c0e421282bc7c901ae0d1c9b2503b868e40ea7d4d19523d635d2b04c7c9068e011cb044f8385aa3e0a7eed385030a1152af8d0c30f9227e450095f0a40f28ec9608a57240d3f5e6ca84c51f29537e3e585fb29bd3e0611e8f809a6b4b646e9513d88860a0a81dd61120761f1aa55c38d04d942c670790c31402548c51e90b11d1a1f2aa8cc2cd0596461a985c7d7039e0b2c9854e69a49639a296ec1cf25b932de3e384e5245158b61e9873d0a1d56e65da95b8ab771b24add55fd8fb257f40f987d0ac57180c7474d159a1e345483256298fb20d041648fe6abfb222cafe96290faa2ed4b15962d16ae32dc3e84fdf8fb2035c19e947b865240e295acdfb256d32de3e387c90fb2035c5bb8be913ca4b5c87490c7242a27e450095231482433c1a391dd29da546c91a942d1dda40e46098217196e376457e90ad06520ccc5a382cd193a4ad464c90190fae2f1c3e692c12b0e3cd4a3d90d31fbe29cc4b98e052a6654645b28b672956095c13e913cac5b58acb1487d52bfa1f1c3e487d901ae222c3d587a90cf61f441a391dd285a3bb4b168d3526b21f5c1668dd9246534d63ec83471dda42b43ea86352072492c8108f3b1a6a19ec77d961d1e920d6c16a835d0fae461c71396171f86572c3658fd71fba3b147d48e3f1b76180c82b8db923b233f2b16d0ad0f92473c023835b2c064062b15c4412bfa58a4b15962d11161eac3d496311aba1f428cbcef90fad357636487d50c6a1f1c3e487d901ae0d1c0f9942d1dda40e4856924b20323cec8108d351aba465cb1a4d5d8f921f640f983470c6a55d493c8d750fae35741c792592c661e7c3e680b703a24142b1ac3d10cd158ce9b882a5042e091c1455631ac52222c3ea9631079637ec95b56318d924bec3e5562f8fb20b2c77c562d8d9211048b0562b8eba58a4afe87c70f921f6406b87ab0f5258ac22086c90faa18d43e387d901ae1f5c3e8834703e640e492590212b7a55d2b15c7d91df607cc3e856298f8e1f243ec80d728061f42b13cd112295589667183d1292d551685a9544a5ab292496a54a9a9522f62b0fd0ad057e4062afec7810f953ca63648f28a07f) (ReplayFast.packedGroup 6 0x4764b8687d723361f24b7691e30fa15c36b8696a90faa5c543eb86df2e2205ccb7696c723b25bec0ba816f089e021c3e88607083e3d4ca5e8fa527524b6436a87d923c65c3c0f996b70f9255cc2d295cd278235d483c85b10c7e5bc476387a928d55c56b7681752e161f42b88c7d12dda05d4b8887d72e171f6419f970aae271f640f98f02ae235aa43ea87212e1a5aa43ea86df02e65bb4b6381752e1f1f640f98e8499c7339c671919124963cb2b86c1732dda1f6c1c48ed0ae1707cc77657098bde4ae2b83cd75239a105c2d256f7adee1f628ecc5550f9534b63e68607083e34b2b7dc7d12df61f3420f91d902ea5bb4b8351d98fae1e8c25e91d90f955c1e3ec833f03e63bb2b82c7c707a6409a916c60724595beeb7d87d8ae071f6c1c38ed0ae031f2c2b18f7cadff3d743e456fb8fa25bb4b5487d502ea5bec0f98eed067e5bfa81bc4b7206d5bfe776919f1f7a5bf6a4687c8adeb07cc8f18eed0f9212ec9df56fbad521f540ba96ed0fa25bec3ed81732dea0e2476856fb8dbe1f5c19f81f31dd95be65a493ccadeb5aa43ea96f50f955bdeb5487d502ea07cc8f18eed1f7a0cfc3eb95c122ad5bd63e9878b235618d4a1b53a7a74e1f1a905c1230a9a1f1aa05c9e30206279299cc6311ae9359eab98ec722c2359c99c56edadda1f2a7d2c4870da611eab78c63d1aea3d4cb788fa4addb5bb43ec52a9a5b23ef42968dc0a60f408443d902aaddb5bb42b187db05ae0b549a652118c125732b39c63d2ce5598e5189544addb5bb485696a90faa05d4046808b0fb24e547a487d70fb61dfc3cd90092c9e40642e687a90f56598c24084831e725bcc81c8fbd20ee1f4431e834724223d4ab31c08b011a3d243ed8687215a5aa43ea877f2c9e021c754939500fe05d40b7844f2cc65bc434387d70f363aa43ea877f0bde42b46599307062a492c954940b0e4252f43e892d9054a406aa05d24b0faa40848149075094a36546b88631281652f2983c7d70f3640e4a348fbd080a1f441a387c92b9a451c98392112415598e9a68d7b193235c48da92d907b6598ab79d24b23215bc635486a508f55bbe96c963caddb1f640f987d0add7507c9a656e989060f4484e4cc19982398263ec3d31d1132d665a8c7d1add3f2ea248fcb262d5aa6b5487d905820b0c9a656a9ad521f440f987d8adcf1014a3454f5880a35d291dc7c722ca352639e84ad254939261b98e48a5030cb4940561ba292586aaafc37304360e241b64ef1a8ae140c7fe50b7837a45ca811c2a525c55aa6b5487d302e648e43e38e6f20461f448cf87c922fe158c3e5566b8f8e13acb3550238fa21f2c2eb923900fe1f1c2f981752c8e467c3e494dd1d6605ccb548eef1f7a1f4c73783d31d5a408c85785cd0fb2113cb3590b70eaa1d6c77890611b2a557c6a4923b29ea35c47a983fd28d13bc6045808d1de542de2eb81752c8e48e403f87c70be60f4c7ac919f0f92150475981732d523bbc7de808d0fa639bc4459023216e17343d4808b0fb23bcc3eb90af07a617cc73790611b2a557c73d82a525c6526475c8ef107fe161c78391d91c9a4c7480c50b7842e1f4a881c3d32045487e9508a312176383c90f95af0f96440c85b9467262e361497056a980fe48e43e396a90f955b96152828aa6ab4d543ec5483814a520ab71c40b1f395b867de9686adbf078c9f187c9068e33acaec87c6adbb1cf4807547793f21f244af92ad28ed5b1616496c4aa8728345058a5d14be519c2da8fcca2530f441eb8d752252550a8f4d68723d23bb2ad3d5a70fad5b6e25696aeadb3078c8e956d3a8ce5b4a7ddc7d7067e0b247dd4fc5845a473a689c1bb20cd39261c28e489da70e14769508fa11e344c7e24f718fb203bca014d399a7219a475e8f70a24b088489256d780fe023c8d256d5810e37729e2d1a50bf6102c4388ceca8671f641969432a8e71f6c36f94729e633cc49e255e79c021b7c3bf95e6a4931f1c1e99248ada73f4498b87cd1afe51246b94d918e8a36427f5c19906863faab68d28d027e466ab67c7d91ff63bb273fc7c91f661fec73f51efa3de1f5a668c13f264f1f2c5189326999b1f2c3c0840b211532a66548ccd19a21f92b66d421015e35cab25d02125ea492cb2587c6ad971f34ac383851e3a4212b61d6c30fb55b1619a96c4ad93492c79656c7ab0e1e7c76856c583c64a02a3ac7cd148e3f44a3a55679c66559a9e4c7db0d024f22b61d11b0efe4022b14d24b2c515b0639e938ca5731f2c20292b8ad7f07cc76a4f4d8faa06f47a656bd8462085c9c087d2a7b71f4415981d127b55aee1109644a1571f640f993ecac9f175c2e79008a1c72d345af90e3268a43acb2790aaad73594c3e5538da71a1f52b5bcd95098a4cd2b5ad0ad0dbe46c43ea55978fb6565c7af56b39b2a02dc7e256b1ab0e0e1483c56af8f8e459481156ad8c0a3c12b55c7d903f24aca80fc6c90f0e1cec2fa901ead5311048d251418ac617bc8a056a78fb250b4b52d6110f8d5a8e3ec82cd1dd95256a4a8ff4ad431f440e38e611982398ea2682690f9a36e43038e62ad3f07aca16569d87fe51a294bc7c906824a5ab32d6650ce551861538fe2a22b1f5c0e89114aca3050c0a28ffaacdb59b4b2854cf9c1e533a950d2a128c21f1ab4dcdd92a2d5a661e985f308bd5a5e91a87d0ad2b4e142f78ef49c07))) (q (q (ReplayFast.packedGroup 6 0x3d4c8a38d83202a3a4c3ce8f491d0940563e6901525b6019c8b492d9205e388491596650e761ce465a537d9d6a11e46dc85210a3a4b6cac39015211e4c6aa60c7d103e60a946c886090bce17d42f594c125b2406ca1d8fbd1d2240549be84871ea632d42a28dd6a6fb3ad46dc937ca98311e47aa84870976530465a55e1897653028a4c4bb0fa2406c9c18dd70a8a3c1a96dc2a526fb4a1413087d3045a4df2a60c7430a8a14e2b2fc5630f95411e25d931a98ff513413a8e5318fe40bc9949046a7534ea4b2f94c10f9a5aa43e882a5089e021c30392550f9257c46e387d9068e07cca1d939d25b2492c96d84832d061f2a730ce610fb13c967a4919ea9831f44a6095f11b8e3c92641c21719053c96b8682a50f9205d40b787d923c60d1c0f9961128de1f4c10b8f25289a0a2c73f829522915306af894c10f921f44b86838902de05d43e395e11b8e0a94116944d19261f643e887c920ae07cc6608d729cc33d248f15473a72a5c2aa60c16f02ea1f243e387d12bc24ea4b5487d52cbe1b7caf88dc72e1a1f643e585630efe5304a39966f202e08c438787d10f9207cc1528e6119265a84a929660a9830d1cb54844f0b7e01fc0f9939d2046492c93194c0acbf1f6c3e487d9011a022c7a491e30fa14bf6205845ea7531f243eb87d9272a478c3e855f1abe21f5c9d493950fb157c603f93a90fb257c416a82d7269957c622796a90faa4ea404395f10c124afc85687db25fa597c83a8087089e5aa43ea93a9215a57c430492bf25fa597c8f787cd0fb64ef40b781730fa205d40b695871c1636e403391691d6a3d742408f53228e361475f84c10a3a1f2c2b1877f2de64ffc3aa91bd1ae235f4313934d2bce325ca835075a0ee451c7758d1d28031f2c2b19400aa0f3294a83565f8fb64ea404395f11f7a1d0cb2f95f110fe4bf422796a90faa4ea40438609257e42b483a87230e42451c7a996e70f95597e3ce95871b221f44304844f257e1f6485696a90faa05d40f990391c1636e475a8481282e5bcc3e54e0bae1a05bc70553a3a82e3c1c746c5f50f524b3297ed3a9272a1f62af8d3a92be21f6c3ec82d705aa4d32a3bd5872aa14cde99b87d8abe3021c4b98e05218643a486395f11482433c4fc87c917d21f649d4970d16ae5aa40ba816f011a022c03f93951e92257ca3b8c13255a28f47e392fd0f8e279490a95111d1a387486893a30f9a2924b31938b0fa22c44b2f82a5068e07ccaf08b1d29a658f49ce90d5252a4b6492590232c723e746708ce523ea5a0c51990b9251e2ddcadc4ca5994a50547b14f9d889e3d547a985b91f3a56f46878d74a747113c043860724aa1e743ec93a9272a1f2485696a90faa05d40b787d1054a0d1c0f9963d273a4b6492592db2c72120c9d18f52a5fb1f649d493950f92021c85696a90faa05d40b7844f0fa20a941a3873d03e64bf4b1e92d91f661e74303925525b6120c8a391ef2c7241d425e96ee9f675c343e496110fa6085c1a382a50be65aa43ea817502e605bc3e68f251f663d8c6538e53289a071ca1087cb02d24a2c25697009e4b085c0f987c9068e0a9464c80ad269a32cca26827104ea394cb3080411e4a082aa62cee30fa5398e6c18d731ca6071ca268e63097a1f32a60d1932d0549a67a996e69b5f07cc8114f858f3a3e1265acec30fce1dd43b9565f8f921f441a3817502de0104b2f8ff1196a1f243e8834718da31c402096611e4a36ba99bc34703c650b2b66c1e3285d5c468568fbd05e641da954d0ad1b2a0bd483a56ef8c0e3ef43e4808702ea05bc2278f531eaa5bbc64c92a8a3df49548a391eeadd74394ade56ef8fa205d40b7844f0116021c15292012dde4b6a705ce0b2dd547662078eb49da73b4c3ed53a98fa205d49d487d902ea07cc776833f0fb205d4796924b23b25c44b5487d52d9a1f249de96a92c7201fc043844f0c124afc6ba8f532dce1f2a9d4d70b0fad4ef639184bb1d5558e63ea86df0c624a2ca2c571182ea07cc9e051d982ea05cc3ed87d92d9a1f24b5487d523b21f5c0f993c1045a5ac63ed92e5212a1f3426296b0a3b347643ed56cda3c61f4280bd5870712405aaf0c0ad023639fa7cac7cd00ce3e543e59587071259ba6e5ce370fb55beeb4184812dcd5bb6b589094ae1b5c34b7691e30fa15c36b8696fb0fb61f34b7681731c6d57463e587d32ba246aab7dc07f2df65aa46e596ed02ea57826e5c087089e1f2430487d50fae1b7c3cd944b2b9a35d47a996e70f95512e3eb863d288a512c6e555e1ae161f42964c7cd016e597c96495e119225b32652cca5194e4102b73c5ef2dcd56a66ad9664a3b31f640f98f02ae1b5c343e991d92df65bb4b5487d502e6113c046808b010e4ecc20f95a92e2258e43eb87d1277a3d4c9d4933724d253043e982a526b2181c6bd92011c860a2c36894c52b9a478c3e454c19ae21a7ca60526987b6478c3e453bd8fa64cdc9d2563982ea5bb4b8587d0ae23181c3e994bd266e4e92ad4c0870c0e5c343e993b32df65bb4b5487d502ea05cc227867f2b525c443ec970d0fa619fcb7681732c72021c30393b32d521f540ba816f089e4b649de96ed23c61f429dec7c907b61f44719970b2dee07cc9de93c120f21a949345711a97a1f44b858f2d2dee1f5c92594c6ae1b1f44b76970d02ea5c2ab8ac73322bd440e88187c6ae1b) (ReplayFast.packedGroup 6 0x54ce5189206ab3f1f5c3d1959f2e0d406e02383472035510ea218d9f2b5e54cc707895f18c255fc3ec4c6180ee51faa21d44318c231a46db93af1c5e1f42a21d44328ea4ebc3ec8e0f12be3f143e84e2f9c1e257c7e287d89adf35bc71794f8a8871f443e387d928864c9c707961912bd4c9e9d7932729f6539c5395443a886358c3eb84c5197e27943e3928d027e20b43e587cf2b2a17bc27a84f30fb254743e393af1c1e505c4af551dab5e5474707895f2c321f42a8ed51d0fa259448d78c7f2c8e1f544fb92b91f923c247048dbf22ae0ffc6fc859720f2371c31e93d2a887510c3e6813f0f9e1f2c0a18145197e1f1c946959509ea1f643e896cf1e5a46bc1a1833b06661f543e696510286051441687c72c3232bc3e6813f0f9e257cae88e0f04423e9c9d78f86995f4f4ca968caf1f05510e3e68d630f8e367c3e8813f028a050c3e49443146228ec0cf80471b820d1c3ec5417ac321f4263fc7d9068e5b3ab24c2b300d60724b245619855a3f0c11b9618a887035c3ec4f5d9c1e3f226b1c7c721561f4271dc5ef08161e2c68d547598c631ac6db557f83f607f46db4f879e5657729e9c22d27a55476292851313ee2834a8e4dbf8faa18c43909306997f32fc6328c61193a36fc65f8c65193a3e1c65f87d918c2327488e8ed50fa136fead793af1c0a25cc6df911d0fb136fe7fb947eabbb1f34524813f146229ccaee5535aa6a53ea65fccbf1c1e257c70289730fb23f143e84cbfa75e36dc16a87d8aadf3ce4b2e4f8780fa3fdcaa04fc3a23a3f0a6dbcdb71f0e55ba65cccb9197e09aa7c3d133264d4c9650095229b83370453994fb264a3e1c6e0918d1b7e55fc8788150a64b1f34524815326493346a958e1d19a229ca992ca5d26494c1e98387d4ab5f1f2c51895af29f651d409f8a729aa342b416493009a973ef48f45169846259a27a6d0af1e99427e1358265213e3b148b487cca3b307cc3ec4f4381c2021c9b687ca9edf063c0cc87e4ae1f42b436f92e4a78f4f1c3ea52bfa51a15bc801542f9f7a50ba92ac4e509ea503c3e355f18f9e182478253a98fb644cc71b528183c64a026e9c60f083e421264aca5514d54de67a99676a7bb12e49ee4ec18fb6086c7604df39be64de2648cc91192a099a63dc7d1059a4d9c7fd8c7b1ba5597e3ec965f0fb64ea416b82d526994ea6b2f87db27525aa43ea817502e6113caf887d7010e372c11687cd212a182426292552b0e4afc6d991472e1e5bdc3e8570f8fae5c3c3e84d9199aa1f2c2f7943907fe12ac80855f182e6562cb2fc1750fb2597c9ca970b0fa1597e3ec965f2752021c304807f01160234af88dc72e1a5aa43ea8175089e1f5c6c88f6f1e86492c8ec8d4b1aa21f440f98f2d20723d247de83471c76358cb5487d527523dbc7a181750fb2492c3eb87d103e640e47de8e3b011a022c7968f4919aa15dc7ae95f1089e05d4b5487d52e1a371c9d480872cbe1f647b78f4323b21f5c36f924b0fa207cc81c8fbd2b4e05bc0b98d51288605b410b8c7f0efe1f2a7aec7d3256e48c26b1d1711ae20f6c84d8d631eba505c23c4f5d8faa1f5c36f95a719ce38ec6b88f5d1bd243e4346842521ee33a47bb944f203241ec97395991bd5476692587d70c124afc8ec84811ea612ec98d8fbd0fa207cc81c51d98fae182495f8eb508f24b641ed87d1054a07cc80d8fbd1c7635c48ec840f208d38ee3eb86df1c76130437a90709e873dbcb5487d50fae1b7c3ec965f00fe4ea4043844f0c124afc04695f11b8e5c340ba8f4307b61f4474a82a503e64e0c6a8870b0e46451c6f68f5323b2423c87d8eb523da35c43468db90dee35ec9a68dd92a0a592480b90190b7e0a2c97386d122c14e0e04395f12752113c0ba96a92cbe1f647b78f4325b21f4415281f307b61f5c3ea86df0c124afc9c184c1097635c48ec8d4b1cd61f2a8eccd751ea647627a1c7d71b221f5430492bf08f23d0c7aa8fbd0e861f44a0b81f30faa1b7c81c96f30f953d563eb92bf0faa3d0c8a386df263612ec7aa8d4b1cd61f2a7b7c7d70fa21e743e695f10e1a1c1c38795872752021c6c896a90faa1b7c3ec965f089e182495f8dc72e1a05d40b9816f02da0a940f98f6f25b20f6c817943b250a36e40338eb50902382c2408e950faa1b7c304877d1ef245c46b891ed2132394481b90af0f8e3d4c7e694c724964102705c7d3042e382c6e3958704d61c1c3ce87d50dbe492c9158d831cc64ca4643873d208948ae7a98c7f0efe1f2a705ce0b1a9635d46c1922b295e4e8a705ce6b0f954a16b8696a90faa05d49428e0b0fa6591c3be94c09edf1f640f9879d0f9a57c438687070e1e561cb5487d50dbe4ea4043844f0c124afc6e3970d02ea3d0c8b492851c161f4cb2391e30efa3dbca63954b1fb531fe3e68dc71a96513c83d8ca5215e31faa60c63520413dde3eb8609257e15d474a8d5707b63ddc7a19046acbf1f64b2f87d7272a05d4b8587d0acbf1f64af887d10c76113cb54970d2752023404580872cbe34f46a18d410faa1b9c66b8cdb1b8e05d4a6093952e1553063e882a51b2218243ea94c10bae1ea4a238eeb1a3a5002a23c7d103e64afc3ea91471aea12eca2387d103e6452496c95e11e0e505c80c8f492de9511e23c92d920364e0c6eb874d288d53063e881f3054a364430492bf29824df42408487090a)) (q (ReplayFast.packedGroup 6 0x3b5287fc7cf265643fc2278ed4a1ff4a3478b87c721561f5c87f919d0eae509c3e5519da33a3c5c3e390ab0fae4cac1ae96871f7a1f3c304835f251a352c3e681431a121f2c9e19171284e380c925832f1afa34fc6a387a90f561f54a0c851d1b9a585c7628eff206943fe726875d21fd46761af835d2656524c15686d1050602148ce87570eba352c3e691330f96473c89590ab23be3abc68387c724964dfc9c651cf86be473c3e7835d26560ab41418085233a1d5c3ae8d4b0f9a1f2c2f7928d226635f48b8900129261b443eb960d0fae0d741af91cf26560ab41418085233a1d5c3ae8d4b0f9a1f2c65e91330f9e1eac3d494930da23ef48ed835f06ba473c99582ad050602148ce87570eba352c3e687d70f9e1f2c8998d7d0f561ea464694930da213046b88cef25f649843e9814306ae373c3eb87cf1e724c046e393d3055a554ca968f8300d608b413695d10482524a6e7cef30fa9476ea1590731b8e476c68391312ade1f52b06d6872c1a1f1c6e794dd1cb235c46778d171eb2516c6ba4d4b8f9e4a343028d4b200217bc3e54d4ba65647a48b88d4b067e3c746a3519da51a509c3e54fbf8fb23efc8ce53b78fae072c9ec54cd8ae65332aa0c79b2cb1565e3bf9596a3a7035c8e9564183d60c9ab1cd1d92ba54afe762828aaa03011c74f55eb9fda46ba9adcd95098a4d6caf5537b83f64dea93ec7d726ce49f2930d26108b55b8e24285f92dc5342694695950f9534060f987d09a5f1f542529162ad5f1f1c66b8cd50e7a0f34b574e578f921f343eb83411cad3b46ac3879b1da13f6e3ec81eb253d369e22791d91b4d4af667492bca66b1f2402393349b431f640f193ecae070b24b8156f785aa5202a77cb110fa2435486b94ef271151ee19d947aa32f340c3e94dd18fa20a946e84e2d81ae42b4716832f0faa1b7c8cb55c1855208ac14156b18f9227dc7f793249a57481ca9552c98da2472264cc7cd0fae0b2472b531381ae4c4a7b4d449262e35fc7b451d9a3b2326496487d72d521f540ba81732cbe182469587d91e5a07cc92593c10f963a94b5887cb193205d479687d9249607cc03f92c90fae597c76296a9089e4b8c81a56b18fb6372c11687cd212a5ac48c484c52b82561cb658db308de5bdc6b88da11fb634bc69e8d412dbe3404684866e9a5732648f151d99932478c3e45035a4c65beaa67d4cf2175326664c87db0fb20b5416b934ca5570f649554f6987123da2648c7cd00ce324481a4f6984363da264cc7d9193201fcb2f8ec52e1a476441e92e3010e113c69585bd2b7a54041a387c922e2173c045808d1e92304c95f96a925921f5cb1c8be913ee257c70790c321d2431c95689731f2e590452090cf25822924aa093b71c3a43444f28b770faa3cd45e38bb516ae11947bc87d316923b8c9d88afd2712487c9e64d2ba3b20d1c3e486092cbe3b1403f883d25c60c540b681732d524b243eb9639257e3ef40ba816f089e34ac3e390ad0fae1f54390863129621f5431887d70e42339c3e486090f9a3584235848521363cbc6ca8f630f961dfc2b18dbf2c6217bcae585e71aca3f347838d6b02d251147d854b1a9621f2a695cd2b1933597c762807f23b220f4971831502da5aa496487d7215a58e40ba844f0f961f5493196fb2cba223ca58c7d50efe17bc83d8457215e52c2b1ccfbd0faa1f6439e8347107a1f24971860909ca3ae46ea96391ea5540695f91d9215a5aa43ea965f1d8a35f43ec8be9068e20f419d83152a0218ac5bb808b011a4d347a48c99192e4b8c6098ca52d821f2a652cafd13ee36a403f895f1c1e430c500964114824b0404392ad12e6533c52493b71c3a4e2486390cf21a605cc0b7970d1ec602343e487cd2d521f5496487d71e6a2f1c5da965f1d8a2d5c0ba816d089e27946528c851ffa4104a698f8907ae32b401d90f3026e56aca838f9502d2174c2df921f199a5be2a83d041190a32943e387cd2a0e3f340e3939719061f4aa80d1d90fb20d1c3e4950109ca3ef485692c90fae5aa43ea965f089e4ec49cc808b011a1f4c7a4877d2c4218b434092591db6182497a8d5f1ada1c246ea8fe921063a84a7185011acd5406a8087c723b21f6418a8d7d215a4b243eb96a90faa05d40b6844f0efa18b434095cb279216fc3d49399269a569464b8edb0d92515c7fe53c9a15a5aa43ea877d0c5a572c34087c70fb235f466b8cdb02ea05b4227807f269a569464b93c91db61b2480f8ffd0b76515aa80d3b10fa5515e783945708ad4f2e856958706aa3b6a95fc7d9010e181c03f808d01164b243eb879d02da05d40b792bf23b23ef485696a90faa597c762844f068e20f418a8f490f925af426295a7051641e483886d10e463d4c9e590ad2d521f546a1928b24454f2e9e584190b4a11fc1ec91cd0f954f2e3eb879d0f92569c26290710e463d4cae0860722e24f2ca8090af1b1a346499f5277879649da9d7c7d50c6251628ecd1d90bde1f2a8ecc07f25925aa4b2f8175089e47643eb8ec50fb207cc97195bd2df61f2a8ecc7d903e65102718c7d50d9218d48b095bd237635d2632cc6b18ca1f6c1688e30a5934b240ba87d923b20cfc77652c9a72a1f62a3cd4790fa932f6b2491329caf1f243eb8fb91cae32f49645617852e585a86ad0d516222c72a21c7d9288625cc70293af2b5e55043e8957f2a35) (ReplayFast.packedGroup 6 0x4d341414cb983e61f5c1c68cb90fb60ae40e8904f2a360b7c8ef4cb98f9e11043eb833f057207cc65c87d7071a36d43e487cf0c120cfc0f992551d1e17b43e54cb9ad0e1f1a9e7c13f26393c0615c833f03c63c02640d51324fe384a94cc7c901de4a6464093d69b5b42bc25687d506e636b2881c7c70e7a440a854c4f1215156de23f91b52b6d528e20583d71cf156feadf87d69cdb39b4a454e0f9c1e548ca5193cf1eb953ee51887cb284653ec7e88a492a1d5b167ab877f1ebd513e3ea8631289d586eb0d87c89adf25cc9568e189bf7548c6e18e0498e30a9463881c71905586e13a82712c3539a6a878dc32175413e3eb833f209d59563ec83412ca94cd63e4819d26695a962f98f04a5371f6494d96a4adb71f1c39e96daa04b40943e34e31acc64b02b42c7cf09e63722924c5fb24915b6e1e696daa9131f340c99488a9bf1f2c205878b29bd36d66da87d6a96752cc3e94e059c0a548ca5193cf2b2543569fb8a0129465ac44f295929a5750dc3e953e98f8e278c7f793e8a86f18d43c59437235543268648d2a9b8b385cb3190cf25823712894d1290f8d54eea9d87ce9f2f4fdc7cb54a596665292ac4cb332b11528659994a0a7174e2c86a4fc1a7162c7a9c4d38921a946769c48b1e9c3b29a470e54fb94d253ea6d4cda9147d36466d48a40a18f36a486350e9a1d228fab31d0e91481385e87490c6a5434a8470b50bba54242ea709d2a11479383e7078e12a187383c8614e059c0a384a6ffcdff2cc53cc679887d4a923160ca4851c3a3861f62af5d5eb0fb158eeb1d87d8aa8b37fcaa252f7a5ee1f3ab03d6070f953e167a48f849caf395c3e654e1a9c21f4a7adcf5b0fad4ace95987d8a4eb07cc93a547ba8f61f62684c13f1a114c4e98987c8aa0354043e4532da65a1f628e9d1d30fb1336e66d8d909c6f38dc3ed56cdad9a1f62af2c34d2bc93bc68578ef0acdf59bc3ed4d1383be344a724c21b1c915b66b6c87d8a6231e2498856bd845a5af2b60d6c10fa95a7eb4f87d8ad970e24b655659acb21f6aad2d5a50fb131e604181ed01f231e2a66c68329994af667092bca5ef111c97b4fcb8dbe488a8e1c0ef215a44848e187d6adb71f1c2f696da9a57433c6954dc5aa563712695cd2b1b893d460f58f50a7ef38148614db5816e36d264ac7cd148e3f4464a5467a8ce5a449fb8fcaa7e3107c3d193f0a3fb43a48638a41219d3e163ed90ad26ce3fb43eb8f850fa959c6b0896709d233a448fe92b70fa21f648ce95990f9547f674891fd0eca1d7c2208fc0aa771f2cb46840b0bde54ea7e0c7d90fa207ccb5f91d91f821f248e996849f8313c47e04e918fb23a440f987d09d233a4471891fd0ec61d943e58e690f9e034c6fd903c9cd339a41978d6e9bf735ec3e782d5269a37ea748d1fd0f9e1f640708e311af61d8c3b2867b04621f4415296692d7e07cc045808d269a0a2c7a490d90392092474887d103e60a9407083852cda5b1419f8cbb19724dd480e8e9a9d234f0474881f3054a1f3c09f8feb289a51f46618ccb199e41fa748ce911a4a3cb26fdc7cb0f9e038415f835d0faa5a546fd4d259a4a39a274dc1c51d36378a748c7c90f9a183c7484e318fb247f471887d103e64fb2718c7d10fae47f43e780e1256e35dc3b1889704620a94b5f81f3233a0a2c047808b0da23d24796833524960cbc9d78e310faa0f2c31a93852ad64e5c8108cf519e643fc69c9003233e51c29e1c6c907963f72a38cdfd1c714bc63e5840b25e147f68fe87d0a16b42d4a3851fd8f8e1d9444b86830d0247f436493c30886468a8fed19d0fb1468e3e585fb0816468c8fe9010a7875afc3ec5081a1021f1a6a5c781244557ce3e48dfd1b2a57ca96ac4e509ea46bc3e3501ba0361f428d6d1ad2d4951c6a3892d4a33b08b491a53e1a7c235c276ac7cf22e2565272bc7c9032a04fc0778e56a9c31e2ca7053d99eda1b44145542d8fb20d04a1654598fb619ec3cf8eda9d5b0a947d755d7ad52113c747521b96ae486ab81d7030fb53d6e1c28f5aa5670cbc06b8fe699c71f543bf86df2d0635d4447934aa37b0f6c30491b49ba7374c3e652cfa15a3eaa833c7cd0aaa181c8a654959b3640e2a32ceff1d714c6698c87d6aa371f6c1169092a753561c1c29018a097412c3ec4c6b98d6318c63387db1e924ea272dc7d901f23c0a87fd32b21fe396c75487caa27f42ac3eb4e5b8fb2396c89f8e5b0f9e0d7c152828b0da2546c89e928d28ca5254a328e5b0f9e0d7c152828b0da2546c89e87d919b635e466c835706ba4a3483387cb259e0ffc2f791bd0eba1d44a4c84591a6653646dc83d31a2235d413087c703a245ac3eb932d19c552563e98401292a1f2a89fd13f0f91519672d835f054a44f4946875f284e1f2a72dc7d906ba467c72d87c8a0cf32c48334cff9fea4bec71585ef19fe5192a4ac5ef0f02525287fd0ff0fb13a5e3e784410bde41b26b7c4a50fa943fe1ae932b21fe467c3e48e5b827e1f34307814702920d5c1ae928d054a472c9ad8171011a396cb858d6f1d2e1f5a87fd0ff0f924cac89fc7cf06ba0d1cb4387c72c221f4c8f48eed227e492c959961d06be4a34152951b2d7e11041458c8d0da245149f985f307a6575c77990d91d721d743a886071d5a072475787cd1ea651649ec50ff8f9e4a3499590ff0ebe351430491711b4e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2cb298b491dae1f4c3ea8f35178e2ed45f48b7714e6558c5838fc11d3214ac6fe86070f9a1f6496c917f1cba2f1cb7587d50fae3cd45da8b7713f23ab490a92ad08e625cc305860310ea11a423892fd13ca292475c895f1bfe4fdc5008dfb1c62564ca898a5129ee38748638d91219e43449c5965316923b5c3e98ee314e6558c5838f1921be4d14875964d27621f4274ccc151d323ac2872c71d21ca597274cd3b10fa159363bf8b490fa63cd45f487d921b62d345af964d26a64c545e88be11f363ba474c8fe51bde2f745e68bbb25a6486c79192ed0fa21aac0f993131f7e408cb2e92a8aca717bc20594689d735bac75c4f199f8254fa75cc7d91d72085c91a87d09d731f643ea91ab046248d43e852fd8fb24bf43e98eb90fa6085c3ec92350fa13ae610b87d50bde1cf475c94692d3a1b4436786c51b763b1c78c965f1e6e5c3c743965318d6447278cc7d50e7a12b497b8f1922ae3fa2756d6eb0a5637f430387cd0fb24b648bf8e5d0fae11a475687d50f8e12b443a86030c1617bc881873d2d5e3ae4b4e85c90d9e1b14aef91571d8e3fa6315902a9d5b5bac3ec87c725fa1f4c10b92350fa14bf63ea85ef2c0d5bae3ec96eb01ae500c3e856eb88d21f643e396eb0fb221d423487c707a64bf43e986070f9a14ac6fe92d91d5a1f42b75ceb91b5e1f4297ec6c925f955c65ec8bdb2ae247e439696ea9d5b0d1c9bb8ead1fe2461a7d1cfa3296e1f4a7d1c1eb1f46535c7fa4f8b8fb64adcb02537ba6f65752a1dc22d05521f643e8943b03e637540e49480ad174614aaf558d842e563282fca4914a21f349a48e1d28ce586e518950ea1c71f4c5a490e2a207440c3e34eb7a15a59127dac7d905923ed2881c4ad220548de3ec82bf246d33e667c8cf725f93af6256962ca91733e4a454e35a15a38d289ad6ab226959be3ed86df2cdd3a7e06b8e9e9c730ffc6fc531f99c233946748ce29a4329d48ec8a72990308b414552039c56480c6ba50d593ee1f2486a8e191901529686a90a09ecb3d947488772a14327dc3e4897312be4ab470c90a0a953257c9568f96a9ff0afc16494ff0fa94f469e891f9092a52a2949d5912526529282aca5129f53ac657e8f9f294e52948714c678fb2319c63180dd2bd5583eb0787d2ad3b17bcb4e4f11992a28cc903523d8fb20d1cb434dd58fb207ccb0e52fd8bde4bf2699c37329355c26b8487caa48315543e556ddadba1f52782d6a9089e3c1279ec21b1e7941ee3ea86e120f55b5e19780e5253932de3e385ed196d413e8b393f29aef1f3c2b19594993f4414a3395629fb337f43038e64a99353247ec4ca19942327c8215175ac2247743e3533da15a1b7c7d5933d0fb1565e7ab9596a287450c3ed563f9b3603d43e3963f0f91423636494caad4b5a943e755f3a10e4cc4af9908ca14325cc8508c80ac830cd4b204da39b461f429edc7d103e64f6aa50d3ad294145fe22091450f9218248bf91750f8d5ac670796b113c950760e8838d0566507286ac9f721a954fea5293ad96222c62968d2d103e64eb415291d91db14b463e581f3275a4764152828325a21f1c070953f275a47643e981f32576535c2f7840b0f0208bcaf58d772c4a52729d6d53f25a21f1c07081f3275a413c77393850f965b5c82781f3054a3b62b6bc7d32576535c2058e7925971f2c3e9840b0f020f441e5949ca09f4b443e380e1011a022caf54f3f8fa61a0c79f4e7581fa3c52968d2d11cea3cb482792cb0fa65b5c3e552cba2f20a940f982829ceb445416082c3269a07cc73a8f371fda413c3e992c3259649043e48d331dfa54fc95d82bf0f961f4c3c096050bb21f2430484e51baa1b443e9840b1c563d4cb4c4d33858239d479b92c303e6445482787d305864d347f692cb24821f2477e86d12a7e4aec1528ee71a6637f491e8f111d621f2a91ec097270a1f4c91e92d920aa0f5c73c840b0f953c467738097270a44543e98f111dce528c20587ca9e2335d478883d720aa4b643e587811a424c7c27f84fd1c7134ce82787d30f96102ca9f82c105864d3473a8f3725863994946904f0fa607cc95d87cb0f024b2c3688ee7270a454c7158d331aea528e9c28097079e39e2920c6d103e64904b088ee70f964e1404a94a2a5970b04161934d03e63a1a73ac1f305820b0c9a68e751d0d429e7de90389ceb024c3688dbb1cea0f4c73c504fa6ee0a940f9904f05864d3476c504fa6ee4b4415281f3207a03dc9a68ed8ac0307cc1a39600a5a354fc0f99115065a0cbc427924b06561f1c968808d011e01fc0459023209e4ddc10b8ef3258647fc3e596d7249e498c6dd8405214e1f1c2fd83d31dfa4dac85784a720c24b2c6ba8d951d7a3adc75550a78f920d1c0ca90a728de586c17282e920bd413e968832f0f8e1f4cb6b87caa5a30cbc3e3884f054a07cc143828325a23b648bc87d3209e46b4b458ee724821f2c04a93c4a09f07cc1528ed90fa60a0c8bc8231050e1b4419787c72a7e44543e48efd209e4a343e58781278a3e2c7f4840b0fa53fa67158fe9012e3b9a827c2a503e63b643e9904f08161f2a7f4c7c90c1213947f4504f854a07cc1419179065e1f1c73a83d31db21f4c11882870da254fc73c80970f963bd43c096250ac646faa9fc7db071254fa88ac7d703a20cfc15c9115209e32e40f982a5205a3acc170917922e6) (ReplayFast.packedGroup 6 0x456c7d4512981ae590279ec4411e79525e3ed879b28093c363ec9671280533e68a387d50dc634ba79ec7d11e7a1b2420587d70bde4b643ec96112ce20d1c3e38cf9054a07cca018ead28823c343ea90ad1b7e18d43c5934b292e44a404880971d0d33e679e87d10fb258443e383472ce21b2467c87d70bde07cca018ead28821f548b090ad26a1419e3ed86df20cd4b5e3188704a0cf3a04aa04cf183d65632b73c2a51bf54d969b28c829e7b110479e4dfb83e63b6279ec7d30fa2085c79e87db0ac61f5c6fd87d922a207cc1a38daf1d96510491a9034aba74b646ca852920a5461e14b918703e6574ab13c7cd0aaa16acb1396e69d4f5594a7d4f3d888217bc3ec8f3d0ac61f4c94685550f9a3a9c3ea969704360e247af8f570fa20d1c3eb91891b5e42b478f81f32b7a594e8c99441232159deb3b93b8ad2f58fc06b91029e7b1f443ec8f3d089e5afa79ec7d91bf645443e88f3d2d2e42b46d787d72ca637ec1a38ead19e15a5e3e887d91e7a5a5c6fd87d7068e45446d790672ca633c499b8afd17d217bc78f81f32b7a51043eb8dbf148e1f347e889e525ae385c86687d516221f443e9821b1dc62d248a3968328ee46448e68d752aa23054a21887b2296460425e90592b0e2c146dc8b570a364c1458c8d9f04ea598ca99954921a6334486b951f204e3b5ca5d56979bf61f5c1a391511b5e1f4c10d965319e217bcb4b900123b25afaa3bc7d5232236fca3b96c499e31f5483387cd0bde1f1c88183d30e7a12b46788cfb228e46a48158dbf0c56473489c923aaca737ecb29569799e21f543e683d30e7a13ecb4b9515235236fc68856978bde5a5ca454d118f9a47346ba914b080a3444b4c51a9895a17bc8569157259e3bb41ff932b2352354c37995ac9e7b1f443ec8daf1bf645441a387d304361f5c2f792d91e7a1f5472191d92002148c78a920b2c2e42b436f9134ac2f1f447218d211bf61f5c3e987d904360d1c8a88f3d25b217bc8ec90010a463c546d7920b266e2bf44fc90c70faa585c4f292d71b3e598c8678e0d242a4ab479a8bb517d22f1c5bb8f1f28760a940f995e512be56f44b9828b1f4e51047ae96fb1c260a546df8c151f8e54448488ff121c5390e3e896bf0fb144d689a81f12479585e1a39617266e17bc7218f2d20720b5c9958ffb1af24e7a905c7d50fae17bc3e383d30e7a12b4b828cfb241653d431887211b7e3adc80754f58bde53d4a4b4f3d87123cf4b288eeeadef3ab46ea96f6aca73b2c3ec4e9f83e6375474f9480a3031f343d191809d3f35f416a923d247549a667392689d9711048a89402a73f17bc9cf91651d79585e96c851b02463c52a1bcce119ca4642721d2d902063c5428d85231d794ed62b187daa0ab292482a505f9c26370ca8953f7a7ee38c4a3792150f8e278c709905ea12342449da837d1ebd5a9eb5387d8a27310648a54ff1a31a2922648c1952e1a0602a37d5132c3537ee3ec8dfb0ac61f6c2aa87cd251a14ac6fe92d90fa251bcb388c910fb21f44a3796110f8e1b242058dfd25b214ac6fd85550f9a0d1c7f885630fb6170c2f781f32272390cb3d87d5286e11a47fa96172d0d32461c4822d03e60a946488ecaac2f0b54b0b567b83e659eaa37c7d90fa20d1c6fd85630fb615543e685c1251a14ac6fe85ef25b21f4c1c4821b28de4c747af87d522063a7c84881f31f4d3ae65289466aacf3664ae29566a5fb199c97d5139a5b244e423484589d5b07cc91e56ebaa3e5622966c5ef0f521dec966560f8fa619ecb0755b38faa18d4ad9550383e646b267bc44119ed586e5248a512c363872949d5c92525519ea11946729f5409e5828f1899ef4fac22a5055aa26415267dccfb19ee409ab53c3472d4d36d63eb838d1b69438e57e8b110fa228c45a487d32a1e3874a7790691dae53ec582929316323ac487191052a3e540cb6956a9a27a0a0cb54906ca16f0b1c85b567983e659e26fdcb770a5627e46fe92d90fb22fa42398875255a181c4b987cd14924fdc5008dfb1c625bac3ea8bb51d5a171c2e68a731b8a54ac97e87d31692085c75c8f352ca6485406b8e5d178e564c2958dfd0fb24b64b2996eb0faa3ab42e385ef095a58b40918e9f0fa1564e4f295932a262944a7d938b1dae5c3c3ec80d70fa6085c3e881f3068e48d48118e98ae1f3054b8793370fa15c3e57e8b051f823ac4ab1895f246a1f4274cd4412069594eb7587d51d5a171c2f791029d731f342f787d71cba035c88152fd88d221d42f7840b28d25bac29587d91d5a17bc97e87d50bde581a97ed5fd0fb63c7c3e84ead8a5627e475692150c0e1f34956847312e6182c301887508d211c4b758dfd0fb24b648bf8e5d0fae4bf44f28a491d72257c6ff93f7140237ec71895932a262944a7b8e1d218e364486790d12716594c5a48ed70fa6085c77187d51e6a2f1c5da8be916ee17bca348dbb1d32597cb878f371f462bf45188b051f823c6486f934521d6494c4fc921512be37fc57e8b050bde51a43ec8e5d178e1f5c5da87d50efe593485c8a5f1ece160c87293b8a4a71f6c60a8c6b25ca3d24758911d24a642e4736953c9d3314ac4fc8ead242a181c3e692ad08e625cc305860310ea11a423896eb1bfa1f6496c917f1cba1f5c97e89e514923ae44af8dff27ee28046fd8e312b26544c52894f71c3a431c6c890cf21a2)) (q (ReplayFast.packedGroup 6 0x46143ec925d246a085c11891aa9b1b47346c651858fb21f1c06b87d528061f428bad1751bb248d2a3fc65f0cc24c1a92ed25d0fa64f14a3f925d0fa61e048c287c70d92337479f863525661f5266ed47f24ba1f4c3c0840b0ac617bcacc94b319ba3b54afe953aa4bb497474c83ff0fb2493c6d787d09d3351fc92e8f17230a17bc3ec8e9924ba51fc8c287d91e3651fc3ec85630c0e3b2c3e84f1b8f9a0e3405b8f1b01ea4dec90e8c8b2dce1f4278dd4030fa13a663ea8eb90efe12b4b4b927127e63af46fe860702464a5c3e652718faa1cf427584ed24e1497692e8d790f8e4614a3f92b31d3251fc8c287c71e364acc3ea877f0fb21ea43d5844124ba5a74243848324d20ffc2b185ef0c0e3a2c20c8d1b1d1e1d543ad8f5319b2147c2d291e70e725c5266cccd519b25a4c27c90fd0fa259b488095e29d331f341c680b708821f643e8966d1d32011493e4f1b88821f643e380d7230a0d04a3f85630bde3ffc8378f1b1bfa1f347c693650fa149768c2925d0f9a1f643e380d7068239cc3ec81f30fa139ceb1796a3071a1f44b3681d1054a0114739525da4ba0a943e8525d8f8e1f6406b9559230a497494e83331df6304c1a094411df23f7ca3f8e2d14e6257c8618e1713ca383cb3190cf2d3e2bf470692ad27b625cc7098fc72a564e2493492b30faa1dfc5da9215042e11042b18b770bde0a0c77f95bd206a4a8c5e490b324e6499c6a287d118f64ea40e88c8ea1673b544fc95fd2c6e2d243e88ed703a242cc8c1944ca4bb1f640f987d0a7b71f649ed91849d731f54256877f0bde1cf4b57966b24e146168c28eb90fa64ec43e84eb9a30a5a9c3e8505f9d8e4c1aaf7d0c3140257bc70c905f1d7146163eb947f230a110474c87d0a30b461452487cd15fa51fc5bb895f218629cc3ec8b5724ba3c5c95693c513f21f4c5a48a011dc657bc7188dc52a564e2476b90dd22fe1eac3d4946724ba4f143e98ec10fa1519e4b98e1920be2944a33902716ba2dbc9a98d9d29521f449e287d3042e2fa49348bc70fae17bc3ec81f32bee0a94a0196e726ee519488195d527a22edc6469315263a304c8e854a981ae500c3e8517fa8fe158c3ec917f28061f4292ec7d90f8e035ca0187d0a30b51fc3eb918508823a643e84ec1842e1f641a381f326ee52040758eeea30b51fc3ec85630c0e3b2c3e84e998fb217bc3ea9697068e07cc6d78e98adef07ccb7b547f8fb21f6c116947f05923b4c22085ef230a1f64a3f87db045a0b248c484410c0e4544b8587d0a30b1f348c28ec1234a3be43e34ec18fa63b043ea96971df551fea3f8a7324ba52a4693956d0fb252a40f58441234a1f5c3e38e35275955b63e993b10fa14eb620584410bde49a436495bd08aa199c8aec7d50f16531c8a3915c9a4f29cca3f925d295250fc3ed54a992be430c4b994a92bde38c4a9587db0f9a371452487d708821f6460a8b770bde2bf49c48d270faa5a5c9d691a50fa62d2476b8a3114762944ab681f30fa155b65f487d12ada0d1c15290271d623da4a1153ad8fae1f3469387d50fb217bcb4b895f12e652a4af790c31b8a38c4a958afd271249a4956844116ee1f1c4f29215270e384c9d681f30fa14eb65f487d1275a0d1c6d78ead0f165104ade90ad2321349e3ec87db057e517c69391850fa646b43e8525d8fae11043ec87db0bde1554303900124ba07aca1f8e3b1e621f4c9d887d09c771f1c99b87d0a4bb51fc2208f3d0c0e49743ec855522a22fa43eb895f2186385c4b994a92bde598c86792ad16ee17bc5398afd1c1a38ec22086070aaa1f648a894030fa138ee71d91a52d5a38044fc87d11c320d1c6d7905f1d6256f47e38d752a5648649c493ac9c77257c8618e1712e652a4af79663219e2bf470684411e7a181c92e87d90aaa45445f492ad0bde1f1c4f29215270e384c7e3952b271238ec0f987d09c774eb420586c929b21f5c3ea87d91c7635d475883470fa13cc63ea84ad088217bc20594e90f1656b4b1086331e6245da9d6cc150fa62d249d6940ca8ff1104a3f83d305521f643ed822d0bde3804971949907fe3a7c3ed91a50fa642dc3e84e9f8faa3a7c3e850b7845a42dc6ea94809c031f640f987d0a8ff1f643e387db28fe1f640f987d0a8ff51fc04280811e923ab43e853ad94623a9aa06d0271dae55b2934c44119ca49a288ccb5722313d2e7a5940ca61f561c9875119a2324eb45ae515b96ae438486e8b5d1dc656265a39026a75b4eb4ac44fc380ce09d49825365854a0d2c0e89364ac0b08b41189604a57b297c95e8a5c9b47337c67093de98db31b46378da29f5f096c7d7505b8fa60a5c94492af20b53ebe7d7807b1f854c2e1c680d70f8e12b42f6963f0efe158c98595d51af2446c8ad8e011efa1cf484082b91a6e41346ba830725ad55063ed86df2a81416e944905b2d8151b6a36903e9f973f2c3ed52b38fb20d0415c92b2a6a31f6c3ce966eaadb2ed45ab8ee32ad955deb3891512aee1f4aaf7d5ef1c1d3ac677694411dde42b46df4f9f95fa436c7cf95889e4b1f640a48f249d9f16ac76754f3a6a63054a7953b7a76e44cab53c7d903c65a9a812d02723c944a61a082c922513c9e7939024a2b717b439e84ad22b542ce5f49215148e1f345a487d321662c1c7e08eb1266e1f428b0c37d06d955de2279576a4f349e48af515ba772) (ReplayFast.packedGroup 6 0x7cc3ec4dfb855a37ea806c67b201935ee87490cea58707cc74c4ef78f921f5c0f996e7011602343e6860f1dee0f4c262937727620a949718ef3258635ec77e8e7b07b63c846b88d411a7a591c3354e99810e0ab476c4cdd85460a3c1464d99882a3ad2b2fc2ad1fee3b628ebc2a3050d4a0615c928101ee07cc15291790506344c9a64df196ae2d3488c8df09ab359a4b6ed17929d5531615c833f03e65a1a96fc2310cf64b7aa43d4872d354bbe4af92ee9d7343745a39025a04a389a6b7c95f1add4896ac891dca8db484ca365291a9b652847e992909f372edc3ea8bc726a651746ce90ef217a385485f8f9b244a2eec3eb8eb9298a3622985cbc70fae2d5c5db930b0fa931c63eb8bc718e14bbe4b992ad299d3ee670f87d8a03f1ea480f53399efe5a6a985d119169a2d6c75c4df196b637c2b51c0f72d4551b6a6892e09d734d149a9945d21de389c85e8bd917b638541898731217e4bcc75c55cfab9e5a6a95fc217257d4abe5da8e26a4ff543c93f90baa4672ef49195289969a570a82dcbe120b534ce2409468a0b743045ee905aa6873a749a14ee9969a2c145db8b5722b644647718b5b268a4d4c6c48bb70faa2eec91992251f3642fc7748e14ab873b8c99256b1a1865ac27b2c6df1ec950163ed879f280947566c892c09ecb1e042ad879d1ec9416e7d09081a17e38529e3c7cf0276504a8c3cb0522b644647134df19be2439c8c34faf9dae566c81394f2ad173ef47584c6d98da36f4a795577a542508ab6dc3711ebd370e6e18e0ea3e35abc11691f09b532f847d04c71a8ba3cd46385321ab922c148ad8b19268a547c8759119264131c68758c70a64b437c9fa8e269b87370c9925287a3ca3b5c9a990df28ba4a1c98a8c709c0b38146e18f96ad5f5abc3ea8da91e1a1f42a79d0dd23ca4d14a794c7198e22f84b6d8e149b531f44b5787d51b521f4a876d0ef21d94c86638935326423852b6dcf9b2db54c8699096da9dd33ba4b5dd0ef262a3a745e34eb99b123e6c5dd9224a2eb2eec8ba51dda3ca389e9a29353230f43aca2e90eda17a2f8470a8f9b217d44468888bdea3ef47dc8765233a3ee2f4a98ad31521d945d698a8bd2a1c32d7487050cd96ba2dc270bce172199433e70b90cea17b304c85e50c19826430285fcc13217d31c660a90bcadb7305485f4da99b521f6293cd2790fa953fe85694fe9c9f3c5472752cb90c24b2a725c2251c9551861c594609a6f34dc3e7562bac561f3ab56d6ad0f9d3ab675687d89d9f3b3c3e656d7adae1f6275ec5fb1d79423684687d299ab3354b6d4c7598ea31c2a75d4eb0f9d528e36894a2a5030ae4940529da53a1f62780cf010fb14a8670992a0a59f58fc967517dac7e45f2949d2930fa1384e7078e12aa4717bc2af8e10ad5f5abc3ec4f979f2e548aa8cced721bd5abe89896af2a321f448ba8f1f0fa145d63ed856326b21f5c1669174ac5717a4b155519a26254643e881f324665abc16a82d70fa608848c387d0a46755041189232aa331f4cb5791310fae0b2416682b92a321f6c3e881f31c4e47743e38ea91d715abeb578ead0fa134de3d5860b20dd5abe3e396af2c221f42b57c7c70bda12b4b57873d226234dcb5d95772d163ebab5dd66b20cd3ebe69b87d30f8e17b425696af22623ebc69b87d30f8e17b425696af0e7a55dcb5d93c70c5618c4a1c8f7d232a42040f987d0a10342048f483470fa13ebe3ed90672a821b7c6bd82311f5e416a840d08123aa570a69bd5771a6e1f4c699821722621f4c3e392890fae0a5c957946d01d63eba69bc7d30fae0d043e385ed095a5abc39e95771a6e1f6c98581f30fa14c2eaec8eed23aa4c2a69bc7d727760d043e3873d095a17b4b5d8f7d232a34dc0f987d09a6f576484091d51a6e4ce43eb8341095a5aec7dc92ef2db937e62028df8a30b3aa476a55778f9a15548989577230a1f3430391312aee1e8c14b87d103e6356479e91d72a82597c1188db1051546163e993591e3e1f428ebc2970442475c145844f1b6155de3e691310fae1f440f98d590fa61e2cb0887c72aee1f343eb87d11ab21f4cb389712aaef1f6c71694589ab3181c0f983410aaa44c46ac86070aaa0b24abb970a9ab31f6c3cf877f2cbe45447769519215a356480c565f8fb6113c225844d1ab2446cb2c4e4fa0a6393c6ca8dfd21094ede3ed87d90fae0b24b8196ab276d34ce3ed82211a654cee99d918ea2631f64898965f230a1f4c6cc82cd22ea1f428c2d1850fb249743e84d999b3246143ec925d0fa136663ec91312cbe0b243ed82b91b321f52b2fd1850fb21f5cb2f8cdd0fa63a64a9d87d52c161f1ca7087cd224604ec8ba87d0a9c3158c3eb96bd246a1f42a9dd53b0fa13a663eb8e9919ba597c22087d50fa6102c2f795990d9251a484694e129b24adc68f8cf89d331f44a9dd1850fb203bca014cdd8fb2461492e87d0a57f376c0f592bea4bb4764b73505d8f025712b2fc7db230a1f6464087d0a57f0a4c95f965ea26346148f187d0ab9f07ecae04c81a3b25afa6ccc7d3235656646cc92b6a8c30684a3056258bde58928c2d1850fa15a2e3e98297042e0afc1b9931d2d16050c64095cf226206f412c905ca30b46143e9925d0fb2085c91a4da9a6ee085ca0180eb230d46168c287d92c221f42b12c40b0d925892863d0c7219e28c46d451858fa2))) (q (q (ReplayFast.packedGroup 6 0x5a02a13d0ab0fae1f640f98be9178e4cd43e5908529964e3c1c482a5045a31ac71b8f5f088229cc57e895f2186582c4f28e0f2cc6433c70691310f92509c2aa8e312a564e2452487d50d92102c2f7949907a20b544fb8f35176a2ddca96828b12e6092c9568c6ca10b532c64087d8a9971f2ca659335210a1f1aa65c7cf286a532c99a8f650f961b24748840b0faa4d7c35b87810c6a56ec3e787d9215603843eb8ce307a2498c73c84432d29532e99a8f650f9e4e3c3e594cb286a1f52a65c2a50fb23a44364840b2996086c9af8277289a1f3c1c4930500d2072499794ad19b1469ea9b94ad28f6469a636cb1115fa2d1c76b921f18d93d963e7938f1b961f64b5f8c6b05aa4d329c7d3350f964e3c7b29599235a1f342ad87811d2248149d992eb21561f5a902c7cd0ab61b242059131054a1f2490286050faa1f64a1a9333265946b63e391a508865afc3ec4f65a66a1f2c7b290850f8d4cceb1f9332a10b469422196bf0fb13d963e787cd0f964e3c99a8f65286a1f527b2cf6521561f5a902ce9129963d949af821b0fae09dc902527d8f9649f47d7538fa71e1f543e693350f961f6415f81f3210a15548d687c925aa18146d396bea10b1f543e587cf210a110cb5f5085a34a50d43e3538fa66a1f2c3ec9127234a1f1c9c78d2b210a42acaad87d6a71f4cd43e587d9224e46943e381f30f9a1b24b5f822d1da61f5c9c787d92d7e1f2c89887cf01160234730538f8f924d6c307952724c60384045808d271e3e14ac396cb2dc25b24a0884192b7e0f2c9cd8cf52ad5449e22196be9b1b13143078d8ca197257cb588a4914ea4e142fd90cb13ca42849c3964994a254d2b49d345169a31c4b499352a5ff07cc97f964918d63b741219126a66b1f4c3ec933526ca4c743ea5365a66a1f643e587d326ca5564ae987cb24921f3c07094ad054a3362ae9c5ef08823204a125559a6ca4cd43ec81f30fa608843e58ecd0faa4924a9b95590f9e3fac07094ad28f6574c14782a3051a022c0468f491c6d574e3f28f472ba5469e0708feb03e608847d391a719b21f947a382811b1d55663e987d904424cd4a9b87cb26ca3b343ea924903e655647f580e123b251ec1c496392db63dbaaacc7cb26ca182493487d90fa6110476687d5266a088472387d71e6a2ed45e38be903e62d2457e895f218629ccaac95572c865a14b1f84e50ac250e44f28e0f1c623714a9593891dae5a343ea862b1afa1f5c8ab863f2cfe0b5ca4095cd228e354498395870f421e5439d87392d8a497cb3b567f8faa4924b4396452d9259fcb7e8d5726f23ceab46cb5718ea44c4771838913ee3f0c7ae92e120aa409c5bb94f29edf0a3c7b751a79f4e0a1414a8f6eaa6f0dbc1be8f5e9edf3dbca9b87e499b307cc1108fa719b203847f581f3044245847a391a70fca574e14a8d8f830e363a9b2d3650fb21f241a3933503e61f4c11087cb2ba63754b4680ef1a82467c7819441215a0b543eb8e83269a36fc93492c924c6338ab46c7c92ba60d1c0f987cf2ab25a342f792690ac645148a0963f23d244bc69b87d5288232648568353259a4c7c6df96831ea60f44931909d0d8a3abc82f516186de45829b2c7d90fa63b343ea93350442391c3eb87c9068e07cc3e595d31baa4d947f580ef233e4e74a2090ad05aa3a0c9a692692262324496492632322451cb62930706fa18ac63e8cdd26c54d963e487d9266a574c3e98ecd0faa088472387d7068e07cc3e587cf0bde49a4b4b94411dda42b47c64c7d8f8e48ec1ff8c7c9f1b1f546d7838924c65b148c855d3888611048f0531b8faa1f5cb41931b1f7a51028d0d48f227a509a99ac7cd0f964cd43ec87d32ab249f43e587d90fa61f2415291a09d9f1f342ad8ecf03e6038485594352ba61f5c3ea90ad0f3a3bd68a38ef4a4fb1f342ad860f26b63b3c1528daf03e6088466c913d233e498cae987c724921f547248ef6aba707cc07090ab2362591cb4187d69f5f0a943e481f319b2467a99ac7cb12be2bf45a487d90fa608840f98ecd176a3b8c7698bc70faa1f5c79a8be9255a1f34aac82a523424cd4aad8b570f9a3f448618a471c2e5ac4b318f1121a62ddcb5f948f1a4225cca9590d51f5d492692487c69deb55449df8eb09b6742b48ab90952b0e36ca7d7d3891f5d4cd63e987d9054a1f2c3e491a1868e1f340f9955919b24682842d0ab0fae07cc11087c901ae0d1c7568dd520723ac416a87c9068e035c3e687d70f4607ccaac841f269a3f648428d95097a4cd48808ef501fe574c91f94bd1d8a44f2880c4411e7a52f287ec44324c535266a487c6a6874d0c5da56939dc64fd286fcee321bd42363e98e9121195bdeb7b87d898db4c846d18c6cac5b14ec25484e52c5931b65a387d316ae4c848138c6cae2b4ab44b9895f14763814a5256fd9f7a0d1cb7e4cd985aa0b5c9a68cf89a371b4c3578ec7260154fe4af89731ade39a28ced19d2a7d51861a294609d173cccb4ed0dd2449322e22085f329d148761609354a44b2edc3ea91f927be48929bdd4d91c7d480692382a524024d3476c4ecba94e461a6f8d4a71be13c6e9bb934d2dcd33e60f98ed89ba31f441a5804503ea3742891c7d928063dc4b1f87cf0c0e4fcaa70d1b31ae945163ec9145280554ee7cf94f29a7b48041528ed9011a3bca6a0c7d9068e0afc8d04f21a3a6) (ReplayFast.packedGroup 6 0x7cc1528441215642343af875d0eae32046bb860922621f24279963f0faa1f5c7528daf0bde49a49318f8d1b6635d48a396c90a3a3544981863b27c2462a846c7d50f963ebc89887c90fb2449c116924921561f5c79a8bc715fa257c86196b12cc6433c8468e3121a607cc22082a51b5e0e244fb8b57176a38dc63590ad05aa50f47718c751f864bfc97089731ade28c4a3792ad24d23e349c4873d17d22794aa28b051f82528476e543d888227dc3ea85ef12be1f4c8d591a5287a2fa44f28d211eba529276ecafd2a8a2c145bb96bf29e6348485a8f9ea94b2bf44af90c32d62598c8678e3121a654ac9c48a490faa1f249248bb50fa62d1c2058ed716ee5204a6c8973294a3ccc52894f32a6a409a846cfaf266a1f640f984411b5e1f2c3ea91310f9249242f7935b215642343ab8c812b4258fc6d9508d8f964cd47d787d9224e1f5489887c9249242ac84687d726b608b40f984411b5e17bc71b8edd2a6e42b4b84837124c63e346ba924b1fd65c2485687d70aaa17bc8be94ff263218ec2cb8e3922e13faead091d901c23facb1c947b1edd42363eb91310f924d6c11681f3088236bc1c48f610faa17bc3e9908d081618d47fa8e371eda53648568c811a3e46446ba91472b42492c6a7917d1d7d36ce93492632635449e3e88faf0f961f543ec912708820884b768db10f964cd43ec87d52dda1f5c7d79127088207cc3e685550bde44c46d787c90c0a4d6cb138db30ea21eac3ae87570f524ac493e95a12c7e4c6c1e894d924c2160c79c93b89b671f2c7d787d9224e5bb41528daf044211040f985ef24d256f46ba87d7228e1f3489887c926b6320414595a12c7e13cc7588db31f7a4c6475f95871b8e3e047af53c18fae07cc6d28081010a58fc8b88f490c7e4f0483c4db18fae1f343d181f30aaa17bc303955b0f925a5c79e83471b623ac477f9550addb42acb89963f1a91449e3ec81f30f9a1f2c7d785ef0fa642348938d2b2356102c364878b0c6a1f1c898823b1eda42ac64087c908821f5cad0935b1fea5364b1f8d1f1aea451c7588d4f1f7a37d4b7651c193ca558ab1ac3110e5e58d2aa8d5bd2aa13ebe99a87cb1f5e47048f087d90eba1d843a88d3b29c21d443b0875d1a761f3c9e787510ec21d7469d87cf01c20afc8cb54e1a9c21f1a69dc7d509564ee469d91eb10ce42228f0d1e119b21f1c3e587d92382538698e93c50fa547863ec91c10f9633643ea92490f9247843e78e610fa133663ec91c1266a3ebc3b0875f0ea21f3c3e58cd9279e0cbc3e780e10fa6506431786c9081653247a994e1267e42bc9064cd98f963ebc8e087d90fa21f5484687cf01c252b41528cd89e6f3cdc0348245295547063e587cd238216a43ec93351f5e1d5c3b0875f0ea23df43e787cd249a0384aa68e489efb1f1c2fd84a71ef9392672487d6a657021cb5f51c18f9647043e393c50fa61f647d787cf24fa1f428e0c7cb1f5e1f3c3ec80e123824cac91b87d5211a49f43e851c18fb247046d787d0a3831f2c99a8faf0f9e1f64070875f2382498ca64927d0fa147063e593351f5e1d443b087570f9e1f6407091c10f9a1d743af8d7520fa1f54ad493410c62492c1e586711e8a356c6a687d120ee07cc853507d8f9e038499687d0a68335d49a087d1215607cc3eb931b20fa395268ac7cd1aea473468a9086a9c31f4ca0c840b0d9218bca704e49a3821f3c72487d32832102c364862f299246cc9e18d75200637f48db54c98fa61b24205844310e25a549658452a3831f348e08dfd299134ce2028d32ab531f548af8d750c6256a27d7c7d91f5e532c3e587c71d9a4f143e94faf8fb2532c3e387d5224e1f2c92487cf1f5e1f42893c7cb0fa6469489387d09cc302340458e60ad27437cb4954cb8fb2532c3e780872d7e1f42a65c7cf299650d43e854cb8f9e1f6407087cb0faa532c3e491191a56088468090ab0fa134063eb955b0fa234048d351198fb21f3c88c8dcb18d60b549a696bf0fa144663ea87d9045a3b4c57e895f2186532cb589663219e42847e390d314ea54ac9c48bb517d24ab44b98b770f961f34523959b1fa22c147e094a122b64d1463893532232529c8828a31299d532e3e787d90fa2478c6ea82d5269a5afaad8d1052a86558ab44d3871d4d3af69138ebcaaef3a9c7f7954313ca55da917c5630f9a181491751978fb21f4c8468e91278a1f548cb9688a6631f3420b85ab2661583e3e986c92c1d4f0e9c287d308161b247488781278652727ecd2cb1cf155363e6855b0f3a5534917524d8ab649343ea514d89021f34202914d1bfa3f64ad89002a11b1f4c205908ca8c73d5cae257078f4613143029706a0d71f4c71f86c9081641ac6ba823b2ad2518ab88d1471aea5c4475855478882551a9a3c7cb0faa34ac1108ed30fad4cd63e887cb266a4d1ca6587cb284e574c2b185ef0fb250d4996963f088241b2ae9c7cb266a509c3ea94cb2ba64fbc85587d6aba71f2ca1394cb22621f64ae987c8a68f4f143e34d239a464d1aa13d3350f96509c8428e23271d509e9e287c69c470e247115085a66a1f5431a87cb0f164214a6595990bde4e3c364840b21561f5ca138d2b04421104a6c95550f964cd420586c9299617bc3ea8d2b0882536498895990cfa19e47198e4b287234bc837860b2ae955569af95551c7e12ac9a5907b215a)) (q (ReplayFast.packedGroup 6 0x4a6492480e1254e52b45f48b5729d64ab44b9941116ee1dfc5da8a7515fa257c86191e32d9207cc6d7945f1e5a4ebc4fb96b121425a1ca3d844306663d4c6b796631f8e0d0c93192612a5e433c869952b2636338c98b83d32712360469989e521963e5c58292e11f82528463a8eb8a14b1f5494c87d90f9e492407094112e161f4294cd4110f9e1f248f187d09fcf02343e491e3032a1f649eb8341252e3f9c94c90a519a6331c6f090b11f32013a852c34101fe03ec19390a52645453676b90df23b94a9e3ea92a7249233a43ed94110f9e1f64070914d0dbe1f5cb8587d0a29b1f5495392490f9e1f640708ce90fb650443e887d90f9a156c3ea877f2e1636bca2f87d708864532953c7d10f9e1f24a0891e29a3703c40698d48a823504467487d10faa1f6c98f87d70f9e513c3ec50518fae07441a59050a89f4e54a2f54118fa21f54a0894eb0fb242b467487db0f9e513c68d8443272a1f5c3cd8eb50faa1f640f98ce90fb61dfc3e48daf254d346e3ea944f1a565b9c3ec4eb5a8963d4c3eb8daf24c635d420a91931d6a17e42fe86d51a35513e3ec81f30faa5044a7592ad12e62fa48568b7719d21f6c3bf8bb514ea1f3c57e895f21862d5c6d7945f08864e5493187d7178e3cd495387c913ee5ac486a92491ade598c7e380e1219e434ca959389263629245289535160a3f04a50915b230e389c86d944f1b02339c2029317249e44144f294f72d225a3c97094d318ea5622a27ca490fae35d4a2789e52b6228c493f5589ab12479298dc7d70f3a131498d8d8d99ce3632953d2630fb21f3c95380ef068e4e14b29541199d21f6ca0887d0a0ab0a0c76c9054a8231f342ad87d9215a1f543bf87cf1b5e517c22193950fae45363ce87d903e61f343ea87cf24c645343e492492822183c26280e11de945363ec87cf01de0d1ca20914d2321517e15281f32dce0a0c82ac231235553ae80294eb0f8e366c6a44f9794ea2bf48618f972cc6433c7068e131f8e54ac9c48b77149241545828fc12942461c86d9105146249fa6c6c55b1b1933a6674945f0f963ebc2f793352b2e32dc9528e6f2b3a1f646e5875111161d74a1583872b8a44943e9542b8fae12ec3e881f32dc247aca154dcb8f964cd47d7945f19d2565c9528e6f1b965672737d131045a462473787510fb2449c98e95c50fa539be73794630fa54a9667482bf0fb1565e674945f0f961f24acb92a50fa1401e2f791a52bf94a963ec94031d5a07cc1a3963f0f8e57d425392a4a8c7518c803559799d20afc3ec522d8aaa16a425e922c9a5b1f342aa87a31a5933a63ea87cb19d234aca2f8faf266a0884acb959d291a59143ec93b927765c0c3ae8d3aa7731f5c98f8dcaab2f1f543e58ce91a560884a2f84ab1f5e1f24acb87d10f964cd47d7945f0faa33a43ec82c90fae34ac11084ab215a1c8c9dc8f6123020e246d85597ab2e4c7c39190071eae336c9dc86e124763ab43e855978f961f547d785ef0fb25a5c6748d2b0442517c99a87d72776565cb1493470eba4942a46c7d51a56088425585ef215a523416487d8a91b1f5ca468723097635a43a187d90fa24ee416b82d503e611043c487851ec2597cac38d5124be551c31f91bd07fe15fc8f6518185921f5c2e885cb07124602674c7d1045a517c3e58faf22621f2465b8ce919ca33847698b7715fa257c86187cb1f5e44c4b589663219e517c3e491fb13ee1f542f7962d13ca3d74a898fc721a62d5c2559217176a4af485687d903e65afc16482d705aa54b469087d7178e5444a95931f0e46508c9c49163160a1f4c5a48be9233a3b8c9434ed38fb23b4c671913e9da7462489887c91da638dc84a87d70f9a561c2d48f8ea8bf1f447d7933528be1f2c3ec8f8d2dda17bcaaf8441263a583aaafc7d903e6517c7d787cb1f1a0afc2f787cd2abe59ec3e492d50c0a575c1528ed8aabf1f647c682bf1f5e1f4caaf95030f91583e3e9960f08161b24a6c567bacf6448c3e3545f9f1a517c3ec8f8d1d9a4bc4aaf87d0a5e33ebc7c687d91d9a1f4c15f87c92a061f42aafc7cd1f5e18143e587d91f1a1f4c2aa82bf0bde4b54aaf91a5200250d43e3555f88823ebab76c2bf0bde44c411691890f925bb43a8875f224e557c3e994192596102c364959925e23ca4314845308aa52748b88d710b96348ab76d1310f92517c3e686050fa244c43e482bf045a46242f7844125aa320480051278f9217bc3e686050fa20afc22092d519023a3a846d43525aa56827c6cf8d0fa1365e66f8ce71b2d3e367d793351f1a1ea43ab875d0f561f543e5908d1a56088489387d903e61104b768fa70fae45843ea96ed0fae34ac11081f308821ea43ae87ab0ea217bcb4b83472c3a36cc776835305aa520488092692cce180c6ba86c51d8e5ba4757964aa2c31f24924944b297e37ec15694930102021477f82951e9255bc8b096e12d0e41c41a1833b0fca064c1c4806b1fad52fe9348609297d3e363e891271b961f543e587d9211a34ac11081f31f1a0b5c16a9480accf49a4b334d65aade4c027c6cfaf0f96423499a87d90882449c93481f30faa34ac1108e470fae0e2471b8daf1ec242b49318f8d1aea451c6b28739111e592c3e4944b0f421acc35887952ab936ce3ea9697068e3ac2b25c3472c9542363e887cb0faa3ebc89887c9249208b489387d9266a) (ReplayFast.packedGroup 6 0x7cc6d78e2d2882498c93c919120a151663ed81f3067e58b4b4387d3215a1df4a2c56fd8fae1b7c3cd944b0ac652fc8c296fd263e038477750679d4a419a744c7db0f361b7c3be867b1db558b615681f3067e3352751c7d11d4633a43ed8f17266211042f9962d0e7a0f4c8ec81f324ba36bc74495bd1aaa4aec7ea4ea3a6621f2475191310f95335676c9687010202149b34ea38fa24cc42208ea30f9217cc67487db03e633546da856f0f3e181c7478e2d09d613b4740928b203136d63e48cd501ae4cc4b0887d3042e0a941a381f30e7a33a43ed87cd20ae36d43e58eb123a6519498f8f529b6b1f343eb8db51ff2560405b838d215a414498496b899ab1f249988ce924e21f2ab35c7db2cd65b0e3439540a5ef4bdcb6152718be61f6c3bf84ad2d2e3524754940324e159aeb358cd520cd3a8e3e887c92662584492e87d2a6634cc43e54fd58fa61df47ea4dd19ba24a9e19f81f328e65a8ca5a50ed857246c2a0dd41b2a7243b2a5ac2a5296942be4af90ae9ab327dc956897312be56c451892eea6631f443e787d9266235643e792a71ee227dc53a8afd12be430c751906127d2598c8678e0d0fb21f1c7f789e326625a54a9593891dd249245db85fb17d248948568ce90fb625cc95692471d524f14b1b87d7178e39343e98b49160a10fc2738ed7204e34cc9148b1127be2c6478d951f01ee520c5a68d7ea6631f4453a8afd12be430c751906127d2598c8678e0d192a54ac9c48ce90fb61f342ad8ee90f3e4cc49248bb70f8e3fbc1e985fb13c61f3c3ec8be9244a42b45bb92a71ee227dc7ae95132b362c147e094a11cfa4b0c8b496690fa6506420587810c5e419491392c70fae13143e7808722f21a8c9b74e7d95fa2c1452387cd1fde39f4aad93c5251e3e7c3eb8bc90fa62d2474e536fa6de3992963c7d903e65c2c19f92c72bfd3ba63e88a7515fa257c8618ea320c24fa4b3190cf1c1a1f3c3ec87c71fde278c77496952a564e245ab85fb24922fa491290ad16ee4a9c67487db1ee236bc88a8d5923820a944fb86ed0dde25cc67c8ee31e363dd495693c52c6e023404580f71a66498c5a48b0526d65c2c76b8fc1094e2f1cb4e4ee98fa229d457e895f21863a8c83093e92cc6433c7068c952a564e2467487db0f9a156c52387c71fde17ec92489e30f9e1f645f49225215a2ddc9538f7103e636bc4fb8f5d2a26566c5828fc129423ba404392c32cd21f4c118917908161e04676900b1c565c2c7768e650ea61f5c7de8dfd237234542628d049dd32bf45828fc114ea39f49e290db0fa62d2477450618f9e489485692a723621f42857d2ad2aed3a8e3e887c9254e3dc43e756499492257c7078973270e384cb244fed9c262942912d2250fa15a564af90c32cc628c49035691ad225a3c6415225a44a5a543e792a70fb23fb47518ce90fb6491c3eb879b0fae1f1c9e287d303e617ec15282171b5e5b9c78d913d24c6023404580f7058634cc9b58efd215e129c83094551ae9491e3e387cf278a1f643e981f3067e5a8c92356959fda4a9c3e78ce90fb61f6463391b105824d34b7396949fdb3a8c9128fed176e2ddc9538a750f9e33a43ed8afd12be430c3e68a471fa2156ca028e170fa62d247068e8b19d21f6c3e6855b1d46489495387cf0fb232ec8cd87d69d171f1c4f193e91fde598c64a952b27123b5c3ec8be91ee24b0c4fb89731cfa4ab48cd96370fae2f24813928f1d3b3a749444ea3a54e1f3c75192d10fb13a8e75187c7254e1f3c67487db1d16495c3ec8f711e360b0c77b52579d461f1c9e287d2a3831f1c9e287d29d174a9c3e78e8b0fb207cc78d833f2d453a2e75187c7278a1f4a751d2a70f9e3a8c3ec8c671e353e6e5ab90dd15fa2c147e08bc70fae4ab45db8b7712be409c8f28e271f362f645ed8b5b06261cc43978b4d1d1653f486d85fb23813a8e67492a7244a3a8c92b8a7515fa257c86194692d62598c8678e0d200a42847e3952b271227dc6b789731fda2ddc5a38ed71d962924528953517d2394ab4ac7cf01c207cc3e986c908164aec773969529924b2c7ee4e5395fa2c147e0915b0fa64f144f28b47178e1f5c9568bb712be394c9858bd917b658d486d4ecb8fb61f5c3e7855b0f3a36ea92bc7cf19761f627ecd2bb1fb1394e57e915b160a3f048c38e2721b64ab45ab8afd12be1f4c5a393c5204e27948f2946d2ac53a8e95387cf19d21f6c3e6855b1d464a9ca6287d89d471f5c3ce8dbb8fb2319c8d881f31e360b043e9934d0f024aecb0f5469a54e3dc43e74d7f96ee1f4c69995c323f235fc241926328d21b446dd8ea2a44b1f2495387cf1ee21f42745cd3316ae2ddc7458ee3042e48946bf83d10906498c729845d0da2495a770cafd160a3f04956895f08161b249e291b313ca3b8485a8eca9d171f4c5a3840b0d9246cc7455247a48e4d3410b82a503a2480479b91c8a8231f4c95b91aaa61f1f6c95b82471ef24c3c80c52b58fa64ad48d54fed8fa24a9c3e787d928be02340458fed1ee21f248d89248a54f4a9ca088ce90fb61f54a7590a51a56504c3eb931f1da21b7c7f387d10fb25b9c2218eb49fcf1f443e487cf2822478aa09c7d10faa504c92494110f9e1f64070970aa8271f5495394eb28221f3c3e481951a36504c7f39002a14b1f4467487db0faa42943eb86df1e6a4c7c5e387d90f9e)))) (q (q (q (ReplayFast.packedGroup 6 0x4da2751cf2103e60ab43e98ea32c121f1c6748f170fb5582693c87cd1e4258243e981f30faa4ddcb2f4f2194921f340f98ce90fb64cc493c87cb0ac62edc3ea8b7715fa257c8618973255a11049348f210d924694acc92630f8e27948fc8e0f270e384cb318e3114a2433c86990072c362fa49c48f0d1e161f5c5e38c8925a229cca9a8b051f824a448c38d5921b5401e3ed87810882158c3e4900722624024856903a9e434cc422092ad12e629243e681f319d249e43e587d515fa257c3e98b491e422fa47a591d313ee5ac485090c71c324754528961b21a64e2476b8f0b18ea49e43ea81f326621f2c67487db1e4211042f785630c123d2c78587d7065e3aa43cd8d3724ba1f4a69bd5951a6e41bc76a92d522fa50c477287a90d0e18fc25d851d2c3e4c04a5f91b50eee497a63ad2d11dc631d453995351f3532263ed8ea91c9a525a92fc72724bd3c2e19f82b92d0d3d2e99892790f9617bc67487db0ac63c8430487d30faa1f1c78296e69e4349e43ea87c91e423d2c5e387d716922bf44fc90c712e6257c95687c91c0a475486992790f9638649fb93891dae0d1c99887d324d2110452487cd03e633a43ed85630bde2edc3ea8b770f8e278c5f48f7114e634dcaf78b05204e57e4b1595712b862d3486d8c9f146254fa7a5d2790f964cc43e984410f9a33a43ed85630faa56063e480b705720d1c0f982a52b023d2c0208f0b1912414c8248dfd22a149e69988ce90fb649e48ec8d350f963cfe3e9877d0d9218d479f9131081656643e490a9296534d667487db2662476493c8d350fae1b7c3ce87cb22624d44b2c87c90f561f443eb84c50c0a1e742f786df1d1a15bc0f9925d088236bcad0956f09e613d498093bf1d62350c67e83ff1a165364ab052af97d22ddca0192ae9a6b34d43e84ea3810e3b6269acd351d4658b43e34d358fa24cc43e58ce90fb649e489887c917d2476485489f70882181c934877f15fa257c8618ea313ca383cb3190cf12e64ab47098fc721a6085c771856f16ae1f1c5bb81f3054a497419f81d11b5e531469a828b2d0e29ccaca9263176a4be4856952b09e613d49c4944123222f24b488b051f82528486e8e2723ca409c5a48247256e4ea484f56919c26566cb489636a5f34be49518275090656da746c7790e763a328ecd1d90fa1586e5248a512692550cb0d521fa43e48246ff51d9a4f24cc43e591310f9233a43ed877f0f9a476496f87cd23b23a8c4f2895f24f24cc43e5913113ee3d743e48afd2186383cb3190cf1c62434c52487c724ba507453987d7178e54ac9c48a3114762944a9a8b051f82528493c8afd160a3f049988ce90fb63cd43bf85630bde3a8c3e38b7728be110404080851b2e33545f48bb5263e461c9ef951f16222c6296fc7d32356102cacc868325be52cc75287d6a3b30a940f9927926621f2c89889f70f9233a43ed85630bde2bf44af90c31d4627947079663219e38c48698a490f9a2d5c3e38b7712e64ab4220926917d236bca2f92631a424764951952b2c9238449c48b051f8213c427984f5294250448ad8ee3042e0a2ca0d82171dc64a8c5f482a503e61f6c3bf8afd071a0cfc0e8970b281e49bca209691215a2ed412391912ac62d245e48df0a8372f1cb718b49204e28c48f292ef26a656c46ce94a728355b8e3ed844122621f242f791d9284a1ea42b18d370fae55bc36f8e1109e613c4a08877f1fea4becb7192b7048e4c3c2439659289a35c47618dc70e721d0c75f91550a22362a93cd33119d21f6c93c91990ade51643eb96bd1d1218143e884412cd21f2c2f7906709e64002744cce9266251643eb8e890fa646643ed86df0ade1e7c93c8ea30f8e1f2c3bf966f2a821eac3d486ad0d561f442f787c901ae07cc6d7844128c2011c1a38ead28065104ab792691a5a57ccb8890290b065362a2cd19924f23a8c3e3933119d251643e85199a3321f429afc77f0bde1b2433d840b26be57149bd5199a3324cc467487db1b5e57443eb86df0f3611043e595412cde1aac3d587a91ac933566338ef2aba349e41548ea30f8e4cc4ae8833f03e633528cccea30f9a49e43e3933119d21f248cc87d71d121f4c3e89461842e1f24a30819f01ae01ac15481f32c125404a49965f225a59d40e4837f26e549e69988ce90fb6110493c856f0f3e181c95995cd2d664cc495987d119d23a8c3e391bb0f955ace3eb86df27e2512c8e687caa5671f44674933125661f5c3ed86df1d461f1c3e480d7088207cc6d783472882500c3e5877f24d2498c8c852b39d461f1c998927919d21f2c3e887c9256649a43ed877f0c0e107c3cf856f2d660d042208e2d1d5a4f2cb3686a72bc549e675187c7266233a43ed92790f96158c69587d124ba46ec8c296c30fad46ee9348d2b0fb61dfc2b185ef08821824ae681f3054a0cfc92e8d352d0e50946bb9185236a42b415c87a909ea1a1c3158487090a5104b2c91bb22be39c439994bea4f3292457e895f21863a8c4f28e0f2cc6433c4b992ad1c263f1c869933108824e1c3e38b7719d21f6c3e489f9242a37fca378b0527123f04a5092790fae2f1c79a879b1d121f4c5a48ee3204e1f2c79e95412cde2fa435686a708ea1734539956321b62d349928bb51e421f4293ccea30f8e1f243e69331088233a43ed838d068202dc3e5926925661f44716c77f01ae) (ReplayFast.packedGroup 6 0x1e74ad3966698c71f4cb4b87d50fb633a478d8c63193a326c09d92a71ee246c477b87c6ad2f1f2cb4b85ef0fb6346c3e4924914621dfc0f987d319d24a342208d971dda49743ed8eed0fae1b7c3e58ce9251a1dfcb4b84411d1a346c3e4924903e6419caa0879b2012335c11887ab2dfa0ab477f956f0d564c0292ecb57042e0a9492e945f0516323414a8e2718ce0cbc9bb8cd51b0e45ac63b814f235e3c5c6fb82dd1ffa410c655957c9c4f1f4c7718b4915fa257c8618d7b21d25ac490390d324ba29cca9593891dae43743ed87cb17d21f5c79a8bc716ee2ed498f8e2727be4794ac88b1120d13bb63e58ce91a361f2492481f3067e0a94a2f8c8d18f65a1ab4bcafd12be430c5188d7b21d2346cb58920721a628ec3e587c9249227dc5bb81f316921f4c67487cf14ea3a64a9589731ade4e249568ed72d2e1f5c5e38f351dda1f6cb4b87d70dbe3cd45a48afd12be430c51890e91a365ac49038a752a561f3c0f987d31d324ab44fb8d6f12e61f2c3e4924901c228ec5bb877f19d24a34754879b289640645f495770d0e2c1481391c713ca36ec9044eed96ae3b8ca2f90dd191a02345f48cd5176a389c8f29577204d48265e38b4915fa257c8618d7b21d25ac490390d32a564e2476b92ad12e627dc3e487db0fa61f2c5da95c3169a436c85a92092a864c6c8828a4925dd5a5e3e781f30f96346c3e49249067e513cb434d1b8f96346c89885ef2d2e1f6c74683470efe07cc3e98ce9251a1104a2094031dda365c856900924a21eacb3592711a3559ae3eb966b1b6655043cd968319660f443e58f3d0fae42b422085ef2d2e44c4b3994bf22023d4cb338dfd0c061b14763947f20ee4aa48318f411cfd346e1a3895f218628c46bd90e90fb61f2c3bf81f316921f4c57e87cf14ea346c74c8e0d288225cc9568e05240e28eca9593891dae478c3eb86df251248547b88eb1286e3d4c9579289068e1f3c0f9939d06663dc45da87cb1a36478c3eb8eb11fbe2fa490a87db0dbe3cd45e38b4912be430c5188d7b15fa29d470690e90fa63a6495689731c0a481ca9593891dae2ddc3bf8ce9251a3aa43cd901904621a1c7d395652ab620ac9c38a5d1e5605541558fe2a70f471c4f29387254253ec58290272b862d3486d91052a1e292498d8b111b4654c2ab2c7db23c61f5c36f8ce9251a1f2c3bf87cf03e61f4c74c83471a3651047b89437176a2fa494492151e6a2f1c5a4895f218628c46bd8afd14ea383487492ad12e63814903952b27123b5c51d8b7713f235bcab294fb160a409cae18b4d21b642d44f284ad0bf646549ef951f16222c62957cb571dc6085c15292e321ba44f4957926123ca0f4c81389e52d11471e25685fb238e465475e5289a3c61f5c79a8bc71692257c8618a311af62bf453a8e0d21d21f3c0f987d31d324ab44b98e05240e54ac9c48ed70f96346c1a38b770fb61dfc674928d0f8e278c92484ad0bf64e1c95089f917d23dc47589195176a5854a7d90b5160a409ca539288a3c71f3c3e5944f23c5490e415924323fd45369c49027229949c63e5927103e61f4c67496e7247949c689892710f8d3a3e4af8973255a42ea80dc9f90f924ab4a9f54738fb205c4a3956938fa62d24b494eadadee0d647564cb3855a1f640f98cb2adcf0a94b738c8d18f532ce91e8cb3193a597a659c7d9247a32cc80d4d058fae42b4b8552af8fae2f1c79a92ae99d333a43ec5107a20e543a8f9c3d123e634142ea9260a2df544c934961499d333a43e85239a47245bc7474ce999d21f6c99892790f96158c2f787d503e63c8486a82ad2ce2181465b832f290a531463387d70f3a39dc3e987810816566496295d7050637747f0961f2079521693c87d519d21f6c99887cb1e4243541569671196e07cc2b185ef290a56647c596a9298a58143eb54858f964cc46748f2121aa59c43ed82ad0ac618142f7948503e63b643e94e77855a3b64b2f95d709ea53527c5c4f124aa3e2c3eb5255867e495265bc60503e6158c2f787c7196e0f4c2728f051db20a0c73b87d304621e0420595992c223ca48328e2b19da52cc68f84bf2cf959c63e490d519d24cc493c87cb0bde59c43e987d51bf6500c040808501d63bca74bd5f91d2d43567908ce90fb64cc493c87cb0ac61f5475187c921aa1e04acc94cd278a1f1ca6287d70f3a393476d8dbb0d023b5286acafd12be430c674933124f21f543e58f211d465ac4b3190cf12e64ab486a8fc721a61f6c3e48be913ee11042f7856324d207cc5db8b770fa62d247d2832f298a319c3eb8bc70f3a13147bc87ab0f524fc45ab82a51e3636bc7718a732b425ab4931952b22fa50c44f291f9271241cc76b8dc721ba5a448124fa5888217bc2b187c724ba5ab29f8c7d7098a1e7430384410ac6107cae693f1245a3e94b8385a723ce18f478987431d553de6220860724ba549a751c4410fb6158c303915128053c8699892790f9617bc3ea8ce90fb61f347908ea32ce2396463392d12c063de2751cf2124f21f543e98ea31bf6319c04080851de54b1663386c90baa13c427a949f258a53546bc8ff72b6a57aa7bcd59908161e043648563088256547fa84f108ce3de4962560383e64ddcb2f4e598bde59c4acc840b0fb61e043e383d3234a3ca42218dfb2966396488a56718fb61f2489896712c22011c33d96032bfa)) (q (ReplayFast.packedGroup 6 0x3b3c882953a9b7748543e58ce9251a35743eb87cf0f9a1f6c3ce82a50f02398420586c92d6a406411887d91b7603840f9913d23664c6a6aec7cf0f9633a43ec94731976517c3ea4e618fb21f3c6748e61027604f47fd8d5d0f920d1c3e780d31cea59e26aec7cf1cc248543ea86350f9633a409f87db0f0204f409d8ffb10561f2406983471aba415c20586c9251a5104b4187c9027a04ec7fd962f24855a0e3eb9359054a517c221808d269a46cc6ec81c92d06320c93d944c9cc339843e787cd0f920d1c06992150f9633a494687db0f02513c197958321da1f5c3ce901903e6580495d8c9d05824d32a27d2150f961f6c3c087cf0f9a1f241a380d308161b24674928d0faa18d4a2787d727024c7c36f86830d0207cca2094c728f249dcad9544f8faa1f3c3e480d30f96513cb854e618f9e1f2473096bea42b1f6490a87c70f9634f43e785ef19d24a3422095f119361f4cb8982bf19d21f24b558dd52806051477954038f961f2469e87cf19d24a3422097132806454430387ccae2734f43e792150faa07cc64d87d316ee278c4af87cb249227e47ae87c9068e2fa46a4963f176a29cc57e90c31c1e598c8678e0d0f8e2d2467497131baa57643eb835d05aa3ac4b2f916f12e63f1c95692692a5658549c4963714623b5c5829027216a436a90ac7cb1a7a1f3c2f78c9b0fa633a422092151dc60afc996908d01ca1f349bb91329dc734f43e58ce9251a4854771963f2b293b8e69e8a7315fa257c8618ce919361f4c3e78ee3215648543ea8db1146235ec7068143176a08840f98fa708822ddc5f48b4928f648b452497152dee524cb2f89f72d620a546be82d523aa5a1c796952b06864e247958ed72bba2c148138ce914621f2c3e785ef14e61f4c9468afd12be57c48c289e52d26526c7ae94a706de44148838f46ae2b1f4c64d8d3d0f9e3b8c90a87d5245a29245398afd12be430c67490ab146235ec70690e9176a11043e585ef251a1f5c0f98b7717d22d244b99715255a49a430495f11f8e57344f294432a5642ec5829389204e3b5cb649693294e56c488289f71b664c5a916cce9215636c40a181450fae11040f982210f9617bc94686050f46131491682ad2756597c77f93c105aa0ffcb70964529b24564acf522d8fae13143d186052b9a48b4b83968b2b3d36c622082211b621f2a90acd3d0f9e1f4c64d8441215607cc1108b771dc62fa45398b490f9633a457e895f21861f244fc8347242a035c8e9923d1d5a370c81c87d5176a0d7416a89731ade598c9568db12a26433c8998fc71c1a28c4022952b1d4e463478a9389204e2c14524940b1dae558c86dd0db2d253b8e5f487cb1a7a1f3c2f78a7319362d243e98ce9251a2bf44af90c316ae44c4771821b0f925ac4b3190cf1c1a42841598b772d7e07cc85590230886323404291a10fae2f1c7a48cd5197a5b843ea8bb50f9a3c4479a860526b65684b56952b2c4e47ccb1f94432712591c8138ed72d0653ca850cd3d14e62bf44af90c30f961f3c89896b12cc6433c70687c917d217bc64d8b490fa633a494690a124d2110470895f11f8e58fca21952b1b5e4cb49c4902724c61f545da8ed718c6437c8738b7721564d4c3eb8c712d930d74b6496829a7b326c3e987cb19d204fc0a481471ff634f49a797050faa0afc8cf87c91e060afc19f937f20953c0eaad87d6a6ff089c9bf57058f961f1c2fd8ce9028e05247fd813f0f9a4a349248d490e7a12b43e4963f2e0a0d1c7818f250fae01143d18eb1083e393c6c985511aea47346fc534f9a7a326c67487cb027e051c0a48ffb269e556c9f687d6a69f34f46748c9b027e1f340a381491ff6107c07087cb0f920d1c7818e611e4a40e43eb934f008a1e8c0808e4e9a7b326c674814702921f4c69e8bb50faa326c3e9821b19d23b8c5ab8afd12be430c5188d7b0f9604fc8748c9521a6051c0a48ffb16922ddc8e5932b054a3484046934d2e2a0a2ca95959b21b24e248138cb11dae318c1c2835721ba439c9a98be918e1318e5ab8ee323c9326e64d8c630fb63a643e981f32d2e1f549718c6319361f3c220832f1e16319cb0187db0fae1e6c3e787cb0bde50943d487ab19d24a34aca91850c1250c48be86870c7e3b6c83992210eee12ec28e94bf24be46d274ccf170f8d326e3e496970faa1f4c67494031936580c3e987db2d2e1f5463187cf1d323c6c3e387cb088217bc0f987c9068e57e4ac08bc70fae2fa4674928d1d2e1eac4fc895f13c63d745398afd2186370cb3190cf1c1a2ddc5db8b4912e64ab49348ea32c564fdc5249571271257bc76b8b05204e570c5a694a7193e28c480d558199d211043e5928d2b013c6eb4b87d50f9207cc8e94e9998c61f243e796970faa1f2c75187cc98c74b8cb4b87d50fa633a46318e9902763c6a74cc1f31d321f6c3e58ce90f9a556c3cf860f0fae374c19f8cbb05721f1c1e985fb2bea3aec91f8ec528e633e2631c7c92d2e3dc43ea4e75811a01149a78e751dcd4b8e67487d303e60a949718c630f9e11045f48a7315fa257c86187cb22625ac4b3190cf1c1a27dc3e496970faa4ddc7718b5716ee2edc3ed8b49251a49a478b959524c647e43e389e524aa319c7ae8bc72cbe25cc8508fc7146254ac857914c996f1f3c3e582a50f9a32dc19785ef03e611049718f0b2b421f5ca18917d245e) (ReplayFast.packedGroup 6 0x44ec3ed92f70fb24e542f785630fae48543ea81eb265a4a7cb8687c72c0e52dc3e952f7a27617bc3ed85630fae48543e492f70fa6102c3ec8c8b0f8e3e4478087d4a5ef1f243eb92150fb23c0490a87d90f9207ac97b87c90fae1f641a0919f0f9a44ec22087db0ac64e5490a970d1f5606549eb80ef1bb61f5496c933d1f6e4a5cb2c877f228638a43cc87932c9e1ea42e681ed2d3e46d4a2087c7090e3c9a97bc7db0fae4e5489d8c8b0f8e0d0475485630faa4bdc6a487c70faa12b43bf87d9088217bc2b192150b8e366c96794952882463cb2d91eb1f5233eca5e4c8b8fb20d04b4f51858fb23c0615c914ea65b1f6422092150c125a9470884f5265a1f1a8cfc7d7242a467c9ca913b0fb2181c3ed879f1d5211042f785630fae48543bf8f01230a4e5489d87db0efe107c3cf8ea90bde1f5c90a8fdb19161f640f587db2e1a376c76c8edb1d8a446c8e196fe99171f1c3e984ad0cf6102c64595aca30b40048c291650f921f1c1a0969ea33f1f5488b87d0ab5b4e94ad64f018fb61a1c3738edaa2771f443eb921522763c043ea513ba42a1f3c3eb87d903c64a7c89d87cd233e49243e5519f8f9e1f6419f96a30f924f5c8cf80ef008a0b2cb1151d783c20a448eb530da61a38229b3d367250544ee3eb921522763c043ea513ba42a1f3c3eb87d903c64a7c89d94df0f8d595e3ed855b2cad44ee3e992150f9e44ec3eb52298f8e17ec3c0867b0d9248a476f92dd29b9376e1188ddaa72b4e543ec52dda42a198ca0c4e059c0a5ac28ffc22b23fd4a760f582a9066a4a7407280dd1fc24b74b4d5395a42a4e543ed94091e2e1f1c19a87cf0fae07ac7854ffb9c3e35daa04c7cb242a1f5ca048fdb278a1f1a941c1e325054cb619a929ca8131f4c9ca87d70fb64854a0487d9257e07ac78b87c7066a3c2e94e87cb09ea35daa04c7d10fae50243ea8f01242950263e793950fae48547ed92490f9544ee3ec833f0fb2078c89d96a3281133a667887d8a72b1f249ca91310f954e569ca87ca9f571f641a080ef05723eaa9cad3950f9e1f5c9e287c726bf3f6c90a53958fb21f5c3e483410f9e03bc3e987d9242a3eac9ca94b6a42b1f4490a87cb26be4f143e3535fa6be33a43ec8f0b265a03943e58ffb286a32243e69133057e472c90a95990bde102c364928d28521104ab494d91b2e4044ab383731e99322606b87c92c7e17bc22095a09b2f1f2c20586c90bde5364674928d058e08dcab495c51b2e41aa785d1cb242a1f2c7fd95990bde102c3648ce9251a1f5422094d92acf1e2cab3535fa42a472c3e58ffb2b3233a4946935f0fb207cc7858c890fad4d7e90a91cb0fb61f2c7fd8ce9251a1f54220935ea3973fec3e58ce9251a44c43e491cb0fb232dc8d2932d2c7e56528d2cafd19d232dc90a87cb1ff61f640f98441234a510c58291cb14e6257c86191312d62598c51892072a563f048678e0d2712528420586c90bde53643e4928d1ffe4fb45e387d717d22ddc3ea8bb50f163cd4ae28d9727264f7c9908e910eae1d74a229360a6432c449904cb79ff611047fd91cb0fb21f6c65b8dbb18ce3b540f98f0b23aa44543ed81f3054a1f2c89887c9242a5664364945f1d4a504410b96e3051547565db8bc7222a48545bb87cb0bde1b2497d91d52c064b2a8eac95f21861f2c89896b12cc6433c57e8a731c1a27dc674928d0bde56643e487db23aa1f6419787810c0a1e74ad0923921da587a8ead1d52a564e24a1287a9234a2794205949f0d923fd43ec832f0f022fa44b992ad24d218247089649247258fc582961f22f63f04a508f0714623b842a58a0c9dab1f2c89887c9242a33a494686830d023b526ddd2150f961f6c3c08ffb22621f24acc86c919d24a343ea8dbb0c6a407c2218ff52b9633a464687d903e60a9419f8c7b2d0d572e3eb86df1d4a572c95b8f07246132de3e587db0fb2472c7fd91310f921f3465b92150f961f6c3c087d922621f24acc85ef0faa36ec8548f3f08864adcad08fcb26c258fc3eb82772e164f2c9b850ed89e24ada8e5d2150f963fec674817323961f6c3c08dbb0fb246c496890ed03e642b43e687d72576488a6ddc7cb0faa517c3ec4ffb9ff61f3c3ec80e119d236ec09f882b242a1f2c9469359065e32ecac253598f9e48543ed867b0f961e0420586c919d24a343ea863526b24d843eb94732e16399c856938524ca55e473c5585ab0a525c3eb4ffb99d21f3c6dd813b027a1f647fd80e1027e1f6c41587cb242a102c3648cf91af60cbca6a95eb269a49147ec4d7b854a1f643e78b7714ea2bf44af90c319d236ec5188d7b1c1a43a490a87cb278a279470792072a564e2467c8b471dae4ab45ab813b027a3fec0708be9027e1f6c730840b0d921f545da9055088651cc04391b30fae2f1c98d9649263e3cd45828f1922b63ccc8ee4cf999d21f3c6dd813b027a1f647fd9215054a33e410b934d051607247b94dbb9b761f3473087cf242a1f2c674928d0fb20384a028149028e58ecb6887d6a80b1f6407087db280a5ad46824dbb8f9e485436487cb19d236ec64a91cb0886498a64aca750f96257c86187cf19d236ec51890e9192a54ac90a8d5d0fae50d4b05944315fa2c147e08a470f9a3f4470b8e0d271252844f287d51e6a102c3c5928d22b22ed45f487d91cc213145e38b571e662ddc995860f1d1e))) (q (q (ReplayFast.packedGroup 6 0x4bbca679080a1df43bc8704fe181ca3f84b4d82c11a2533c690a87cd1eea1f6c3ec929d19e21f5499b81e30f961e042058f43010e4fecb6a96cd26ae535c3e6819700d642bc7ba87db0faa1b7c80c9587283e38ac3ec80e10f92485419a87cb2b8254a4abd8c79006a491416d95a32116454c87890f3198a530c8198ca1291204daa9cd53921de42f470a90bf25de57b49a1920ea07348549d88b470fb2038419a81eb20720d0ca3d82a51fa63f6c5e38b77255a25cc7ba8b57215e257cb728fad05220a64046808b1e5657ac3ea8bb51e6a4d1487590bd1c2a42fc97794d128b936265188d890f95438687090c11c2a42fc7d08bdd268644426c4cd8928da58ca650cca11bc93dd690a87d90fa24ec43e98f750d9607ac11682a5227a569485787cb08165afc3e785ef29b2462485682bf1e1e4bf48ae51898f9656943e896bf0f9e44c43e4822d23115afe90a87d927625afc0f5822d054a44f43e98f750d96341c045808d1e924b943e68f830f8e537c3ea8d1328a53e0e9f392149a0f1f4c3e5840b0fb21d443b0875f1a0e3e0c67f87d9242a07ac9a680f705ae4d543ea93571a0533fe67f87ce9a071f1c6819640a6874d0c5db4dc39b8636428c4c5ef0fb248548c48e1f1c215696ad294e922621f2aa74c7d92b4a11043e494e90be613943e88c810c1236aaa74c7c92b4a1f44a7486092a2e1f2aa68d35323ca433490994d116b64b848b355178fb20b54116921505ae545c15f87d5215a3dd4368829905224ec43e982a519021f1c19a87c9088207ac85785ef1b92549cb21968508164bec8c9878b284a58fc8be87cd251a5394a6c83d7228e457481c947b071218b483d83431ebe343477892e91bea32a46558d952afa40c40c690f5214553a63e495a50f9644ee2f7822d242a1f6422091891c3e18242f355a5a42a1f3c3ec81eb2b4a1f543e896bf2276022c0469452ab4b48543e7822d0fb256943e893b12d7e1f4c045808d1e9253a43e787d90fa25afc045808d1e92110c90a8f750da24ec43e995a5215e1b7c3be8e9127aa1f2aa74d2e529be1f329eac7d327aa48543ec81eb215e12b4a74925b228e3e0c9fe9450ab4b48543e787d90f8e1f44ad296be9eeb08b4b724ea98bf63aa47ba93911ae136662408d98a2770b1c1198d12ac672d5c6c4963316ca2d9ca68910d0d7e5b4c88454b99c5652e2b72c1e12dc9444e8898bdca15f42bc3eb913b0fb20b247bf87cd070e485472b87cb257e4f3c85787d91efe1f3489d87d7242a17bcb8192bf279e1f5c89d87d905923fec90a5703ae064a340a181451c7a4cb272bc7c91cae0d047da96550f9e58fc06b80f30f8e38942f987cb1c8236b480993b70f96453c0f587510eba465481653b7a76e1f4295fc7d9215e4f3c95f9214a05b1f1c3ea902d23d2576c99d53cf8fae44ec3ec82c91efe1f343e790af279e1f543e5921527f64922857c7d7242a42bc3ea91170fa142be8578e370f9e110489487d30fae44ec3ec82c91efe1f341c392150fa20cfc0f18da11bbe4a6cb6f924b0f9234249d386091c8a425c11d8f5722da4e94a5e92d92bd145b671b87cf22521f648b6958aa6bf443c884910cab17562c3e4516da2621f2a71bc7d722763dfc3e687d9059204fc71b91298f9644a43e393c50fa544a63e592150fae1f6489d91290f9207ac19a82c922da4d7c3eb516d8f9e45b46bb4e07a1863814b3192c11492381c7f6946f2a864d22a74c5fb29d13dfe7bf921527621f427bfcf7f22761f5c3ea82bb242a1f641968ddf0fa13dfe7bf8ceb0f9e15bc303913b0fae48543ec82c903d6413c3e391290f923ee43e5504fa09e1f3a675d2150fa24ec43e887d90fae485467592410fa61f443ec87d722760b2490a8ceb2506537c3e35241a5021f528b3d5452a1133ae3ec8ceb0f92562e3eb913b0592562c3e5928d1f7133ae90a87d10fb2078c3eb913b059233ac3e387cf0c0e11042f99167248240027dcd2150f9e3ee4aca5545aa8a42d458390c49b1b337c6c6505d8f96158c82e4dc3a186370cb5850c197c64302af6cbe32bd93e865f18fa0a99f2f8486052ef97c257b2870cbbd1799444e5dd91129f832c1c7e050bd97d242f2a6dd4db21c13b5e76b90e0a21344243e84f8b89e63e2a996d32d0f9d5c1e2aa9706aa7f54fc977500da01a1f6ab51d6a30fb139a673494cea15f4854857913b2b1e1f62857d215215e1f3c764913a9eff1f4c3eb913b0fb20b2490a94df27f61f1a857d0af1efe1f2c2f793950f92568489d87d7242a1f643e482c91f71568622095a0a15f44ec76492149eff1f643eb921522763ed49ca87d301ae1f1cb2a94df1efe1f52707ca3112be27947078a3b0f8e42bc3e5564181c259029cad21522764e5476487cea72b1f2c3e693950fb21f5c89d82c9070e1f4c90a93d3045a07ac0e784411c8255a48088e9118d6545a9cad3950fa140462f787d30816422c80893eb29214e5690a87d7272a445c3ea53959a561f2a7bfc22d1efe545a97ed2150d924bf289dc7cb22761f6c9ca87d7242a1f640f5958d0fa64614a1687d505724f8c91492150fae50b43ea87d9057207ac97b96d71e9e4ce2a16d58d1a564e528c2c7d7242a1f248c287d50fb644ec2b1958d0fa61f5c90a87d903d61f24a1693570f8d563690a87d903d6563497bc7d7242a4bdc88b87d0a5ef) (ReplayFast.packedGroup 6 0x1f6c723822d23be0b241c28e5b1eb6328c7dd8de7226e0a348498cc9018a0b8414f8df2a6ab1f640f5935498cb1f643e881f318ca53b43e692d123561f52632d2750fb1391e3ed87d9027e0b24723833f18ca08d48254f718fb23dc43e696af01de01fc9e393f9027a44740ca8e67012e3a1a7b8c7d91ee247c43ed855b1d921f4c9c08dd10fb14e063eb9381046248d43e84f718faa3dc43e84ec98fb23b240f987d09d9301fc14b8e86a78b1f449e293b124294f7639193dca78b1f2c9e28ec90fa61f6490a81eb010e448407c80f72b9d44863ed8f750fb242bc90a912126da525a764d2151d924f163e993c5287e1f6c3e887d9068e48540f187cb0f0203bc2058f75215e5b3489096d928821f1c3ea96212c264d749c68f530c5a3aa2a1fcf750f964f1490a943f1a561f5271fc7d31c7e3dd29e2c7d30f964f1483287d5242a1f443ec9117178e2ddc7ba87d327ce1f6c33d87cb0f0242bc3cd8bb703c63f4c4fb8d6f0f92556c4af92ad12e638147e78b47218628c487487c713ca038463391b12d9a5ad4a3d921d269a587c1a1900d223e3b6c8eb8ee7251a355c9f28a491c0e52b40c390c91c1e54fc9c58f7b1e5656c47e095912a324d1498a935327ea5424a6b930d2a894f9e3ec90650faa0afc90a87d10f961f4c9f393c50f8d41967ba8d2b0f9538fe71f90649eeb3dd467496629eeb3dd47a891310f953d463e78f512cd21f2a7a8c7cd1ea21f34b3187cf0fb21f4490a8e5f23fd3d467a887c69eeb1f4cb3192150fb21f440f18f750fb642bc3e496b124461e74b6a856f0c0a45e478296631fc21f42782c7c70be63c14b528ddd088e111472687cb0f023b6ab6ad2230f9e59a43e55179a4461f2cb34cf750fb61f4c857879d0f02156cb3192150fb21f440f18f750fb642bcb3491792daa448480c52238f961f443e696b10fb2488c7a88f750fa6598cb6e8e589ea31f4c3e89663056648543ec81e31eea1f6c3e791ff032e3d4404396d501f2399ca4787cb0816528a911c7c72d625b76b318fe10fa147feb3491ff2db95ac63e98f750fb61f543be90af0dbe1f243e89663242a1f640f196b1244642bcb588f750fb61e743e987d50dbe1f44b3192150fb2078cb6a96570f95488e3e7856f0c0a488c34186811bba45c46d285ef0f955ac658892150fa23f4c4af96b121861f248df8a731b8a435c4fb8dc3258254ac3e78a490f9a2ddc85787d51e6a2ed45a387d32cc63dd43ed8b570fb21f2c518905d081647147c987c713ca4a747ae8bc72a6a4a4c76b934521d642f470a90bf25de51749a991e5219a2d945b3921325e62d6c36095212892542ca8451bf8fa646fc3e88cf12cc537460778dd10fa14c56a2e93152101598e3e587d12cc644c43e787d9068e1f4490a93b12d9a46fab31c7cb242a1f443e496631a964ec490387c90c1e42bc26287cb1eea1f6c6c6855b0f3a1f4415292150fb2078c9d8942f2d6a1f4c3c0840b203208c495d828b227a023404586d126ce569c6948f531aea4aac93052078fa64f143e356638f9648543e8966313ca4ec49e287d2acc72c444af8973255a38145188a49238a430cb31920713ee35bc7348e1d0f9a487ca248e1b2b925a3c6398c6f1b0647f486894ef0f922ddc3e592150fa23f4c7ba87db16ae42e4a8696eb29b653c452489f70f9a487ca2492150fa25a3c63787c90f963dd43ed91090f9e35dc2f78563276213cc95a54f18faa2edca78934529722ddc9568973242a1f447e98b111eea2d5c3ec895f27624a043e98b471a422f1ca8490eb16b643346c4935320b552e63e78d77088217bc9d884f109e61f4c95b878108161b24a5c4d4ba42a1f643e881e31eea1f6c85787cf1aee4ec427a84f109e61f4c89092b71a9544268578f3516ae2c444af8973255a381451891c52186598c9038d6f1cd2387470d95c923fa4344a7792150fa23f4c85c950d2dd6536c5bb87cb0fb24ec43e98b471a4254248848b5b221a43346c495c71b3a47dc8878dbd0d9243f4a2f51f7a3ee1f643e88f75242a48cca6790ef1c2a2f1c85f92811b51487e3e592150fa2487c9d893c50fa5487e4af90c312e64ab470296631462481c8fe8a49238a27dc6b78e691c3a4344a7787c916ee1f2c90a87d11fa62c447ba8b570fb242bc3e389e5243e4ec43e98b4725263b5c69095b12a1a54245ad90cd1b124d4c6ce932d22ea48543e887c90f8e1f2c4af897327621f4c9568b111a4227945bb8a49168e27dc5ab8fd3243e28c46b78e692b625434a848b5b1b1238148e290c32cc6481c70e9293219a4d4c8fe90d129de3b5c6ce932d1622257c4fb87cd12e6292495687c913ca487c7028a31238a430cb3192071ade39a470e87d1242a4ec45a3929316ae47f486894ef1dae1f1c81c87caa2eb1f545db928122ea2f1cb5d90ef241e430470a90bf1f422f745ec8bdb0e5e0c4439894fd2da64bcc9af532da42a1f643e881e31eea1f6c3e785ef0ac64cb45e395389a431f2c3e9840b1eea1f6c3c092150fb21f440f18a751a42417422085ef2576535ca5c5039a35608c481c4da99b522ed48894fe18fb248546338fe1242a1f640f5921d290d5b76b6e9668a43b1f6490e9214a0b75174907905aa37f1f4c3e393c50f95523e3ec87cb1eea1f6c3e98781081648540f1948f010e45e4a6b936d237d33a66749214a103)) (q (ReplayFast.packedGroup 5 0x1f6489d87cb03e6501c3ea94ed235544ee9d8913b0fb1501ea0387cf1b1a1f2aa03c7cb27621f64a03913b0fa5501ea0387d92a9e5abc6bb87c8aa9f4ec4aa793b50f8e5abc3e4860903e613c42798f8b0baa4adc89d8c67246a3764364926d24d64b64b1295c50816480aa03d40726aa1f4aa03c7cb27620a5cb5787c90c121f640f98217280d5abeb5787caa6ab4d54b085407a6aa501a7c5d3551f1535de9aa8d76a56f4d5495b554fa6aa553a9dad3b526ab1f649aa8f1f0fa158463ec96110f9218243ec96110f9213949e293f2ac4b3634b1287cea80f501cafd87daa4d707f49354d779b1a35dc3ed4d8d9b1a501a9f9d3f30fb54ade95b87daa4d7039403e926aa78b1f2c6c693c4ad5f5abca03513b842e48d29d8d4070f955abe6c696af0f9d4d563e594078fa2501c9e287cea80f501c9aa87d927621f5415f913b2d4d4ec69d88d2b1ee94ec69d89214ad4f1f2490a96a727621f4aa03d407278a1f3aa03c4411eea501c9aa8edb242a4cdc3e4958f0fa61aec9e28cdf19ce42bc67297070f9a1f640f185ef080a50a47ba940726aa3b6c90a93370f92563c69554298faa0afca1492d52ad2548c1568cf70cca4f62a91c4052a461f4c66f8ce51eea120471f91bd1c65563e7ba87d9242a1104ac793a11d8a3662a03d4070fa6102c76d9355242a1f640f193370f924f143e785ef215a1f5491b921128521104a495237a80e3b6c90a9355266e4f143e787d903c642b43ea923719121f343e482bf25aa50cc2f787d3081650a4ab4906b2b8a17146eb8d311ed541aea038edb242a4d549e287cf0fb2078c85687d5246e32243e682bf20d63dd2a49d4930da25362908cf7508824842856d4071a563dd2a03d3b124293b6e76d87d3278a1f3c22087c7081617eca034edba76248529aad215276242bc7ba87db0f361f6490a87d30cf61e049aa85ef0ac63b6c85696a72dbe1f249e28e10a6ab4f143e754298fb20afca149354abf736343e796af0f9213942f695fb050936363ec87d11b1a3c7c3ed4d8d8fb236343e892750fa6391c0f98c650ab61e74b5a94ed0f023c7c80c4d8d8f8e1f443ec8d8d1ee23c7c3ed4d8d8f8e1f443ec8d8d1e3e1f6a7b8cf710f92319472393dd0faa1f443ec92d12a9936363e887d91e3e31947b887c91c8e36343e887d924ea1f4c3c081f329da1e742ad860f054a131403f923120321f5477e87d10fb207cc03f80f901ee52d277ecefd1cf63fcc1ec83db1aea442c7264e478fa23dc472387d10fb207cc3eb833f2d4601fca0c8eef01f252d2a0cc7d10fb249d43e981f329da1f5431a94189c8f0a943ec927503e61f5c19f96a300fe) (ReplayFast.packedGroup 0 0x7d12762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400600000000000a000000004000000088000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400600000000000a000000004000000088000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400600000000000a000000004000000088000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 91, 122, 157, 159, 205, 206, 218, 234] 0x4000400600000000000a000000004000000088000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xf25dd3b8)) (leaf 0x1c23644c859)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13466127c)) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x114e2226a)) (leaf 0x11e21c07807)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0)) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x102dfe260)) (leaf 0x2023fc7e8f1)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x14685c)) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x126645274)) (leaf 0x119882)) (.fork (leaf 0x19a32462845) (leaf 0xe35bf24e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 37 6 (by decide))⟩,(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 28 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩,(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(pinD h 45 0 (by decide))⟩,(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 33 6 (by decide))⟩,(pinD h 0 1 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xfb5ef25c)) (leaf 0x1f23c474869)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x142854)) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11de34270)) (leaf 0x19231c24847)) (.fork (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1578fe)) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x133836)) (leaf 0x6604c)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x14b866)) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12d653278)) (leaf 0xb6d662ca)) (.fork (leaf 0x1ba3646a8d3) (leaf 0xea5cd252)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 21 4 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 41 0 (by decide))⟩,(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 31 3 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩,⟨⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩,(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 26 0 (by decide))⟩,(filled h 37 (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩,(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 35 6 (by decide))⟩,(prev h 1 7 (by decide))⟩,⟨(up h 106 [105, 108, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12d8aa)) (leaf 0x1fa3846e85d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13866927e)) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13783e)) (leaf 0x1322540c815)) (.fork (.fork (leaf 0x15a2944682d) (leaf 0x17e6f52a6)) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x106e06262)) (leaf 0x4e01c)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x1546a1540)) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x129e4c496)) (leaf 0x11a804)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0xe75c7250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 38 7 (by decide))⟩,(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 30 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩,⟨⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩,(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 24 6 (by decide))⟩,(filled h 13 (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(prev h 46 7 (by decide))⟩,(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 34 6 (by decide))⟩,(pinD h 1 0 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xfedf625e)) (leaf 0x1fe3e47b877)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x144858)) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12263d272)) (leaf 0x1d638c35863)) (.fork (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bb)) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x110619268)) (leaf 0x3905a0ac15021012)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x1696cb29a)) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0xf21a424829) (leaf 0x130e5a27a)) (leaf 0xb9d6c2d6)) (.fork (leaf 0x1f23846c8d7) (leaf 0xee5d5254)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 22 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 43 0 (by decide))⟩,(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 32 5 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 5 (by decide))⟩,(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 27 4 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 52 7 (by decide))⟩,(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 36 6 (by decide))⟩,(prev h 2 6 (by decide))⟩,⟨(up h 108 [107, 112, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xf4de2258)) (leaf 0x1ba36c6689d)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13f84e)) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11762726c)) (leaf 0x13e23c0f80f)) (.fork (.fork (leaf 0x16a2b452885) (leaf 0x1528f4)) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1318b2)) (leaf 0x2023e4788e1)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x14785e)) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xf21642b819) (leaf 0x128649276)) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3a06c0d019231844048) (leaf 0x1288a0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 38 0 (by decide))⟩,(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 29 4 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩,⟨⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 57 1 (by decide))⟩,(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 3 (by decide))⟩,(prev h 0 4 (by decide))⟩,⟨(low h 100 [99, 104, 108, 116, 68, 36] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xfcdf23e2)) (leaf 0x1fa3c47686d)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x143856)) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11fe3846e)) (leaf 0x1ae34c2b853)) (.fork (.fork (leaf 0x1f62ec5989b) (leaf 0x2b3)) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10de14266)) (leaf 0x7c078)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8)) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xd219c31827) (leaf 0x13d8ca)) (leaf 0xb8569236)) (.fork (leaf 0x1ee37c6b8d3) (leaf 0x12a8a4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 21 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 42 0 (by decide))⟩,(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 31 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩,⟨⟨(up h 93 [89, 77, 125] (by decide)),(start h 1 (by decide))⟩,(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 26 6 (by decide))⟩,(filled h 59 (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩,(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 36 1 (by decide))⟩,(inc h 2 3 (by decide))⟩,⟨(up h 107 [105, 111, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xf8dea25a)) (leaf 0x1fa3744e85d)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13b66f280)) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11b62f26e)) (leaf 0x13a26c0e81b)) (.fork (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x10960b264)) (leaf 0x60040)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x15b6af55c)) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x12c651278)) (leaf 0xb4d622c2)) (.fork (leaf 0x1e238468851) (leaf 0x129822)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 20 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 39 6 (by decide))⟩,(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩,(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 25 4 (by decide))⟩,(filled h 31 (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(prev h 48 7 (by decide))⟩,(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 35 4 (by decide))⟩,(prev h 1 3 (by decide))⟩,⟨(up h 104 [112, 120, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x130830)) (leaf 0x1fa3ec5d87b)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x14585a)) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x13a8c4)) (leaf 0x1722d44c895)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x13583a)) (leaf 0x10a20c02803)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x14f86e)) (leaf 0xd65a5246))) (.fork (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13e84c)) (leaf 0xbb56f238)) (.fork (leaf 0x1f23846c8c9) (leaf 0xf05d9256)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩,(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 33 1 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 28 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩,(inc h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(inc h 3 2 (by decide))⟩,⟨(up h 108 [112, 100, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xf3de0258)) (leaf 0x1be36c6989b)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x134e6227c)) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x13683c)) (leaf 0x11e22c0780b)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e72a2)) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x103e00260)) (leaf 0x2023f4788e1)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15069928c)) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13b846)) (leaf 0xb0d5a2b2)) (.fork (leaf 0x19a31442845) (leaf 0xe45c124e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 19 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩,(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 29 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩,(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 23 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 45 6 (by decide))⟩,(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 34 0 (by decide))⟩,(prev h 0 2 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xfc5f125c)) (leaf 0x1d638c658ab)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14267d284)) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11ee36270)) (leaf 0xfa1b42e84d)) (.fork (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x158880)) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x10ce12266)) (leaf 0x73)) (.fork (.fork (leaf 0x1aa2744a885) (leaf 0x1626bd296)) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12de544a6)) (leaf 0x11b886)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0xeb5cf252)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 21 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 41 6 (by decide))⟩,(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 31 5 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩,⟨⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 63 0 (by decide))⟩,(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 26 4 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨⟨(up h 74 [78, 66, 106] (by decide)),(inc h 50 7 (by decide))⟩,(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 35 7 (by decide))⟩,(pinD h 2 1 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xf7de825a)) (leaf 0x1fa3746a89d)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1408d0)) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11a62d26e)) (leaf 0x13225c0c817)) (.fork (.fork (leaf 0x16e2d459833) (leaf 0x181efc2a8)) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x132834)) (leaf 0x5b036)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x1576a7290)) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13c848)) (leaf 0xb4561234)) (.fork (leaf 0x1e2384688cd) (leaf 0xe7dc8250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 39 1 (by decide))⟩,(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 30 3 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩,⟨⟨(up h 89 [90, 91, 25] (by decide)),(inc h 59 7 (by decide))⟩,(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 25 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 47 6 (by decide))⟩,(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(inc h 1 2 (by decide))⟩,⟨(up h 104 [102, 112, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xffdf825e)) (leaf 0x1fe3dc5b877)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x14968b288)) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12363f272)) (leaf 0x19231444885)) (.fork (.fork (leaf 0x1822fc5b83f) (leaf 0x2bf)) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x11161b268)) (leaf 0x3906a0cc19021022)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x14e8ec)) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13165b27a)) (leaf 0x11c808)) (.fork (leaf 0x1c23646a8c9) (leaf 0x12b826)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 22 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩,(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 32 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩,⟨⟨(up h 95 [96, 91, 31] (by decide)),(start h 7 (by decide))⟩,(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 27 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩,(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩,(pinD h 3 0 (by decide))⟩,⟨(up h 108 [106, 112, 100] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xf5de4258)) (leaf 0x1c23746689d)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13766727e)) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11862926c)) (leaf 0x19e23c2780f)) (.fork (.fork (leaf 0x1ce2dc53827) (leaf 0x153876)) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x105e04262)) (leaf 0x2023c4708c1)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x153ea028e)) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xf216424819) (leaf 0x128e4a492)) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1d63346584b) (leaf 0xe65c5250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 19 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 38 5 (by decide))⟩,(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 29 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩,⟨⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 58 0 (by decide))⟩,(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 24 4 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 6 (by decide))⟩,(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 34 4 (by decide))⟩,(prev h 0 6 (by decide))⟩,⟨(up h 101 [102, 117, 37] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x12f8ae)) (leaf 0x1f23d45a875)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x145e84286)) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12163b272)) (leaf 0x1ca38c32863)) (.fork (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b7)) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x134838)) (leaf 0x7f07e)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d86a)) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xf21a433829) (leaf 0x13065927a)) (leaf 0xb8d6a2d2)) (.fork (leaf 0x1ee35c69897) (leaf 0xed5d3254)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 42 6 (by decide))⟩,(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 32 3 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩,(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(filled h 62 (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 0 (by decide))⟩,(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 36 5 (by decide))⟩,(prev h 2 4 (by decide))⟩,⟨(up h 107 [105, 123, 75] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x12e8ac)) (leaf 0x1c237c6b85f)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13ee764ea)) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11c63126e)) (leaf 0x1c628c31823)) (.fork (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1568fc)) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x10a60d264)) (leaf 0xc3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4)) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12ce52278)) (leaf 0xb5d642c6)) (.fork (leaf 0x1b635469853) (leaf 0xe95cb252)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 40 6 (by decide))⟩,(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩,⟨⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 25 6 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩,(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 35 5 (by decide))⟩,(prev h 1 5 (by decide))⟩,⟨(up h 105 [106, 109, 41] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x101dfc260)) (leaf 0x2023f47d87d)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14ce9228a)) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x125643274)) (leaf 0x2023fc708df)) (.fork (leaf 0x1ca334648c5) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x113e2026a)) (leaf 0x5a09406805)) (.fork (.fork (leaf 0x1422744d88d) (leaf 0x1706d929e)) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x133e6027c)) (leaf 0xbbd702de)) (.fork (leaf 0x1c236464859) (leaf 0xf15db3b4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 23 3 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 44 6 (by decide))⟩,(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 33 4 (by decide))⟩,(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 28 4 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩,⟨⟨(up h 78 [77, 80, 70] (by decide)),(inc h 54 7 (by decide))⟩,(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩,(prev h 3 3 (by decide))⟩,⟨(up h 108 [112, 100, 44] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x12c8a8)) (leaf 0x1f637c6d8d3)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1346614c0)) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x11562326a)) (leaf 0x1322240c809)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x151872)) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1035ff260)) (leaf 0x2023fc788e1)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x1468dc)) (leaf 0xcbd90240))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x126e46274)) (leaf 0xb0559232)) (.fork (leaf 0x19231442845) (leaf 0xe3dc024e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 37 6 (by decide))⟩,(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 28 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩,(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 23 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 45 1 (by decide))⟩,(inc h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 33 7 (by decide))⟩,(inc h 0 1 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xfbdf025c)) (leaf 0x1f63ac718cb)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1428d4)) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11e635270)) (leaf 0x19a32c2684b)) (.fork (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x10c611266)) (leaf 0x78070)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x14b8e6)) (leaf 0xd2d9e244))) (.fork (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12d6534a4)) (leaf 0x11b806)) (.fork (leaf 0x1ea3646a8d3) (leaf 0xeadce252)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 21 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 41 1 (by decide))⟩,(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 31 4 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩,⟨⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩,(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 26 3 (by decide))⟩,(filled h 55 (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 50 1 (by decide))⟩,(inc h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 35 6 (by decide))⟩,(pinD h 2 0 (by decide))⟩,⟨(up h 106 [105, 108, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xf75e725a)) (leaf 0x1ba3546689d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x140850)) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1378be)) (leaf 0x13a2540e815)) (.fork (.fork (leaf 0x1762dc5a8b3) (leaf 0x1548f8)) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x107607262)) (leaf 0x54028)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x148860)) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12a64d498)) (leaf 0x11a884)) (.fork (leaf 0x1c2344668c9) (leaf 0xe75c738c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 20 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩,(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 30 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 1 (by decide))⟩,(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 7 (by decide))⟩,(filled h 19 (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 47 0 (by decide))⟩,(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 34 7 (by decide))⟩,(pinD h 1 1 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xff5f725e)) (leaf 0x1f23dc5b877)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1448d8)) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x122e3e272)) (leaf 0x1021f43c875)) (.fork (.fork (leaf 0x1822fc5d83f) (leaf 0x2bd)) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x110e1a268)) (leaf 0x790da1ac35061092)) (.fork (.fork (leaf 0x1b22644b895) (leaf 0x14e86c)) (leaf 0xd55a3344))) (.fork (.fork (.fork (leaf 0x1d21e434829) (leaf 0x130e5a4b2)) (leaf 0xba56d2d8)) (.fork (leaf 0x1c23646b899) (leaf 0xeedd63aa)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 22 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 32 6 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩,⟨⟨(up h 95 [96, 93, 31] (by decide)),(start h 6 (by decide))⟩,(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 27 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 53 0 (by decide))⟩,(prev h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 36 6 (by decide))⟩,(prev h 2 7 (by decide))⟩,⟨(up h 108 [107, 112, 76] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xf55e3258)) (leaf 0x1fa3846e8cd)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13f8ce)) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x117e2826c)) (leaf 0x15e23c1780f)) (.fork (.fork (leaf 0x16e29c51827) (leaf 0x17aeee2a4)) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x105603262)) (leaf 0x2023e478881)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x1478de)) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xf21642a819) (leaf 0x128e4a276)) (leaf 0xb255d2b8)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0xe5dc4250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 19 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 38 1 (by decide))⟩,(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 29 5 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩,⟨⟨(up h 83 [81, 91, 19] (by decide)),(inc h 57 7 (by decide))⟩,(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 46 1 (by decide))⟩,(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 34 4 (by decide))⟩,(prev h 0 5 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x12f82e)) (leaf 0x1e23b4668ad)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x1438d6)) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x139842)) (leaf 0x1b634c2d853)) (.fork (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b5)) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x10e615266)) (leaf 0x7e07c)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298)) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xee19c31827) (leaf 0x12fe5827a)) (leaf 0xb85692d0)) (.fork (leaf 0x1be35c69897) (leaf 0xecdd2254)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(pinD h 42 1 (by decide))⟩,(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩,⟨⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩,(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 26 7 (by decide))⟩,(filled h 61 (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩,(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 4 (by decide))⟩,(prev h 2 3 (by decide))⟩,⟨(up h 107 [105, 111, 75] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xf95eb3d4)) (leaf 0x1c237c6d85f)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13be704de)) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11be3026e)) (leaf 0x1422741081d)) (.fork (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1857032aa)) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x109e0c264)) (leaf 0x43)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x14a864)) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12c6514a0)) (leaf 0xb55632c4)) (.fork (leaf 0x1ae35469853) (leaf 0x1298a2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩,(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩,(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 25 5 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 49 0 (by decide))⟩,(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 35 4 (by decide))⟩,(prev h 1 4 (by decide))⟩,⟨(up h 105 [106, 107, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1308b0)) (leaf 0x1fe3ec5d87b)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1458da)) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x124e42274)) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x11361f26a)) (leaf 0x11221404805)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x14f8ee)) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e8cc)) (leaf 0xbbd70238)) (.fork (leaf 0x1c236464899) (leaf 0xf0dda3b2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 44 1 (by decide))⟩,(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 33 3 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 28 3 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 54 1 (by decide))⟩,(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(inc h 3 3 (by decide))⟩,⟨(up h 108 [112, 100, 76] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xf45e1258)) (leaf 0x1f636c6989b)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x134e624c2)) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x116e2626c)) (leaf 0x12223c0880f)) (.fork (.fork (leaf 0x1822844e821) (leaf 0x152874)) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x131832)) (leaf 0x2023f4788c1)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x150e9a28c)) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13b8c6)) (leaf 0xb155b2b4)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x128820)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 19 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩,(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 29 3 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩,⟨⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩,(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩,(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 34 1 (by decide))⟩,(prev h 0 3 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xfcdf225c)) (leaf 0x1e23b4728cd)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x142e7e284)) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11f63746c)) (leaf 0x1aa34c2a853)) (.fork (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff182b0)) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x10d613266)) (leaf 0xf3)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x14c868)) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xda1a432863) (leaf 0x13d84a)) (leaf 0xb7d68236)) (.fork (leaf 0x1be35c698c7) (leaf 0x12a824)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 21 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 41 7 (by decide))⟩,(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 31 6 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩,⟨⟨(up h 92 [91, 90, 124] (by decide)),(inc h 63 7 (by decide))⟩,(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 26 5 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 51 0 (by decide))⟩,(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 36 0 (by decide))⟩,(inc h 2 2 (by decide))⟩,⟨(up h 107 [105, 111, 99] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xf85e925a)) (leaf 0x1ba3344e85d)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13ae6e280)) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11ae2e26e)) (leaf 0x14226410819)) (.fork (.fork (leaf 0x1762d459833) (leaf 0x15587a)) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x108e0a264)) (leaf 0x5d03a)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x157ea8290)) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13c8c8)) (leaf 0xb45612c0)) (.fork (leaf 0x1e2384688c9) (leaf 0xe7dc838e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 39 5 (by decide))⟩,(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 30 4 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩,⟨⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 60 0 (by decide))⟩,(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 25 3 (by decide))⟩,(filled h 28 (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 7 (by decide))⟩,(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(prev h 1 2 (by decide))⟩,⟨(up h 104 [100, 112, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1005f925e)) (leaf 0x1fe3f47d87b)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x149e8c288)) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x13a844)) (leaf 0x13a25446885)) (.fork (.fork (leaf 0x1fe2fc5d83f) (leaf 0x63e)) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x111e1c268)) (leaf 0x790ea1cc390610a2)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c)) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13165b4b4)) (leaf 0x11c888)) (.fork (leaf 0x1f23846c8d5) (leaf 0x12b8a6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 22 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 43 7 (by decide))⟩,(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 33 0 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩,⟨⟨(up h 95 [93, 127, 31] (by decide)),(finish h)⟩,(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 27 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩,(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 36 7 (by decide))⟩,(pinD h 3 1 (by decide))⟩,⟨(up h 108 [106, 112, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x12d82a)) (leaf 0x1fa3846e89d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x137e6827e)) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x118e2a26c)) (leaf 0x1a624c29813)) (.fork (.fork (leaf 0x1762b45582b) (leaf 0x1538f6)) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x106605262)) (leaf 0x42004)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x1546a128e)) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12964b494)) (leaf 0xb355f2bc)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0xe6dc6250)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 38 6 (by decide))⟩,(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 29 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩,⟨⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 24 5 (by decide))⟩,(filled h 1 (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(inc h 46 7 (by decide))⟩,(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 34 5 (by decide))⟩,(prev h 0 7 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xfe5f525e)) (leaf 0x1fa3d45a875)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x146685286)) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x121e3c272)) (leaf 0x1ce38c33863)) (.fork (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b9)) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x10fe18268)) (leaf 0x2702e03c04005006)) (.fork (.fork (leaf 0x16e25c49817) (leaf 0x14d8ea)) (leaf 0xd4da2342))) (.fork (.fork (.fork (leaf 0xf21a432829) (leaf 0x1306594b0)) (leaf 0xb956b2d4)) (.fork (leaf 0x1c23646b8c9) (leaf 0xeddd4254)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 22 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 7 (by decide))⟩,(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 32 4 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩,⟨⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 4 (by decide))⟩,(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 27 3 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 52 1 (by decide))⟩,(prev h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 36 5 (by decide))⟩,(prev h 2 5 (by decide))⟩,⟨(up h 108 [107, 112, 100] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xfadee25c)) (leaf 0x3846f0dc1b034050060)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13f6774ec)) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1388c0)) (leaf 0x620b414825)) (.fork (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x10ae0e264)) (leaf 0x64048)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x15eeb6294)) (leaf 0xd259d244))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12ce524a2)) (leaf 0xb65652c8)) (.fork (leaf 0x1aa34c49853) (leaf 0xe9dcc252)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 21 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 40 7 (by decide))⟩,(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩,⟨⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 25 7 (by decide))⟩,(filled h 35 (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(inc h 49 7 (by decide))⟩,(inc h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 35 5 (by decide))⟩,(prev h 1 6 (by decide))⟩,⟨(up h 105 [106, 73, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1025fd260)) (leaf 0x1fa3ec7a87d)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x14d69328a)) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x125e44274)) (leaf 0x119802)) (.fork (leaf 0x19a32462885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x11462126a)) (leaf 0x9a11406805)) (.fork (.fork (leaf 0x13a26c4a88d) (leaf 0x150870)) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x133e604be)) (leaf 0xbc571238)) (.fork (leaf 0x1f23846c859) (leaf 0xf1ddc3b6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 44 7 (by decide))⟩,(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 33 5 (by decide))⟩,(pinD h 0 0 (by decide))⟩,⟨(up h 98 [100, 102, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩,⟨⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 55 0 (by decide))⟩,(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 37 5 (by decide))⟩,(inc h 3 4 (by decide))⟩,⟨(up h 108 [112, 124, 44] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x13c12846b5828602da359c0a104a91ac612682588d5f0af410f46ad826a0a9409946ab80de094a353c0690d4d1a5e05880a70d2e064c12b46a980f2094a353c06b00de093c0b181988d4b093c13f86a3802a093a34fc69f0a591a8634f852e8c3b18742b2469f8a52185c295461d8ac218742b1469d8156095405580a70162095c0c981a08d131a2429e469b8d1214fa34cc253012a192234bc1ad04ad1a560ad81690bfd1a4e10c821704d6035c130469180f6094a347c12d04d51a36099826a8d1704bc13546898a72186429d468784b2016c05b468581e6094a341c21d0bfd1a0610482130bfd19fe04b82528cfb19140af815d009e00a4127467b84a619e6078802100ed19de2f785fe8ceb08cc1188255022a09b2339c123047609b2338c07501da01f2337c5a70b6d183e30785108cdb183c287466b8c1e1432306c60d086d19a630684348ccf183421946658c1a10c2331c60d085d18fe31f83f28c27184c1f146618c260f8232fc61307bd197630983dc8c17182c1e1465b8c160f0232cc60b077d195e30583bc8c7b18f41d946558c7a0ec231cc6390735194e31c83988c6b18d41b746518c6a0db2323c64706ad184630883488c13182419d46318c620cb231bc6370639181e303830c8c0b1814173462d8c5a0b5a327c62d05a919362d482c28c97005c127464980fe094a321c25f03aa076413080bd018916e604a80888c1f1424307850a8c1b10ac306842c8c7b18e41cf863d0b7118e631a86390c8518f631c863d06ed18d6323863506b118e631a863906b9191e1a983550c8b00cc1288167006e093a321c373070a0e1c2eb836c8c6b18d4308834a8c6b18d4304833c8c6b18c431a832e8c6318dc318831e8c6f0c6418d862f806209440a5802f049d18fe309863f07c9184e1ec861307b518fe31f863d0c720f541e386410c5e0e241ba837706ce0d6c01e83528c5f182c31f86310c6a182431c861107aa19041eb83c30c760ec41ce862f063e0cbc31b833d06960d72320c3c9078e0a5c1be463b87920f1c1d2829b074d18de31886350c1218441e483c7073a0e7c1c88393070a0dcc317831f065e0cf41a5835906a60d54023817b04a118be1c9839107920f1c18c831b009205f4128463f8c1618fc1e2460b8772182c1dd463f8c7e18e431e83b5076e0e941d3862f06b60ddc2dc839d0c670e4414c83928b7316e41c4462f874e0e941a9829306a918f631c863d06c118e631c8611069918e631c8609067d18e631a8639066118fe318863e8c6b18c431a83208c6318c4303830e8c6318c4302862d05f60bf417a82f705ce0b54168827b05a518fe31f86350c7218f43088609074616e41c483a107260e441908331067e0d341b0837706b60d741a9835506960cf4197831f06320c6c025817f04a116e631e86310c0e18d431c86090c22175c2dc85bd06be0bec1ba830f07160c841b8833106b60cfc1a6463d8c7a18441a7463d8c7a18241a0463d8c7218f419946398c6a18e419246358c6a181c18846358c6218d418046318c0a18c4174460585c6181417245bd8b7a0df231fc63f0c22182431e86390c0e18d41c6838f06fa175c1ba85b906be0d3c1a08333064a0c4417f85bd85ea0a0c17b45b986fa0d4c14883548baf0df41b3829506d118fe31f86390c7a184430486070c620de41bd836706d2175c188832506660d041a7835f06c20d4c1a6833f06620c8418785b905d20bec01f82f48b730b8c2dc82e48baf18d431882ff06020bdc17485d705c918fe31f86110c1218f431c86070c6a18c4316836306ca0d4c1a7834106660c8c192831906220bfc18082f505d6004416882d48c73181c31c83128c0f0c24303830a8c7f184431f83508c230d1430883468c7f182431f83428c130cdc30483388c7f18f431f83348c7b18f431c832706520c6418983090b7a0c2a31fc63f0c7a0caa31fc63f0c5e0c5a31fc63f0c660c1a31fc63f0c6e0bca31fc63f0c760b8231fc5b50b660b3a31ec62f0c720c52317c6330c5e0c12319c6370c660bc231bc63b0c6e0b7a31dc5b30b620b3231cc62f0c6a0c0a317c6330c5e0bba319c6370c660b7231bc5b10b5e0b2a31ac62f0c620bb2317c6330c5e0b6a319c5af0b5a0b22318c62f0c5a0b62317c5ad0b560b1a316c5ab0b520b12315c58504ca160a310c621096918a631084b28c4f188425846258c4212ba311c4ad0c43096c255461f80120ac4005461d80120abc005461b80120ab40054619800a0aac0034617800a0aa40034615800a0a9c003461380120a740054611800a0a3c003460f80020a34001460d80020a2c001460b80020a24001460980020a1c001460780020a14001460580020a04001460384ce097413b460184ca096c13a45ff84ba099c13945fd84b6099413845fb844a002a2fcc223001517de10380068beb081400345f38406001a2f8c1ed000d17be0f580068bdb07a400345eb83ce001a2f4c1e3000d179e0f080068bcb001c0ef80048bc7001c0ee80048bc3001c0ed80048bbf055400345dd82a6001a2edc151000d17660a780068baf051400145d581ee00222e9c0f50011174607580088b9f03a400445cd81ce00222e5c00901ca002a2e4c00901c6002a2e3c0650011171603180088b87018400445c180be00222dfc051000116f601380008b77009400045b98032) (q (ReplayFast.packedGroup 6 0x12dc06084b88e6f033439b4741817a1c5231bc0ff045209aa2efc7390bbe1cba365c6cb0c6d1a9e2f6869c8def03bc37b470980de1c24353473f827e09b2350c6a104a91826128814702c61c5a318c1a90335195612881490caa1c5a308c4c70542131233fc4b7018612e2389c39302f20e42383c0e101be17f2382c4e90546139a326c4b7038612e237bc0ed0c011c2615d819a8d9b0d9c0b783688c5b09840e9862c8c6f18dc13646eb82e21bac2fe4603831a180a32ac15902ca17fa30cc0dd0c3117762fa85dc8c07062c301462d837e19ca34fc1f103ee181a2ebc57b0bae15e2350c0a504ad1a2625b80bf09711a6e2088085081d19f633e815d04a116f617a802305ed19de22386e9089117762ee86768deb18bc37a46f189a2133c37884e109ba13c427686e10c56146428b85bd0c3a155437746f583220222327c0cf03fe09a230dc4bb0991188e25d84cc8e1b1c34311471188ae1c42331c663089518e620284128c8f0fac1fc465d87d60fea32bc6570cb9181630286468c6b181431a46f38c0a1bca31ac6350c711bce31a83968c8f191c1ca46e78dce167a371c57d0dc51bbe37785768c7b18f437945bd8c7a153a307c4f70c1d1bc627a86f08df3134c27246218c42130a37fc6ff0df1196e229845e8c1b106c30646db88361b6a31fc63f0819194e329865a8c7318e42de46478c8e0dfa379c6f30aa11876379854c8c8f191c1b546358c8e18d2373c5950dcd1b8e2c086e28ddf155c377463d8a3618f2307c5070c1d1bc6282860e8cdb140c33646e18a0219b2335c4ff0cd518ae27e866a8c4312a43104629894e18a2313c4a50c4d189625186248c47128431146f989061be237dc4810df51bf623f86fc8e1711f4385470d88f61c3237fc46b0dfd1c0623487008e07119c381470f88ca1c3a388c4630e211836213860c8db710a43064669884a19a2333c4230ccd199621086648cc7107c3314661879e198232fc3cd0cbd19761e5865c8cb70ebc32d45bd875a196a32cc3ab0cb1195e1d486568c6b18d42de46058c0a1b6a337c5a50cdd1b8e371862b0dc11bbe37786f10c3a156430d463d8c7a193a379c6f30de918f631e869a8de71bcc344463d8c7a14da379c6f30a6918f631e86a08de71bcc34f463d8a3e18f2379c51d0de51be637c862c8df71bec32a46fd8dfa1b32385c70b0e111c3638686f68c1b183432646698cd21c12333c6670e0d199633287128cc7198c33f46478c8e184431886088e7b07f412f46c18d8209aa35ac6b504b119c633882528c87075c32146a58d4a192a30cc61901a11cee0d882568e7306ac12b4737822e09a239ac18504a11cce03e82528e6301dc129472f835e095a396c19f04a91cae0d282548e53068c12a4727827609b2392c1cb04bd1c8e05d82588e430474134471f816e096238ec0b904b11c6e09a826a8e33060c12847178302094238ac013049d1b160e4825e8ce7073c13046c78d8e19cc12b46158c2a079233ac6750d89181630282f88cff19fc21e47138cfe10fa388c46d08dd1c3e23684708e1b1214243470b890a122237bc6f709291c2637b84968e0f19fc22047058cfe110a381c46d08e51c0623684748dff11b423b46fd890a122a37dc48509191be6242848e8d9b1bdc24c46558dee126a379c6f30a4918f637985268deb1bd42a2464f8dea151a30dc61b0abd1bc6378856a8ddf1bbc2b8464d8cfe1112316c6f709391b9e373859a8c27184c1f846e18dc2162a371c6e30b2118fe31f84008ceb043c33a82688baf040408186008c83008401181c68ca3046c13446858d0a098a305c11704d11a560c081830bea1a52303c17502ee17fa31bc0ad0372095231dc26901e2045a2dec5bd070118fe31f86138c2618ec31a86470c22182431886370c0e181417c82f50c160f441e3865100820d9a31dc63b0c72182c1e88641070118ee30583d30cb60f4431d83ac8b7b16f42eb8651070516f62de860505f2181c31b86310c12184432385d706d51816302862d0c9a0b0415f864f05a209e4169460b8c1618f43298393072219541d28299074d19fe21c867f08751bde37b82570d9a096424980a909211bde37b826d092606dc24846cd89261b3424846f789261b2c24846f38a42185429146f58dea0984379826b0416150a379c6f304a2150406d85428deb1bcc128854301b21502379c5430d26150230dc55b0c361572378c56904c61a142b346ef8ada187c2b746e78dce095c377826b0b3219cc2cb46ef8b2e1664373823904ad1b9e2cc86c70b2d1b862c386e104d608bc2c446e38b1a163c37186c58d8a09b2371c6e30dce09a2376c4b7038212e2375c6190bfd1ba60ca809904a91b9e2c6810f0b1d1b962d085a28dc7163433a858e8dc3161c36085888dbf1b4403e46dd81f61802369c6d301191a16110868504d11b6e30386368db312dc0e284b88daf06fc12746d582d605b42ff46c983a20982366c6cd0d911b4e13e808a8da301cc03886008d9f04c413546cd816606cc12b46cb816202d412c86c9836a0952362c6c5046a0952363c6c7024e09b2363c237047609ac09282568d8b19d408982688d87046413445b980d616e2360c10b045a09a235fc253034e09a400d80770c9203bc07685c10c011af60fa81ef0bfd1aee1288185056e060a35cc089011e17042e986008d6f) (ReplayFast.packedGroup 6 0x1aee34885e70e2d1b3e3448691012a1b3c38486bb0d41192e12182628d4b1ae4078825f04c6093c352801b001e0984351864b038218bc38e86730c6e1b4c12682588da7006c04a86d30b821a6238ec68904c208ac38e46958d221a5434446c58e6e097a333c6670d1117ae2f586c48c4f093413146a984a6192435480ed0c651ad635a82588c431a441d246898d2209423a7c2430e9d180e30186488e470964053813d0e451836306824e8b9f1cc42e786488c6b1a3c13046ff812602bc39145fb84b2025439147018d821c02374c1970dd11ab6356826a8c53033431445f98bf217ea348c69104a6098c37f8635049a1a2237fc0530c691b6e35582690cf7094c04a867a8d6b025435a46138806184a314c1d704bd1d8e36087628c1709a4066860a8d63057435882508eb309440a687588c6b18d412c46318ebe1b3e317814701111d763ae84548eab1d5436746bb84a2058c35d86310e2d1bf637a819a8c631bd4318474f8dda09b2333c6670e9d1c0e00d806b0101199e0a4866a8e3b053433946ed8d220954376825901561c723a4c2510c0e1d222e3c5c70c951a96127801b001e1a922ecc25703de1af40fa85d90ea51cde13480f10e6d1b0e02286c28c6b093413146fb8d821d740cc47018eba067236fc6df04a5184e309845d0e021bec31a84170cce116c38186fd0c521b6c37f86210c4e134437c8657080e105433284590e1e1c2c31284cf0de2138c311874b0e1a1814323464184a601ac32046e98dd2095a2fdc5fb0e5d1b9637286910cdd1c1e13687070bfa0484393464f8c9e1cf23a0c741049d184e30986688c6b18d420446578cae1932314c6290dc119a633487468ccf199c308471d8e3a0962345c68b04d51d0e2088087081d174e04480fb0ba51a4634882628c8f195c3234741803a1d0232cc6590e8517662ec85db0e751a46348824504d51a4612582690286093412c46cd86ce0da401d86cc8b9b094c035801b0e7e1734324473f84a6006c39f46a984a61aa414f86908d8b097c3628725056a1bbc38a46cd86ce0da436687570dd5191e32386390e211c7604a87228d631ac40af824f0e3a0984015815d0c8a183c06a80530d6d183e135824504c51a2e34582b30d9d1bb612682628d631ac4131471d8e3a098a311c62309be1bb4279860f0cd9189e313863c8ccb199434d46258c4a18aa31cc6390ced1c7638e871f0ec21c7c33a826d04d61c74123814100ae1a241294675848209aa38fc24d04b11c761248245049a09a4135825902861c743958253012a1c7a38ec24d04b21c74121826d048a09ac12482690286075415c816102ae094c33a85ff0d26014c33e45ff8bfe087c05582550bea17ca2ffc5ff0daa07cc10f4675857207ec100817304be197433a869c8dab02ac12a85ff0daa1a9a2f9c5f30d2d1bb6376861a8e871d0c32f46578e86195a310c6ed0c41188e37686228cef19dc33146db8db619dc32d469b8cee1132315c6ed0979184e30984188c6b18d41fe46118cee113a3a3c67708a118f637684be8dc31bb4260471d849a1c7239fc06b0e611c7638e82590492090c39f82688e3b0964029871c8de31bc426884cf09c613c4370860f0c7a1d1c28b86110c5519b637884ef0cd91b6e30986db0d36095c31f861d08391a6e309869b0db5184e31a84030c251bb6376825f0cfe1b6413046db88321b6a31ac6350e870f2439583c68db31b643a1824e8ec708fc3a2476180ae034c33e46838a921a0c2a5468f8d1e09aa377c1c30ddd1bc628a86f10a251ae607886b904c51d7e0a487548d73075c12f45cd8b9e02242e686b88c57132c31584df09d91b0611786c08eb70944106875a8ebb0424134824904c51906129801f0c811d6e0a687168cbb09a407886c28d271a4c32e82508eb31a0438b46618c5e1a4c02687168c23135c30884d48c8303c439846d780361b5c320475581fa098231bc63704c5184e309840a8c6b18d43aa465d8422036c135472b80aa09440c3805d04b11c2603487088e0b1c1412846f58d561bd22f8c24904c5186e26c84db0c36135a341c21b0d051c160b181490e2d19ae035824e8ddb19fc37682608c371354308861a8cdb19b431e85170c5619ac38284ea8cf307c433c82688e531ca42f8872a8d13025438f475786ce00e41b4465f8cbe1d5a377c0c3049d1876208818f081d18f628c863d0c3a1bba306c18902c6183415d81988cff19fc344824e8ddf1554377460587ee180c1fa460d8312058c0cd4677888e112433b819704ad1a3e07e868e8de3076413146dd81f21b723a4c6810e31174e04785d301111d1e3a387490de118fe31f860c8db718fc36d45bd8b7a1812326c64d0cb918d631a86608de716f4379463d8e9218f2323c64d0c8d1bbe3a386ee8c3b1d2430e47578c9a0fb23aac64d07dd184e30983fe8ba7174c2e286008c5b09840a4862c8cf3094c0f7867904bd1d4e12886070e6916e601685b88ea30754131474f8c5e0534044474d8182070412f474b89d2073427346538e36047c300463380ce01b430046158376185231fc613080618fa31ac5bd0c6a0e9c1d286330ca51c1627c870509f51d26298874904be193c29947498a6207f4299474784c615d431b85728c27184c326c3e70d560fa22dec5bd04a5194e37986528d131a24326825e8e8b09ac363871a8e87))) (q (q (ReplayFast.packedGroup 5 0x63c39787390bbe064c0bb8255015609b430486af0d7a1a7c362460980361ae431482628d1f1a2434886ad0d1e03f40b186090baa18cc31887168bab1a242ea866101151d463a8824504c51d460a1875104be03c42f8860a8ea31d4439086270286098431a873f0d6a1cac0fa81ef04c61c6c121826c8e371a2434886270bf61b2c04a8723015604dc12b82550e36064c30380f90dba1cec38c863301061a023a8c6890e42189c0a180950d0e09843a886350e7e17ec36586b50e561abc2f8821f04da1bb439b8723015604dc12f82570e3618dc07c86dd0c5a18cc127801b03261a54317868101061cbc39d817f0e691c8634886270286025434382610ea218d439f85fb0d961ad439587210d0a03bc078826304be193c35785f1043e1b5c136874f0ca21c8c05580cb0192010c382824f00d61a9436e86528d4b1a44130870504da03c412f86a50e0e04e438d86370d2a171e31785c70d011a5612b819304c21a5436486730bde17b42fc81bd0c07180c396464f8c9e07e432846358c6a1a2239fc1430e7e03b432587218be21c82325c10d04da090c13146358d26083c10686348e7f1cfc32582568e131a4434487170e1218c2304c6910c111cfe34481090e7e093c0b186c10b96172431381430d6a025439986ab0e12066c12a86e90da2044435980410d511cce344816301da172c2e487330ba21b4412a81930e02173c0d386c28e6703b4399473f81da025439f46298c52190a340c6890c5e0534047464b8c4e0254391864b04d918363448091011a00b4306464b8486098a39ac7350c4e0254391864b04d91cd634886890c4e1ad43958143012a095c38b873503521a043b1875f0cd61d4a3b1c7630df91d4e3488689012a189c35a872b0e2e03f4130814d0c62173412746818d221a2412b86270d6a1cac39a81a90d021d4c38b81430bf61b2c04a80690c62093c2f382610cce053407d80f90b8a00d404d45c580d2023c2e285d30dee1afc36f82548d7f027435f86710e51179e363823d0d591a0611e86910d12050c36386810bce17842f286270d6a1cac04a86ad0d1a09842f1824f0cc21d642e645e38d2209842f185e10c4e1ad439586548d031a242f085e50d26085434087548bcf042436086270d6a1cac0a185fb0bce17a4367824e8bd31a442f381090d82189c35a872b028617ec39a85e903221bec0cd82bb03521a822f4c6c10bd202542dc82610c2a190412f45e78d22189c35a872b0e2d16e607e85b88bd317a42f3864f0bc6179431386b50e56050c2fd86bd03ee097c31d865d01e2042435d86db012a1b3c37d819b049e0aec381809f04a91b3e344875f0d9d) (ReplayFast.packedGroup 4 0x5a4121826d015609540c9871301fa00b42dc87410c1a063c12f872f0e7617dc30385d90e62087c34285ea8e271a2434882570e261d4438b86b106fa041c0b48627028617ec35a872b012a1a1c0ad824304da02ac12a86cd0b7a064c37f86e50d061914384806b0c62006c3ae81050aa6016439f86cb0b7e127c13086370cce1c643a482450be216742c986e70b8618042eb861f0e86188433d867904be087c0de85dd0bda180a310c6890c4213e4130825704aa118438986f30cb211e4339871d044e10742bf86130dc5170e344809504c2189c35a872b028617ec2df873f00b21d44083870900d6006c31887170c8a056c0b4824304da1bfc31b85c30d461d3438e86d28b87170c32446378d221a241308637025604a436e85c70e321d24364867302f2185c3a686a30e2a16ec007800d0bfa09bc06386188e2f1a443848627012a1ad439587170c5e1bd4130875b0b991bd634886270d6a1cac3a881090e2e1b040a180950bf603f437a819b03260954055824304d91c2634487510d82189c0a180950d6a17ec395824f02c61c2412a80ab04da090c13146318d121a4431386b50e56058c04a86310e2d1d463a8824504c51d46344875101fa050c31380950d0e18d439f85fb0d961ad439586ad0e8a1a3c127806b005a16e404880a304ae)) (q (ReplayFast.packedGroup 2 0x1d4408481050d821cfc2fd86cb0c661a4413687230156047c12b82550c0218340c980830e5d1a4612182628c6718cc08f824304d91c2631380950e121c8c136824304c51c26384801b04c61a4435c86288d231a2434887510212095c384806b0c62006c36086270286025434385fb0d961ad439587170c8a) (ReplayFast.packedGroup 1 0x384869304a61a24134469384b2093413147098492098a344c68904d6091413146898d12098c38486930c4e050c04a820f041a098407e868b0d8e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20000000200000000102001000000000000010000000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000200000000102001000000000000010000000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x20000000200000000102001000000000000010000000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 112, 168, 181, 188, 225, 257] 0x20000000200000000102001000000000000010000000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2644b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x113e2026a)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x144858)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc758723e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x130e5a27a)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12f82e)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x160eba296)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12163b272)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xeedd63aa)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x152e9e28e)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd5da4346)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13b66f4dc)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10960b264)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x14f86e)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1b627c4d893) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13783e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14c691520)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xced96242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x136e6627e)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x102dfe3fa)) (leaf 0x1de3446784f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x165ec4298)) (leaf 0x640a813024043084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xbfd782ee)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x128e4a276)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x12d8aa)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15a6ad292)) (leaf 0x1f63ac6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x141e7c284)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xa21342580d) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x1776e72a2)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 44 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 51 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13683c)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1288a0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14968b514)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xcad8e240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133e604be)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14c868)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xbbd702de)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xea15422815) (leaf 0x125643274)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12c828)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x156ea6290)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13e675282)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x133836)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1726dd2a0)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 55 4 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb2d5e2ba)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xeb5cf252)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xd259d338)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x140850)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x105e04262)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x1696cb29a)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xc357f2fc)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12ce52278)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfadee25c)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x15deb4294)) (leaf 0x2023f478881)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x144e82286)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x110e1a268)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1538f6)) (leaf 0xea1cc32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 49 5 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 42 4 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x114e2226a)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xe3dc037e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x148689510)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x120810)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x132e5e27c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfedf63ea)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x161ebc296)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xb8d6a236)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12363f272)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf0dda256)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1418d2)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x10a60d264)) (leaf 0x1c234467851)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x16fed829e)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 43 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11b62f26e)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xe95cb252)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14d693524)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0xd0d9a244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x137e6827e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x103e003fe)) (leaf 0x1de33c4784f)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1686c929a)) (leaf 0x12620c09803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x11e80c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13c848)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf8dea25a)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14a8e4)) (leaf 0x2023f47d8bd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12689c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x142e7e284)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1348b8)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x179eec2a4)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 30 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722644a889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11762744c)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe6dc6250)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14b68f28a)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x121892)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x134e624c2)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x164ec2298)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xbdd742e6)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x126e46274)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf4de2258)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1498e2)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1428d4)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x10ce12422)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1518f2)) (leaf 0x1622b41882d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 44 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb4d62234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xed5d3254)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x150e9a28c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd45a1246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13a66d4d8)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x107607262)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x16b6cf29c)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11f80e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xfbdf03de)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15eeb6294)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12781e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x145e84286)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x111e1c268)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x154878)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 53 4 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 42 6 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ae27c4c897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11462126a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x147e88288)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc7d8830e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13e84c)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xfe5f525e)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x1616bb296)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xb7d68236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x12263d272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12b8a6)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x153ea028e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x124818)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x13be704de)) (leaf 0x1de39c638a7))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x109e0c264)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x16eed629e)) (leaf 0x7a0ec0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 3 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 4 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11a62d26e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x129822)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14ce92522)) (leaf 0x2023c4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x122814)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13766727e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1035ff3fc)) (leaf 0x1de33c6384f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14d86a)) (leaf 0x7f0fc1f03c0700c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x129e4c276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf7de825a)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x15b6af292)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14267d284)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x13625449883) (leaf 0x152874)) (leaf 0xde19c27847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 48 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1b22644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x116e2626c)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xe65c5250)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x149e8c516)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0xcbd9031e)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1346614c0)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1646c1298)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xbcd722e2)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x125e44274)) (leaf 0x1f63746d89b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf3de0258)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x157ea8290)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12589a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13f677282)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x10c611266)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1736df2a0)) (leaf 0x7a0ec1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 29 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 4 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11a804)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12a8a4)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x14fe9828c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x123816)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x139e6c280)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc4581300)) (leaf 0x1111a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12de54278)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xfb5ef3dc)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x15e6b5294)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xe05b9370)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x145683286)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11161b268)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 49 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 42 5 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x11562326a)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe45c1380)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x148e8a512)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13365f4bc)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xff5f73ec)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x1626bd296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb9d6c236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x13a8c4)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf1ddc256)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x155ea4290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xd8daa248)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13de74282)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x10ae0e264)) (leaf 0x1e234467851)) (.fork (.fork (leaf 0x11218f) (leaf 0x150870)) (leaf 0xda19416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x13e26c4b88f) (leaf 0x63e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11c63126e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xea5cd252)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1468dc)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x168eca29a)) (leaf 0x18620c21803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc2d7e23c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12be50278)) (leaf 0x3b83f0700dd1a83304e05c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12e82c)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x15d6b3294)) (leaf 0x2023f46e8bd)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x143856)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x110619268)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x17aeee2a4)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 49 4 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1b22844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11862926c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe75c7250)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x14be9051e)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcdd94242)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13f8ce)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1025fd3f8)) (leaf 0x1de344678c7)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1656c3298)) (leaf 0x610a212422843084))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x11d88a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13b8c6)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xf5de4258)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x159eac292)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14167b284)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x10d613424)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x16228448889) (leaf 0x176ee62a2)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 44 4 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 51 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xb5d64234)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x139842)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee5d5254)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1478de)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd55a3246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13ae6e4da)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1328b4)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x11218d) (leaf 0x16c6d129c)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc658523e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12fe5827a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xfcdf225c)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14b8e6)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe25bd24e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x146685286)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1358ba)) (leaf 0x1ba3646a855)) (.fork (.fork (leaf 0x114195) (leaf 0x180efa2a8)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 42 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨⟨(bitC h 9 1 3 (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e27c4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x113e2043e)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe35bf24e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1448d8)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc758730c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13165b27a)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12f8ae)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x160eba572)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x11b806)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xba15429845) (leaf 0x121e3c272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12b826)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x15369f28e)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd65a5348)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13be70280)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10960b414)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14f8ee)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 50 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1378be)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe7dc838e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14ce9228a)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x136e664ca)) (leaf 0x1ea39462865))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1035ff260)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x165ec4586)) (leaf 0x3f07c0f01c030040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc05792f0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12964b276)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xf75e725a)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x15aeae292)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xdcdb2362)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x141e7c4f6)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x10e615266)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x1776e75cc)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 51 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da394668c5)) (.fork (leaf 0x13225c4a889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1368bc)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xe5dc4250)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x149e8c288)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xcb58f240)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13466127c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14c8e8)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xbc5712e0)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x125643484)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12c8a8)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1576a7290)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12581a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13ee76282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1338b6)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x16224447889) (leaf 0x172ede2a0)) (leaf 0x620bc1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xb355f2bc)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11de34270)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12a824)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14f69752c)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xd2d9e33a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1408d0)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x105e04406)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1696cb594)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc3d802fe)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d653278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfb5ef25c)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x15deb4566)) (leaf 0x2023f460881)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe05b924c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x144e82502)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x110e1a432)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x17d6f32a6)) (leaf 0xee1cc33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 45 4 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 5 5 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 49 5 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 42 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x114e22442)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x148e8a288)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x120890)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13365f27c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xff5f725e)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x161ebc576)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xb956b236)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13a844)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf15db256)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1488e0)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd85a9248)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13d673282)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x10a60d418)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x11018f) (leaf 0x1706d929e)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xb155b2b4)) (.fork (leaf 0x14227c4d897) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11be3026e)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xe9dcc252)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x14685c)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xd159b244)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x137e684ce)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x1686c9590)) (leaf 0x14620c11803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11e88c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13c8c8)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15ceb2294)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x142e7e4fa)) (leaf 0x1f63bc768eb))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x10fe18268)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x17a6ed2a4)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 30 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 52 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 49 3 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c668cb)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe6dc638a)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x14be9028a)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcd593242)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13f84e)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x13224444809) (leaf 0x164ec2582)) (leaf 0x2102202402803004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11d80a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b846)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xf55e3258)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1596ab292)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x140e7a284)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x10d613266)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1766e55c8)) (leaf 0xf61cc1d833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 48 3 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(prev h 56 5 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb5563234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xeddd4254)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x14785e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xd4da2246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13ae6e280)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x132834)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x16bed029c)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11f88e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12f65727a)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xfc5f13e0)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x15eeb656a)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x12789e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x145e84506)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x111e1c436)) (leaf 0x1ba3646a895)) (.fork (.fork (leaf 0x111195) (leaf 0x1548f8)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 49 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 42 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨⟨(bitC h 9 1 2 (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x184f02602))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x114621440)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xe3dc024e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x148689288)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc8589310)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfedf625e)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1616bb574)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xb8569236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x122e3e272)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x124898)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x141852)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x109e0c416)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x16f6d729e)) (leaf 0x7e0ec0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11ae2e26e)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1298a2)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x14d69328a)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x122894)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1376674cc)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x103e00260)) (leaf 0x19e31c4784f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x167ec829a)) (leaf 0x11620c05803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xc157b2f4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a64d276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf85e925a)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14a864)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14267d4f8)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x134838)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x16625449883) (leaf 0x1528f4)) (leaf 0xa213c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 30 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 44 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 4 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1422644a889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11762726c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe65c5388)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x14585a)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x121812)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe619431843) (leaf 0x134e6227c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1646c1580)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xbd5732e4)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x126645274)) (leaf 0x1f637c6d89b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf45e1258)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149862)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x142854)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x10ce12266)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x14224446889) (leaf 0x173ee02a0)) (leaf 0x7e0ec1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 4 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 3 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb4561234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11ee36270)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xecdd2254)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15069928c)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x123896)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13a66d280)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x106e06262)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14e8ec)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc4d82302)) (leaf 0x1161a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13d84a)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xfbdf025c)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x15e6b5568)) (leaf 0x2023c460881)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe0dba24c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x145683504)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11161b434)) (leaf 0x1aa34c4a855)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x17e6f52a6)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 42 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x115623444)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x128820)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14968b288)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xca58d240)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x133e6027c)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1626bd578)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xba56d236)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x124e42274)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xf25dd256)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1566a5290)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13de744e6)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x10ae0e41a)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1508f0)) (leaf 0x15a29416825))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb255d2b8)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x138840)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xeadce252)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14ee9628c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xd1d9c336)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1386694d0)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x105603262)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592)) (leaf 0x12222408809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc357f23c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12c651278)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12e8ac)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x15d6b3564)) (leaf 0x2023fc78881)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x144681286)) (leaf 0x1f63bc758ab))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110619430)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x153876)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 4 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 49 4 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 42 3 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe75c738c)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14c69128a)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xce595242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13666527e)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x102dfe260)) (leaf 0x1a233c6384f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1656c3584)) (leaf 0x2402803004003004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xbf57723a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x128649276)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x12d82a)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x159eac556)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdc5b1360)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14167b4f4)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10de14266)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x176ee65ca)) (leaf 0xba15426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 51 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 48 4 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xb6565234)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x15269d28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xd5da4246)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13b66f280)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x108e0a264)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x16ced229c)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc6d8623e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13065927a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xfcdf23e2)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1606b9296)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe2dbe24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x146685508)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x11361f26a)) (leaf 0x1ea3646a8c5)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x1816fb2a8)) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 46 3 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 3 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2a6f6c63f1bd937be331865d0f49377e6ef861b1bdb190c6a34deb83b235026f4c37109c9379e05e80bf1a8937963a0872f06a5378e2f185e71a8537862d887909bbf1e4c30b8d150c3537761b284ca9bb71e0413a80650131376611d82391a81375e60e8c2c9b1f363c5244dd59b1e291a6e9cd8f148937466c78a429b9f363c5204d839b0625726e6cd8312b5372e6c189589b93360c4ab4dc79b0625526bacd75129d37166ba894c9b8735d44a54dc19aea25226dfcd75128d359e6b389309b7b359c4974dbb9ace24b26dccd67125536de6b389289b6b35cc4674db39ae623326d8cd73119536be6b988c89b5b35fc4564d799af222726d5cd79113535ee6bd888e9adf35ec4464d8590fe36146b788709b5336144364da78efe151a6d2c77f08e5368e3bd83f89b431dfc1e44d9f8ef60eea6cec77901c5366e3be80669b3319943ca4d97836a14bc3cb4d958892112c3d24d938f2e149436986aa9b2302cc3c14d8f947a353c51f4d8d926611a449a4d8b89da13bc27884f31a8e36262eb85db0f4935ae09887869acb018402f4c538f1e07bc62981f69acf24946a689269aeb250c4a28d7181d61e1a6b6c9330f9e24d26b4c95f12c235de08687869b0725446aa89529afb23e405288fa9b0f361c48588f911f635f46c38d811ae6242c6c188bf119e23846c3890d11d223ca6bec8d30f9223526c1c8fb11f222d43e088b69b0f361c6c18d7311a236044618d7d116635e44518d771ad235b46b88d751ace35946158c29106535966b288409acf359c4274d759aea21626b8cd7110cd35b66b688769ad335a44434d779aee22526c1cd731b0235fc6bc8d7b11ca239c46988d5119e22fc46088b5116e22bc44e888f1b0635bc6b5886f10e221ac42f8cbf10b9360e43f887910f602b46c14d8791d223da6c2cd8510b6352442e4d859ad6217a6c1c42d0f0535ce4628d53118d36066bf8d7d116135fe6bf8d811ae635bc6b58881110621ec437887110d6217c65e885c9b0335ec4484d7f9af2227a6becd7d1af635dc4494d7d9af222826bdc8891aa2222a6bcc8971a9622626bbcd691ae622126b4cd6d1ad221d26b6cd711ada21926b8cd751ae2215a6bacd751aee30a461388309aef359441f4d759ace21326b9cd691ade21ca6b4cd6d1ad2218a6b6cd711ada21526b8cd711ae6309c612882e9ae7359441e4d719ace212a6b7cd691ad621826b4cd6d1ad2214a6b6cd6d1ade3094611882c9adf359441d4d6d9ace21226b5cd6910a235ac6b68c21183e20a26b6cd65106d35ae6b388449ad335a46b58c23184220aa6b5cd65107135a64238d678efa210a6b2c7791069358e00487fb0015358600487f90015357e00487f70015357600487f50015356e00487ef0015356600487dd0015355e00287b5000d355600287b3000d354e00287b1000d354600287af000d353e00087ad0005353600087ab0005352e00087a90005352600087a70005351e3bf877b0f4135163be87790f3d350e3bd877f0f3935063bc877d0f3534fe0058777001134f60058775001134ee0058773001134e60058771001134de005876f001134d63b6800a9a671dac0054d318ed2002a697c767001534b63aa800a9a571d4c0054d298e4a002a693c72300153496343800a9a471a140054d218d06002a68fc681001534762af80069a3715740034d198ab6001a68bc559000d34562ab80069a2715540034d118aa6001a687c551000d34362a780069a1715340034d098a2e000a683c51500053416289800a9a0712240034d01890e001a67fc485000d33f6241800699f712040034cf988fe001a67bc47d000d33d623d800699e711e40034cf188aa000a677c453000533b620e800699d7106c0034ce98832001a673c417000d339620a800699c7104c0034ce187da000a66fc3eb000533761f4800299b70f9c0014cd987ca000a66bc3e1000d33561ef800699a70f740034cd187b6001a667c3d9000d33361eb800699970f540034cc987a6001a663c3d1000d33161e7800699870eb40014cc18756000a65fc3a9000532f61d380029977001c1d280049973001c1d18004996f001c1d08004996b001c1cf80049967001c1ce80049963001c1cd8004995f000c1cc8000995b000c1cb80009957000c1ca80009953000c1c98000994f000c1c88000994b000c1c78000994700241c6800a99430e240044c9f870a002264ec3770011326e1ba800899330dcc0044c97866a002264ac3330011324e198800899230a1c0044c8f850a0022646c1cf0009322e0e680049913072c0024c8783920012642c1c70009320e0e28004990306740004c7f8336000263ec199000131ee0cb800098f306540004c7781f2001263ac0f7000931ce07a800498e303cc0024c6f81e20012636c0ef000931ae076800498d303640004c6781ae0002632c0750009318e039800498c301c40024c5f80de001262ec06d0009316e035800498b301740004c5780b2001262ac0570009314e02a800498a3014c0024c4f80a20012626c04f0009312e02680049893009c0004c47804a0002622c0230001310e0028021000d3106002801f000d30fe002801d000d30f6002801b000d30ee0028019000d30e60028017000d30de0008015000530d60008013000530ce0008011000530c6000800f000530be000800d0005) (ReplayFast.packedGroup 6 0x35e66bc88f91e5e1e0447488ed1dfa234c03e88d49e7f2c0473b8b029e7b047c3c24f3b83ba077c6a04f39896e37b279bc2951a813cd605a87829df73bec43e4d799af2240a799ce2917d93cc67148bea9e5f35e44824eed9dda22a2772cee511713cb63c985290cd6185a795c5930f1d3ca6558822315653c9e4f384f513d13c963c484ef08c2134a791cb010c8a2c0a790c6730f053c7e2cc85970e221e1401b87809e3b288c7808a209e372ac42df8ab29e33137c3c54f178f0202643e180969e2b1e3c0fb87b703e53a8e75183c70f053b766fb8edd1a8d3c4e09c87869e23190431e87a49e1f0fdc786c78101421edc04e4f0b8f2e06c41b082ba9e130c8c07f82f69e0f15cc782c3b50b213c0e24684911a853c067808f0303221e1a781c50d0f053c063c6818d0f1614443c14eff8f1a05dc7324d858f1a05dc0b58d7d82b2055c6a04d738f1e333466a858e9b0309a432287929aff085c3c84d878f2e0a4417f82ba9b6735241d74db58f1e159c38285989acf1e24269880b099d35d63c5846f09de138a6c1c5eb0bd2350a6b6cab1045a2aca77ccef91ada360c6ba8dbd1282359c6da8db31b0e35fc6c08d731242243c49188d311d235f4469890f114a02143c04d7d915a23046be88d511a6244448788b5116e028c21587829afb233c45e88cd11c623cc6be89069b6736cc46e88e911e136d64748db511e624246c389229adb35a44b54ef992fe25f477c896d1ada25ba77ccdbd127a37146e68d7b9ad225a26decdbd1af635e44848ef91b6a23d26bdc91f1af2240c47c88fb123a24443e5890e9af33be447488f09dfb36c446c4ef99b6236cc46f4db19b623be477e8d791af63bec6c24efd9dda22aa77ccee511753bee77d8ef90f0621e41e3887a9df71e443c3887b009621e277cc8791d4621ea77bca2f1ab228c277aca691aae29aa779c79514ee160c53c4eb78f2a2cf433a8b3a9de33bc475b8797176e1c4c5da4ef18f1e3bc475b8797176a1c545db4ef18f0a2ed418b8bb69d6f2ed47468bb69c5338a45f38eab17c938a63cb8e2917ce3adc5f24e299c521e626d6cc0d1ac2303a777cc151ac6305a6dacdb311c636d47728d81117d36ce6d98eef1dda36b2777cee511793bb64528789114e381c3c04d6992be35a43c6849312c13bae7758a5d0386296a775c79114b6151452e4ee988ce132a773c0e7027a04e2772c8b51c1a22da771caab157e2b045588ab3154a1fac54d4c6d8f0e04c463681349dc3351c6a98d449dbf1e5c6888d0b0d493b7629185989db71e3c2c98599076e342c6a34ed99d6e1ca41aa4ed789e213bc6fb4ecd8f2216ac2da83c31d9a351c2e187a49dab1e442da85af1a220f0c6a34ecd8b823b32769c7190e021bfa768c4d10f113b3e23384d09d9b171c6a34ecb8e0e1bfa764c67f0a953b1e2b387050dfd3b1611a85bf0f1d3b0e2bc87949d832e441758b929d7f1e5c35588150d593af63c18ce519da10e275dc4c90f113ae611b82311a893ade1b18eab0f2d3ad61a887989d671a443498d429d63128c3c24d779aee123c3c64eaf8bda1e52755c73f0f11322e3c781f718a61e5c16182bb19163aaa756c03301353aae63a8d449d530bec18187a29d4f150c31c4ea58aee15f46a14ea380921e1a750c797051a0af469ac2e105c63512690cd211a0a34d43d24e9f80fe02046a04e9d854e0a946a04e9b85fa0c143d14e998baa177c6a34e978f26186c40a861c9d2b185c3c94e938d4e1e5a748cb910dae2e4a747c795100e196a746c3130e1a1e3a70cc0df1c313a2e3c681891d1303f46fe4e87867e0cec7084e8585b21f441694e8395ae17f456c4e81896a12c43d24e7f896612e43d24e7d98da351273dc56b1a8538a65f28be71c521cc43c94e7989f213dc3d24e778ca219346a34e7580561e02739c6990d2e350a738c99b136139be3ff843e9cdb18e440186329cd702dc3c14e698c3e1e4a66ec40b19ba37ea71ec28b1c79399e31c88050c6d342629f8d090c6d39960b5878c9cc71e1c70f87d11bf1398670e85929cbf1e0c0c480b89cbb117422b4ce399c6339c21d4e5b979a35745e74e5985220d5272bc5650cb5395605c87829ca7351c291861e9ca319cc6fd4e4f95aa2ba2726cb491ab62d2a721cbf51c85392e3c18189016539263f683529c8f13a43c54e459c4a3002721ce2517fd38c671887929c831b4436787a49c7f15bc2c84e3d86c20d5271dc78b02b638ec3c44e39836e38e271dc4ef09d138e6296879699f71e142518cfb0941388e71187849c6f1e4419182169c6b14ec31b4e338e8a1e92718c25b0fc60972717cceb1c2d38b63c383231bf138ae5c882e5172538a65f2836b17cd389e3c785911036163a712cbf91abe2fea711ccf319ea127a710c78f0b761c3c2c94e1f82761e1a70ec5b90b761e9270dcced1a8d386615f87e30581385e68a8d469c2b1e442d6881b0b55384e0b6878c9bbf377c3c94e1182d21e32707cd5f06f13836208878a9c1714742c84d9b8f1610446cd4e0983ae074c6a04e0780ca0fdc3c94e058f2e0aec1618c7505c235126f5c1db1bd5343e3178d0f0c69380e25584b11bd938066a6845b091a115a6ffc5410c5d37f60b987db02d937ee31b88190c6937e609a87869bef16f42db8d469beb1e341bf8157022205a26f9c78f076e16f42ca4df18e9e)) (q (ReplayFast.packedGroup 6 0x41865838b1aa0bf2b7457b505d95ba2bc2804cab715993bce7798aa0a0232a2c5504ef595162a9a77bcef71de937464f68a009b9f27b45035007a00e275a6e5c9c113ad403e4e089dc9b6f36dc4d84d699ad2263280ac973131940666b48986a03f25cc4c35021a03a2e5c8108b7ea03b3adc8108b829d6f3adc80e901f16bd3ade75b8b6ea03b406c776901d1665406e80b901b1639405e80b90191611405e809901715e5404e809901515bd404e78e9013159d3c767758f1d15713bae7798eeb15453bce779900f1b96373c5294ef39de62a32807d00f1ba2404450c500fa01a403c501500da01640344f7500ba00e402c4ec5007a00e40244e150079b6e401c4d94db79b7e36dc4ce4dbf9ad236fc4c44d659a9630d46ec8d649ad3371c6b489749dc308dc2e285cf04623b8282dc7210a6941663a88532a0af1d4423a4f338ea20fea6d6c7650a9140163b283ca9dcb0cbc0724dc59b8a23fc7729005122d371e6e28dc71b5a2402801d0031e6540ae801902aa04f409c8155055971e2e8a829cb8d174541465c78ba0a09f2e345d0504d96ca2dea825cb6516f141265938d6ea08f2bfc58a504595fa2c52821caff1625410657e8b12a07f2b54575503d955a2b0a81dcaaf158540e65578ac4a06f36e454b4d8f941a363a81aca0f1b1d40ce4f189f89b7b27944fd4dbb9372273277ccef9135136c677c89a69b8b37146d888da9b8b235c477502d980640b26e6cc03181140c681889909af740c44c74ef9a0623be44c94dc99b9225da818d0311af637346e28dbb1b7a24fa818cdc912f540be6e48978a05b30146eb4e4597ee3912799cbe31e6540ae5f08f329e632f7c798502997ba3cc2801cbb32005409e5d890029df72ebc77d5025975a3bea6d4cbab1b51408e5d48da8a0432dac75bd01f16b535be59c8d6e9b572cdc6d54e4d966a393475b8b429c9b39345a8501fa03a407c5978eb7167d407e7268b4ca03b2c6480dcb0520332bbc80bcadb202b2b2c809cab51e3b2a7c775cef3151136e652c8db89b83295c6e04dc394aa370a77aca511b953bce6e78ef31dea293c7758a5e9deb3bd45364ef39de629ea6c7ca1f1b1d375650e8dd49ba7286c6e94ef7942e37426e7d0111b9e3bdc50a8f1d14493bde77b8a32a02327fc807c9eb201b2754805c9bf201326bc803c9991b6f26146dfcd6912e1371e48a8ee49ad340146b48dc71b7e24dc4898db69ad335a44b1500591fa36b646b88ea9b5f21ac6d74eef90d236ba6ebcdd71dde36b46094eef9dde306a6ebcdd7200a36b460850059dde3062801d00317963bc45df50039cb62f5a77dcefb17923bc45de4efb9cb62f526d4cda9178e3bc45dd4da99cb62f4a6b7cd6f1d6e2d1a6b7ce4d16a936ae6d58eb7168936ae7268b529ddb3bb475b8b409ddb39345a74db99b723bb47758a669ddb3bd453a4db99de62a0a6e0cdc11b723bac5324db99dea29ca6e0cef31501370e6e18dc11dd6298a6e0cef514e1370e7798a7e9b97372c6e18eeb14c1370e77a8a6e9b973bcc53e4d8f9b1e372c78e8a2c9b973bdc51d4dd59baa372c78e8a2a9b973bdc51c4dd39ba6372c78e8a289b973bdc51b4dd19ba2372c78e8a269b973bdc51a4dc99b92372c6dd893b1b8537266b489669dcb3b946e48dc11b7224e2772cd6912c936be6d78ee51dda36ac6b78da91df5400623587889fff2cb45958fff165609dc5964fff9b321e4a7fec67d0f060a0c33d87909ff7353414780dd01b539663cc83611cb139766a68e5c9c331e5c1718e189ff3353c0d3828d033d3fde6a6810701d2036a7fac7010e2e1bfa7f9c78318aa313405c4ff18f1a39943eb816e9fdf1e24269880109a13fb63cc83550fb60d3a671cce30f053fae1a987989fd30d2c3cc4fe786aa1e627f2c4e70f153f8e271878a9fc3133c3c44fdf899a1e227eec4d30f113f6e272878a9fb313843c54fd789521e127eac2570f253f4e6a785189fa335743934fcf8d521e5a6afcd5f0ead3f366ab85609f9716ac3c84d619ac20e1a7e4c09d0f013f1e6a9841e9f8b18743c94fc38c321e4a6d2cd711b493f066a7819e9f7f35441f14fbd8b321e3a7ddc5970f1d3ee62da87909f6f16cc3c84fb58b5e1e427d9c2bb0f2d3ec66a680da9f5f09543c94fad84b21e4a7d5c25b0f253ea612f87929f4f09743c94fa59aaa122a7d1c0970f013e8605087809f3f02643c04f9d81361e027cdc09f0f013e660f7878e9f2f35240144f95826e1e1a7c9c1ed0f1d3e4632d87949f1f355c0e84f8d85861e5a7c5c2bf0f2d3e2615e87969f0f0b043cb4f859aba0cda7c1c1330f0d3e0609287849eff04843c24f7d9aa2016a7bdc1230f093de66a684569ab335640c94f77842a1e427bac1f70f1d3dce0fa878e9ee307c43c74f6f8d561e5a7b6c6ad0f2d3dae25287849ed3127c3c24f67894e1e127b2c4a10f093d8e35787969ec316443c74f5f8b2a1e3a7aec2130f213d6e26587889eb31a943cb4f5781621e0a7aac0af0f053d4e1a687989ea305bc3c64f4f82e21e326fecdfd0f193d3621d87829e97352c1f74f49886e1e0a7a3c43d0f053d1621c87829e8713fc3c64d639ac60e2a7a0c2e705da1e8a77ec7970e223aac7494d79807200dc3c783b90f0936ee6dd8d791232246c488890f11d21e04062878311f223fc4768efd11a62354797c4250f29) (ReplayFast.packedGroup 6 0x13043c451c589e2100c7f14ef98ace1bfa8e1c42520d944be2908e929b6344346d8912f130236348e18ef8a25f35ec77c4d8da2a625b2899cb57212a2d62886c933221a24cc49a91331b1a1e22899c0e10f0944363cb9001126943be87787869ddf3bbc3c0512da25a1e4c88691330f1d3ffe3c08fff225e1e3a8e1cdc92061470621084091e95344e3c783b51e0e344c79551bf863e0bda8dec781010205dc0168f9ea3771d743ca51b982fa34c47ad51b7849209147cf51b59a1a346431b51b3807a39d47cb51b19a2a342c31b51af953a2a928d6c6e90dce351a8d5c26f04f21e8a745c78d00f63a2a8d4c911018a243a8d3c043008a1e0c33b8790997f1e5c3c785251f7a346c7ac4cd999b232fc6a151a58f06468e21084231a8544963c991250f1d468668c8d0d0c61467e6a18e7308e238028cec091011a3f52866d0cd0f15466e3a4874f1fcd4666128824d1f91465e3c28d431e06116c6675195805a3e5a669ccc919a63d12864d0c90f1d464e8398f90a323116c7b2518f997e32f47a44cc79e9a331c7a450d39a22434a849c7970f1e351c84985251a363ef2868c78b080643428c6ce7500763e5a8c5c32105ed368e3c484ef1b4546263c484ef08ca3b428c3c713230b3a343cb5183835246060df8fc0a2ff1c143cb517d991a09b46a2517b888a110c3d250fd8f1e37dc87e8d46a2471e3c6fb9122a24344847de4ce5844a3512883c62f220e18e46728d46a2f31d248bbc40f0c5d45d62e58fb4a2e72e2c82a90ed22e338ac5ce516f970a2e628b6c99502a6265a8b5c12d213945a618691629c1f43ac1b38e0ea2cf1e2427883f51fc145963c4850309da3fba8b1c3691ac145868758e84a2bf35e488f8fe18f123f7c4048fe09b8b23a46e2515d856e0b5a8adcd290f4936be6bc8f9e9a6305dc69887889ddf3bbc6bc8daea2b32aec5478aa4a2af26542578996a2ab2e443748b92989f3f246278f9ea2a726540a28996a2a31e146a2908100624272879d0f30f21453e6f68e6d1bf614f42028d46a29b0b4c3f282d6a1870edc86190d8a2971e1423084af1ecd452632184050c69451e4de89c4a28b16f486c51438312384a893cf03224d33de7ed8cf71e3145063c484610a063b4274ace6919d63a5289fc32b0f0d44f63c88fb5102e378289dc3c31f6944e622d8d42a26f1e340bb80fd1c2544763c484ef223944d65be8e2b209e2e245ce90eca267292c71c8a4ca26334d416a512f965641dc596512d9496365c52650eb85be43aa895c5290d6144a60bd81750f45449e22c8f78a22713b488951258a463ef468c8e68a247351c76e852322431ff47dd50a18f1613bc8504d3188ce1e12767c1770f0a05f476787889a0b341469887a4a23f381c7cf511d8f1205f40bb8ed108c21e1288dc911121e032c0688d4499fb33f47685115a22a1e0a88cc18b064e358a88bceb31d8d44560c48f54a22713cc3d2511195f22c3a887cb0f1645443652590a71499442e3c6818902163842884c1c11f81436e6668cc51e8943e63c290f90f0a436c3c64d2f9a5e1e92883c7910a7618e468c8fb8a1ff43fc882cded0c69440e3c88df71a8e440629d8fb8a1ff201420390caa1fb14947af4ccf9eca333c7b350fb8e021c243d250f990123ac287bcb7521eb2e245ce50f38a861c747dc50f19b023512877cbc106562f0a876d027204a39148148dcd1c8640b2745ce8b0f1943ae16e87a2a1d3332c66a8f449d1705dc74550e78a7e147c3488fd2a1cb13c46a350e38e323f42870c18b0f45437e3c2870b08ce147c7818f6aa1bb12dc7b450db9ed23dac0be8d771bf943663c783b70e16435e79588111ebd43561f98f4aa1a7347431b4e1b8f06103c31a8d0f1c363d32868c4f11fb536d63c78df71a8e14946da50cf87ea1882866c4f1080e3f6a865cded1a8e14ec31c50c98a4a174c7af50c79d2633f47b150c58f1a38443ea8f50a187335c75850c1876636ca85fcd0319f23f9285ec78508c23fbc277878aa1771e3c3828e538a5233467b08cd11f79377e3c98ddf1bda0fd472950b986023c2285bc7930a521cf474a50b588163d2a859c31905ed42be85782f906b21e8a858c78d02ea06146fe50af8f2e14a42338efca15b351c68d8d131eb13aae3a08eab0f2533a67ad8ce91da142ae2e685c90f4942a63cb908921254236846878a9e5b1e4c39e8f2ca14f365c0d98792a14b0aa415c8fe6a147334c7b450a188de3f9284fc781006203447ce509d8f0a3dfc3e68f80a137035406987a2a133146c29b8fd2a12f0ed46d950958d360a8c3cc4f719ee21f847b950718f2614a483850938f2e3d8c7b6852508ca351a68bcf6d1a2e3a4a848c65f0cce39026d1c4651fbd421e3c990871b45423e28f8fd29dbb3b743c7508d880613c4845ce47101a3f6a628cc5118aa3e6a844c6d30daa351a843c0650f013cde1498f3698cf06947e04e3d9c7a1e62634cc6918ce3fa2842c1a91f81420e150829f1a81420609e81411a8941fe3c781b120fb0c447cc507b86c20d5a755ceab06d61e5a83cc02f021e3e5a83bc27b0cd61e4a83ac53f1fa541ce839866504ee1e4a839c6690f1d365e6cb852b0f1d41c63c986611d2941be2ea82230f1d41b63c08fa10f7e3e72835c781019641a60318fc8a0cf2e546d4506596da2e1a831cb6d17013bb65ae8b311dd9))) (q (q (ReplayFast.packedGroup 6 0x4aae4b790150f0a267c4d091531302407a6c1c51d1b063f4a954cf011fb541366f68d470a7a18e26e1cb991df5357e39a8d5e9b7b36f44e889de9c733d6c1b08fec9a573a4c6958f6ea15f2ac45598f290bba1e3a8c8ccd519963d1a8cad1950f0a35247cb8d431af2464264fcc9f215d42f685e8788a4fb49f43cb5049a09238e26b7cd6f1c71412e6b7904a9ba7374c6e14d7b9af6268a818d031134938e671c904c9b7338e45bb4e4d9c9a2c1c590501b9dda44b4777910d203537066e0912d1b722a62953cdc1152947966e08a929c9b39348f24dab964a36aa952c74f0f1546968d281830f0146963c285070f11485690a878d0106384c0c491a4a15b1e243cb878508ce1c546748f671da2335c67f90aca4ff30dc93f52a38f0202fc9118f9aa16b17841f990b49a6305dc0be8d311ecd47168e2878aa54305dc0be8d311ec94a7e1469182a53b06943c781ab035245fc7de50e78ada439a83cc1db20f13c1e783878e9e3f3c7c3c74d65985e35928c0c1dd2301467e657919ea45f0a7c917529b8be642d2913c5c51d72173c8b94ec197222e4c7609226a45748ac3c65299897a0fc42008f4aa1af435c3c7516984e645a27b8cf710f1d4a5e853877b0a6140568179014a52b3c042858dfca0d341a43c051cba3961e2a7abc5810afe350a735c7831cd61f1c7ab5293861a0c2c3d152918f323a747a9528f9d3a3f02946c5290f1d3a3e7c88e8f1c26020c3c05181853a4602945cb231b554a2684a86951ea54a1e0849285808a3e5a941c3151ac14a063c0802f1f3549fe84191809ef3117c7bc527d9f123e348ff8e8d1ec949ee8cf8d42a4f33e6c3e28fa29eb70a5c14c8d40a4871e249218f5aa4ef1e242838467248646e2923c7850f2e491c8f884911d6549d69238796a4e71d3c3a48fed05161e628cfccab194e12ec8cf4f2f9e5e1e02938d049209549be5438a8ea4db495476287a2a4b7496c79187929d473a8c3c34f358f063cd43dd8e54a4d72c2c934d1e5163e3932933c6e1172549964ca8e7f132d498e4ca8155132d49863c180471c95497e7fe91a70ce6392a79cc995132e455c79c525d8c1a183c7494d019a02351a92dcb0104da2c0a92ccc41187e446c3c0510f95f2443c6d54ec595623b1455952579996351a92acab3156208a411992538f223c6c3c7525195621fac5594ec59d8a08ac3c85061a0c23bb273dc5711cf5493e0238786a43b1e1c085921ca2031e443389100a49b0e043c687630f29492e3c186771e913dee3c28f810f723dea755ceab0f11492608181051a81491e23387071d2549163b1878ca487203c75d5241a1d603240678d34a47f32246a2523d8f16274479389db13e1371e3c088e91b8d43de8128e3921ed48ee5ce90249dcf3b9c3c352398cee1e0a91bc2c71e2532161678c8505ad48d63c484ef1fc148ce3c58cc719ee386a918c5ef0be6350a917c239034a074c8c04f418182030c7a08de6a45b27dc4e889daa4573d3c3e28e10a453350474f8f96a44f0bc43d151e193ce47844f452258f0a05dc7bf51ffa3fe11a43c2522380ee01e46a05221961e2e745918b891b56487e71c8b74a43b0c8c6b5521ba14e48327d5c7df1f55486619082cea42f0c8416b52158852109c6a152138f2606bc90652119c1a18ba907d0730cc23eaa800c79720023d626cbc6710c5d429e8538d970f1d48363c98fa90f7e3eb26adcd5b0f49381e7038780a41746b46a88d44a41300d479e52078a823f4a902cd751a8d423e2b5908ea4071c148494ea78ce23a9a900d0730cc23f528ffc0e120021e5a797c07d1e5e1e0a8feca9b0f222aec55e8f1b150e40428fdcfbd19a247da8fcc78f0a521c147de90bb23ef34646a350b5884242d28e3d1c70f1547d67cf8c611f3942ce17c90b2a3e7030406187a2991b32346a251f18f0a119c3838f649d47012c7518790a3df041479e51ed8a8a070c3c84dc79b8a371c8d488f8a3d70f1484b50ed8f1e3e4c3f48f72a3bb1e1c073813d1f2945ce6aa8d46a393365c8e48fd2a0ab41548779172a0ab1e5c8778b8b20aa47748765135a1de44d28f4d0ef21d940767ff91331dde44b4886901c9d6f3ffc899910d1dde44b475b8b80a0933ffc8244eeda2663ffc7765067a1de419a811d0ef2045479e88691331ffe3bbc8968eb7170d39367ff8e4ca05f44348174ef7a25a3bda6e1d12d1b8537068968dc0a06f44b481b4d7ba21a35ea6e4d10d1b9135a6777910d1ad140c68869030a0273bbc896910d20262bc2775d10d225a3bbc7754ef39dde44348968ef2a00f44347779006a0174434777900a9e3b3bbc886912d1e3a2b3280cceef221a4062806ceef221a40345004db7a21a3bbc6db4dbfa21a3bbc6df4dc7a21a3bbc6e34dc5a21a3bbc6e24dbb9b6236ea813d0ef204d400e8779002a05743bc8154efba1de3bea812d0ef20494136899904ca09744cc8254dab9ffe36aa6b7cfff165235ba8f2d13316c138e68998b629b2f365c71c8792a3c7041c0848d40a3c313f427d8d469dc32ac47708ab29c0f381c3c451df880e18ca8eecb9d173e3a445be8b84a3b72e448d68b92a3b33bbc88689831b6d475e8398f90a3ab087410f87a2a3a70efc1d88db2a3a32a743c88abf1582473e7948aa5150a2a3a8e6cabb157a3ca45429010a3973f644078f18a393158c2b48d42a38f) (ReplayFast.packedGroup 6 0x37829d4d08d2142351a8b5c78501fa05748b54fb59d463ed29d3cd551ad94e9638293a38d124bea9d0cd5719dd3e0684e8f8123fe3a4a9cfc78d245637f40408d7ca73b36e45c44f7989763de29a0cab115664b5c9a0538792de1e143c3898322a64e1a79ec78502ee3cf29cdc78d1d3e3bfa8feccd31f7d494699d925123f94e66552938c9a23244406a890e9e7b1e1401a8f3c9a37346c6885397819a49029caca091ba94b7e5c892df17254e4e62b923ea723267c99b538f87e647029c6cabb26754e2e6aa8ceea71336548445387a03e39c29c2cd79006a3d828e0c4bd23814e0e10d8f8ea70311bc36a846526ff13bc7d25221a09e2be4910537d9ce2271a9bdce711b9542be5588ab3215e17643d24e43a0463cc67988e42a6274c4c8044dd19ba23bdc80892f520114de65588225156547368e6933aa44348848f44dd3940a374a8acd159267543d6827921f21ea47a2763c6891d8d4dde7638796a6eb2e448008b92a6e70c843c34f7988e23de29b8c04300f241e29b4c5290e0a4da29b7c4611fdd4db639d87370f493bce7798eeb20124dae7948a84a6a33cbc9a8536988ca1ac29b3d01120114d9628e9206a6c73d9466c9242a6c3135c7f0535f82f609f46b0535d897612f46a1535b8a4e1ac2999cea526653ba63c4873d1dd14d668ff8ccea6af2ac48558ab2a19719e48654e6d8a7a39b28efc64323bd4d56780922aa6a71e2439e846724854d463ca85790cee3e428acca9d0f221e3c5438f2922b1336e66d8d42a69f14843489074a69b148483a51cd953a1e445488aa523994d2e5b8934a9a2334446f0534b970a370a9a4c46f1a8d4d1e6a98d46a68b3bcc80453438db61b743d24de18f2237843ff8fb8a68317146a3515b8f2a17843388f90a26b150c89a4d259a4a456a80bc79906b20db47f352d589e213bc88985c31a8d44d633c840f0e9a4ab2814d0291c8541569928db920aa44d496a501ba6464c1498e901a9ddb4c8c982931d256a3bb48968eef221a405c58d533fa64a41528ecd31d260a476299ed325226947a699291e8a03b4c749829323256a407275bd323260a4c7495a8eb69b534c8c98e9305256a43bc88691331ffe44b477790211b51479e991931d260a4ad48f35009a646402281fd323207d393e9918e4e9ad34c146b45013a6464c1498e92b520253bce982931d1de5401e982931d200d402e982931d20153c769829323263a3c7280cd30520314036982931d201936fe9828dbe9b8b4c146e24e71a63a39c26ddd31d1b7536c698e8db11372273a722d3251c89390e9928e42a6774c8c5685339a63a26da99bd31d13694cd69918ad29cdf39bc7a653338f2219e41e28fcaa6633e341628fe6a1cb13bc8724f8b9f6632747c54eeba63a4c8c9828eeb20124c9c78e5001a5be354c8d64fcfa3fe3f3c4139000a4131c143c791870e0e48243c24db7a63a4c1480c8e711b1a36da860c3bf2181373e6e78dd2a65b1e1401a932ca65f1f9c7c9532d8f0a037479ec3111e79315638392fa9e6f37ac79b4c4b989631547314c7598ee31d47c0532b8a524bf2994c78f06223e4a993ca9b24a22a72992cbef254a2fc2991cac70f2a17d4564522d93c248b2990cd71254a1b2c8a64cfd9a0633f26b9c78f1ae6335440e8fbaa63f04043c3531d9356471c4d6531b956241bc55952ff8f324bfc7f45077a0ee1e3a979cb8516164bca98cd21f17114c5e2ba857b1a854c566f78e68a6274044988cdd11ded4c3e3cb81b106c23e327bac1b11ee94c3682e9060a61724444878451089e1e92984d3050f0623ec8d48dbea60f18cc41186309fa7350c9188fd29b8f371c982c8d31e5e2352981d1e515514c062b685731a854bfe3f88eb4a5fb1e4c3308e68a5f7207c37f4ff7a1063fda8f7c785005a47ba97cd1ff24853ae65588eb915653b8e55f8ee315622acc96b8a8f0b8a478497bcdd313e2281297acab1244e2aca979d26916e1318e7ea8c631f51374e95a8dd2a0374ad480d4ef7a56a3bda6ead2b51ba940d695a90349b1f4ad46c74eeba56a3baa779d2b51de53c7695a8f1c9d1b1e5c1b0828b1f19461e8c38e8d0f1d4bc613a87929e6f3cdc977c2ff05ed469e7518045234e3ed2976c5790f294bae1af8d60a5d31e04018906ca5cf11c46b892190f0d4b963c1804722294b8e3498f78a28f27d49168f27228d4b863c78df71dba0edc86b52df85e60bd46a252dd8e9a10349564ce599ca0bfc75f52db932a12dc4cb52d98a7618fc73352d79562173c55952d596ce2dc2905c2f5241534066678d011ecd4b4e30286011eb1339618491870f1d4b4633992d09adb2ac45598d6d19c94b463ca91a31a8615c47c852cf9fae1ff47b351ffa3fe1e2272bc7950cc2395a865d14921954b366ab8d46a4170bcc90552cb98de0b62964c08f01223e62963cded209a101c6fd4d878f2e361c17f92c598ea3e32961ce551c1a3f8a72bc7950ce2395a960c75d0f294afe3ae87949d332ac474c8ab29ebb1e4419480471eb94af66b884710f0e0ca41674e8d9d1a0c5c3cb87070f094aee0bb87850e7a49da95cc78b0e864ade2798fe2a56b284c8d28a10a06340c44c1898a99df111c2268d4699c333846778d42990f1984839920f190e3f52959c1bb1f81488e9118d64a5631e5c7e788131ed94abe0a1813f0f454ab631788210c61)) (q (ReplayFast.packedGroup 6 0x15e42a18fca98ab35dc62a54419a86468c84b4e278f0244a4836517f8f1e429c0d4917f1c4d50fe7068634a01b274c8065343a6862e429a4d34909d550f63c188fb23524062925ca852495505e3c483f326a5486614d92189ef719cc7bd516d932a265c3c3916d282d50ee70684331ea950e66898d46a2c70c3c8b154378f0637c43c5840f1c3550d66b89433a3da0b3a882ccf7220950c688985d31b1550be3c7871125193ece69a9301837a0b626f1cde326014b169628fb2a85b452c6fc4e618f1e159c730542b9a1e4392a06cf01281950a603c8f96a84f1c443c74e1b998e386a85fcd031f2242faa12cc4f2001508e8f68e669dd30fcc77450e1830a4382790c0471e4150862f087330c824caaa0fc7970f124d4c233873d07ea3afc68b8d00a83b2444227890e9ca7394c3c754078c82501a8efc74d23bd39b66f68e6d1a8d506e207878a99ff1e242308f6719fe3fbaa0ccd011ed936de6db8dcaa82f052c6a25415a2ae4b6c82654139dbe3402a03c63d1bda0edca035411828e1e8a782c78f0ae23c12a07cc5b1e1945be5be8e2b22dd4486890878ea81b35c46b5540b895a3c42a04c36d01ce0bbc16d54079d023ac2933d26717215006a008796a80b436c6698f6aa8073c1c75951af83fe083455891aea803118c7ec8f58a7ff474c6a14fd999f2340c7ec53fd881618ba9fdc0cf1ef94e2636786d127114fe675180471e914fde1838f08a7eb117474953f381ce0b8c8a653f18f2e32dc65d84631a023d629f7c9f11ba94d3e8f2934ea7db47cc3d181870175422e845878aa6131e044749308a7d730ec61c8c3d22a14fa655f9334a7cf368c6a353e3a6223c9c3c450078f12401c9f153e59e362a1a9f1cf2726214a369468f60a7c314a42cd53d58f1e15942cf8fbca4971e4454d8f1b26cd4b562e092d4a6ef42549bb53519ada354c74c537785164dda91ec9c52479489677693d29ef7103c31a53db8f222a747949398a4731e5403d9238a0ab100c7234fbb998a3eea74ace9523f639a26d5cb0b1b554f7e9538aa8a0132c346d553a7a74e3a629ecc18125d53c5e0f481e51e2d433e32190ce9f23201472352399e5e48e47c85373a6e64f626e6cdcd205939c67388dcb26254f669ec875f0f294e1e91e8dd29f032444677890ea7b34f643c5531f87ea101c7e353858fe63d4a9ecc78d27b214a4382913f249a1e143ca881f0cc21e049c281770f121cf498f87810f0a3a2c3c3531f8f064f049c78f2f08463acc97d931f1c263e040968786a78f32443d1534d8d224d32771cdc5203d4d3e55493dd957e4ce29e9cb73170a2e7c81290031b9a4f4c81653d98f2a4f643c88671153625bc6e390150f0a1d7c3c089fd0eba2f6440f8b17150e3c8c5d2924d1b9240c46d893dd0f0623e4474934f238e1e244dd878b13a23c9c4e487872066277c8a9903f13ea4e449ca89c523ca276c91e8aa91ba640e47718a8f266a2a949e38f2f13064e1c6e593112022402499d8ae319c22bec8218b0f251635bc9ef905524d22c2c5768af4a78f2a1c4fe878d0f1226ec4b790150f0a454c9c889c5247a374c5478aa50f163c9c4e88dc9206227244ef89f5272a47946d89033207e2aa481c89db1dc64cd4474878f006a2f6489b898322d64e1c5b38dcb26224044804933b15c633849e39043161e49c4945921f267e2dc493493db16154d3e926878127b24f743ca87910f161e0c338881f269e1e143af878d02ee1e3c01a840f0f0e03f47a78f01025a3dec91291ff230e3fc484e87891e5e4d4439e938f2496331c1e28d431d6612ec7c08d170c164f529efc7830f16103c3c8874d0a8643cc6ba863b232237b29eec7950f0a1d7c7458786a7b72bb457a53d986521e1a9ebc78319de43941e18f44a7ab43947ef51e19222426c48752d7a71a4cec96b901123c24c429e9cf3120462e645cd8e2b16ce418a9e8ca851f894f3e5858b8924d236e2796cfa11f3a41b47038f2ca79b2bec58753cba3da3a128d7d1af27193f1677a938d26763c6c54e9010a5fb198497e88011f894f263218636a78f2bb457c52f3a5e62e62924d2491bf937065c8920b17253fde7518f48986b055c61a8ff6a44730d461b92229b0715ac6578d82a06b40d46e04d8f9b1e370281bd035206d40fe6c790369b9b39146e65335a66a40fa670d33515cd4ce699a8ae49af735ec99c5031a0624ce26eaca0b1ba94cde4d09336a4fb3e3493e4e399c721e629a6c5e3269949fe619927ea39332b465791c89ae70a2407f830123154e3e2f5938e9ef31a347bc4fcf9f9e1e5a666cccd1ae536768ff8d9c9b433a8c6d04da7a3da369a661ccc319c14c067399300a743244448793a122354d0e9a18b929def06e47e050d5881a4352806d00d1ded373e4f88dcea78b2bb457a522195da48829e1c7970e0a14a474953c18f2a198433993b0a77f1e2c23884bb1fc54ef633890f2a6671e442a19332a77747cc8365301a6024d946a153b99ce2403a74bcd9904ea3a5a9dbc75d0f294ed63ca867323464ec29d9d0e51fc54ec63ca881f1f214aae9559336a75f3bd49c6533b957a4cea9d5ce1d27554cf690f933ca65b1e140bb810326594eb63c3898322a63baa78ed0e51fb54e2e488890f2716446a7c6c7971f1a1f347c45009950e1e3c8048f1d15622acc488890f24b2111c91353aba3da) (q (ReplayFast.packedGroup 6 0x4aae955923d0ebe1e526afc7451abd53963c8856722053f0e3c9806304c609bc7d34f1f8f2e14943698f62a96f52dc78f523d93fa48f46e94d2d93164e426ead23d1ba93d8e7b187969a6734cc68f8d2d0f493f060ec8fc09cd31e4c7348d991f8551be6208c43187a1e5c1b0946ea5d305fc06692e898a7314c3c754e39d6651f2a70c5790ade3d5c3c8878f1a9a48bc6a054df8ce214fc31754cb83aa532a9d7d3af15c152d677a94b49fa714e428d8fd2a9bb277c4fa54cf8dbe1b8c3d2545f8e0a517a96bc79115363c6c9cc54b5a96a4b5a811c7951e5e178472b50479d3a4fdaa50d2db294134ee69d844327114cbe3c184051e9a33b4318545fa8be461c997878ea3a32a749538aa920724744727933915f2411c938904f161e4a2c90f8b89173a40948018dcd1e62408c5cc8b8516e249a458594cf15e93d763c881bf1eb9534ea698786a49f493c90e54db99963ee2a6cc40f0ce6343aa6bc67322ed53563c380470f0e03a4a69c3291ad54cbe99794d2a7fb17cc9fe4ef783463bdaa49c145095e1e1273dcd431cf6524aa69d18728be3e627b7cea3227e35aa7b1cf6310163dbaa67ca8f299d53468d89296a1531e9439a90a8a99f4f6c57054cda8b22c0aa65c2ff237d53260a687a2a98f032c0318fa2a0ff1e3c13a803520fd531617f832305ed31ae6388c6b1c3d31be63b8c6f1c3d4e5e3c38141272d3fae95287491fd539b665c8cb519761d34736540b9c06502aa61c46f1c3553066cc8f989b6716046d954bf8e223d62a5ec29b291d3d067a082e905de47caa5dc5bf04621e3aa5ccca5194e4c5c3388fcaa407480c3cb54b790263caaa5ad327271952ce5528eb5a71a3ad455954b195c24e9c9c65355a54a1d1c97f542f876a50ba630cc6126aa472aa57c7950cc24ed29bfc46126fd4c7e8728ded263e351a9b2c69726c952b604380851fa952ae3a6878aa953101c321863aa94f40c46e3902ea94b020401792849c3f1e1c78987bd1c3d37fe207874d1bfd528e7818e7325f552868ab934722d9527e3ae8794a78f1c7475286fea47b1e244dd923c992b32549e34d6182f63582a4ecd430a7e3f4aa4dcf3f1aa243c2a0cc7850f2e119c383947d1e065062a4ccded0a761784a26548f860e523aa4bd2a50e923922a4ac6670cbe1e92a49d23128a952468728788a91f07548df548d8e321c7c889548ba54a209472c54899d561cac7f354878f3235f49c254859ae2391aa41cd7125c530d61838deb18693c2679d8f08a90304f406f8126a8ff1ad45be513b8f2216f489d4d81835e36047d7547d8f2e119c3838d169f873f0c7038f9ea8f71e047e48f9b1af24a82a3cc7071a6147a61d883c11b653b866408ee0a78b2b8457d904724e2413c9e291e8a8371e0c780941b1e913ad69c692d70b8a2ac27aac2111ea933ee8d2817719f548766b8921c9eab083c7aa534d8aee4d329c2c799270a3ad2a37c79705161e5c6a28d3528dd3c666b88f18a8ef02240458fd49c331e5c1808e18a8eb0fc41ff8f4a986b03fc8c54fe5997232dc8d48f810f0535ee6bd8995206237244b7896d0fb2265a893c7930f021e3c13a866c9b3f1e046bc8d9ea62b4c543c95407a80e1e12a20ce7b2881507ea0f8784995732ac893528598664a1267fccff0f09500e4139402a7e34fc43c253698e7a4da2999cca5266551563459454a2ff06948bf50bf99f242fa9bbc29b26ed4fde0ea93f6a7b309e49ec50d58bce43529b2c5e326c94cae99587929c931e647248fe89ff3074c7fc51638302458a7c8c78b1f223f92a1dcf0128755086a108792986330c461a4d839952360a878d0f1160151ce61e8c3922d932066218c3f22d931ee63d8c81059d3b668fa9080a67b1e5c5b4933ca5fb4bf43c94df19be23b629e8d3d10f1d314e17f8c52a8cf519c3c94ea984ca3aa28bbc74d22ed336e6aa8f3e99e333c466d5471a0ba512a758c4b71d6151be0d78f8ca8db429c7ea50f19606496c878546b8c5618b47a35469a6a24d9aa33c1a51fa94e5e0208df8a7af13bc9eb5241a4824e5c0638d349a17342c6868f5ea0d302f4834512788da449a999c7910e3a4ccaa32c1a91f1131367898c4d1ad5518ea0687d31f0551866b88d6aa8bf1c1c3828785006a1e3a9c9cc6327263ea2947d28f1a813dd63c782ff1ee93fe60df8ff8a78b2e745c4921f25164f145884ee99dd21e228c2c71523094b2e96582cea8bb2c0c58085030a0a51627f9cc6d1bf23fcc6a2545ba49a1d747a954598c96193c3d252d19952329465392d10f29515e6f887491fd1515628f9206a603379c7a09300a8a70fcc7f05013a02641847768f2315b13ece7d98d44a8a30684959544f8f0200cc05f8f9ca89b19c47335211a4223952a25cb0d24d151266bc8f9a9cfb131c7f14d878f2e06c46c34ea984d63aa26ffc6731bfd509e85381a9034a3a4ca13879698af315c73e544798da3512a22cf3f20c1322e6318c8a98c31e2c28591caa62b3c4498a4fada34a14046d78e9f0f19362e6748cfd1a8d38fe3c787051c7d458e13c9162a5c31e3c2b292e0a7eb1e5c2c08f571d664fd2a18d4310ba2362a862c78d1d3e43140ac92489d131e340bb8e88a50b478c9424fab8f263eac7d65147938a1e2c4f09146a4931e340bb92489cd7316c7358c6518c23eb262dcc5b18be3eb2a21c7910ce2) (ReplayFast.packedGroup 6 0x4eb64c188e90f02407c9d6937b24b23f946e84eb591d21e049c68eb515622acc9bd94bb0b8a4e2c80c505589e2415287acbd921e9531ea638780aadf0a6c61a556da45e54a29f0c7050cc24f82ab5c9831dc54de63708f6ca77b4ef43c8532999024e8283fc78f006a09d40d8907f0fce4ca29a4d231081e1d346ff94d92aba43949a45381a9264e029fbc29b27ed3e963a6840d1f495576918955ca637533c6a3533ba71a4cec98d93792942401a910cbd9244155a684a868f1c91559e39e8529218e19842f08e53219e424aab2d2b11a2e362a974c78126ea4ba476055638296398aa96c78512da455ca965561a62252d2634cc691861557e7518d711f29557694c8d42aab74ee46e95559a8623f42aabc78b0e9a4282aaaccf51a8d3dd63c983611ee9415e82b83cca8db3d8c755946caaa74fcc7d95551a9923574a66554daa9a49a2aa7ca8f296554fea9f8f3eaa9b43c4585554b83620d846315549aa52551e3c9827500c254e28e7d3df239d55162568fd0a9672a1ca595543951e54f2aa0c2cb059a35aa91fd4a126f952ce77094b322ae4dea770ca870f1e2a94a59938d1dc24dea629cfd31a8d54062f19500a9932c045818cdb04d60994a64551d8f2606c41b08fa918c654727bac7930f1e06c47d48f7518a6318c91f553f895a5332662ccc9198a3da2a9ecd3f2a5554ee23092cea78b2b649e24fa98f2606c41b08fa8aa731e4c0d883611fa954de27a8feeaa6b372c9888a870f1e4d9c7708eeaa673545c5b851cfa7ba473c99c528d86de0db43d15077a4a24f429abd35726893e862fa8794a8871c74a2151e9a3d2351a786c7811e1a3e8483b8d79251954ce92c916ca97f52fc3cb54c58522531293ed0a724f954c633c91769c233c042858e10aa5f35f4915551baa361e42929c2d10fe60b52a8ac3292a29450e3c6807b22853ae69b38651274d53de75594f69c4f1e048f9807b1c4d518e7ed94631fc54d065c886e517253a6674c93410f1e3ca43c84d6d9ada3ae49295335a7d24c9c99a552d9dc64deaa95d3dd26724c9e9938aa4a6272b8c6e59312aa5352946a05527a34a14047325525822646caa91c37f05220bdaa90d1a5283d3e2e8ff8f8a9b8f371c99b8983203d543e207950ea7f742049fd8d449ba726ec6e98788aa3f4dec4c18ee29ba74bdc6e98f2713a64deaa8ed2af2101546e3389106a6b733fc6748d4721124d6a758c3b71d615466988916d26f5545e934949b161554563c38047031231b2a89c4c51fc554469bd8d8d1b954fe68408d4502964b3a9e4c405279144ae388912aa85f50bc3c74f219e424fe268ccd151a323d7aa87c67925594b5696a90e4aa1b14a43308fbc9f4b17cc6cb4e798c7a3c4473c84ab1f494e0e0d693829f0f3e1c3f08f88991b4c3c9628c8ca7df276c9f74dc59b8a4cdc4c18ee2a93b0ed47595011a02a4df4808896caa1336eca844d8fa01e34dc6de8d8eaa17403c69b8dbd29ba542a901d2030f1d4af625d92bc9ad354146b4533995824ce2670cac119c14cd65609334a0732afc67052a7a54e40e269fd2a7155547968f290389ba727cc6e94d7b9af627226d8cd7b1b6140c681889c89a6f40c44e5500fa06236c28ecd1d9201d372e8ec8dcaa02b47644e34dc79b8e4052817cdc7205d37166e29014a9db1c44a764fd39fa6350a69ccd391a6e34fc3c78e1d0aca4482a62c1d5298936066c08792a62f4c5ca4e55018d2e5402716ce2d0f0d540e22f8788a7471c749d154df8bde537aa5bd4b70f1d41a68348780a93332eca4c541b8312506aa52c1d7294932ae6578caa9ff703ec7fd5279a4f21e02737ce6f0f053f1e2038fc6a5d709cc97553fd8ce64ff29b2c56d26c94cce6539332a17f42fc3c550d5897a4352a76c467211214a439e86b0a8ab15ac2f79454aa1336f4a844d8f9b1e26eca7654f5a9ea27f4a8189cb1b1e4e544dd9146aa174e546c75509a9da363aa83d081024d54166e2902ea9bb1e2c4e88f2729b9540e6d889cb1b7952061889480a94f529c3af8794a94f529c4fe903f1b6236f44dd89c8987b31046218c3d254a1d347d94ffb81d23fea9f1d00b27c5492e925878e9f932a6c55287911d6a4944542533d92221144487510f96d2410c938910f26794b3e9678784a0ef1e0478690771f9154062bb9206a8c71e1c7808d7128c540366f39210a20f536c88352119b223ff490853e3a7c6403265bccb719624b1a80ed1e7203a2e6aa7fc78f1ebe3cac8539200a8cb51943cb4d3b9a763902681ccf91a06391a7b2cd79006a3d927e5c40f0ce618ba7a1c8071e85536ea6d8fca9f8f0fd427886431f8d4d4e3c483f526a553f65c88b930dce0bcca5087852023454c3c35251a7b649449c6533ba71a4cec9939010a50709f40c092829ac70a041928d62a9f70edc87c54679c0e0fcc978d2f128cd4af670081bf25793b2e3448ecaa9f3455479f517d9cee35448be54f78e5a4e12957c26704c24abaa7ad0311b8e40baa79c1d502165312716c0471c5953c68d285011ea153be1c18dcca6d72a743c89039207a4dac8f252859d3e350479d802d250953b68a39394a9d711147e3503b9376451a66dccdb21e15336a668b00a9731e4465e94b89b2f150c6cb52eb82f20df418a92eaa07340e481d9327155153a64dd9146a03f371c80f52ab9b8e4aaaa73d2a51c79))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c4e28ba50f1627449c38f27151e4b5c5708af5245a4a2c98c9053267240948018dcd2052390c396868f13063db4771951916e24f4c5c28b9917224554a7e82f526f6526caba533996fa2e745cf8b91172645545c282f5267140b65b4902caa332b643c9926b28962c04581925b20ba09a4a8c924aa8e32df4727896d1b8a541469b9147272a4d3c822878f150a2a3c96b8ae115ea48b49459049209e409c6e6902911d240946e58b9d26224e749259470a1431e0c6218e991bce42847809210a7f7351402093faa3bb0ca48ee534ba69640a272dd16f1e853e263af8794a1ef36ac87b4c6b8f2e318c69a8d4518d63e22aa4cc2f0f263764aa45021820e30bc3c9922f1bb2551c8f1500d8f06355c29e900ca1df38349724db1a29636c2909d28d04c2484a886c6cd22ed54c62a19530a25b2da4822905d24e2512c8165411a77e48c2a64d4c91aa25042a05d02728153bbe8148dcca30707748c155398f2609d4a9c4d69aa8648826c6cdc51b1a35a272fc783008e1e4c03180bd1c62317c72f8f34a963550c5479045154a49c482790271b9a40a48128b9d26324a2c888903316062bd432894b0a56b0b5407392b4a2672e745b8902b22de37347a1cefb205140b65b8902c9cbf397c7808f429fff1e4c031826d1c61512603180bd289253fa95acd4504d2484a98ed027260b2e74a05ce451b99501e3c2940708c2502c9675037a06e4092991d027248b4a2c87b8dcca64b48ec8144e45a04a40a287bd0f7205140b65b4879724d245c481290291b9a400c715921ea06f2e745b89268a7cb2a6c3c8903d27ca47926d8ceb11a8d50465808b0321e209ac1329410a0a3260c771553b8f0a3cfca9f953a9c9b2c2c7264eb79d6e2e6a831d063173536e66dc90509e6336e45c5521fa43e4142934d21f171548b657d8b10a08b2be4822503395f22c42807d00f206536ee6dd90329b7b403c6de53379b7636f2813cbd9204d40ae5ec902aa0532f648144f4b9c0e3d2a6d4cda91af637244c5901f266e2714916939526064f7457c8b0f2516487c5c489db25ee2a3c552938d15c22bd4585926916e22e145cf8efb1e6236c46de903723ca393c820927120a6400c8168e45181540b68168795264a2e941c19244a64b4c949919305263a4ad47ff91331dde44b488690ef20422e9c72d8bc51de22ee272dce5b17a14c969928bdb1c522fa2992d32517e6375c6038e2517f942fe85f87969947328c7075439892250e2ab3d5670f1d430e861878ea8db3afca364c6998d21e62ac7d58f0f2d520607e9480aa97552c3c953e18ade4f8282ad0550f153ac67588784aa2b54543c34d3d9a7a34e2a65c2892995522e7d0948aa1530dec8544f439e861e32a92c1df2a493e1e7c38796a3b340548ec5499996a5262617cc2f2949473e8e7957aa02b371c80a5131a3da31348984ef98e3a3be2861c70b2185443e5ec878b1e4e274480790331a6e537481b903d1c9e443c9ee930327de26ec4e250938f0a1e2c23084ef259e33d472350d98f1e159c86c8d46a86b1e2c9e4943520a93f5e22d8fd6a5bb1e0c05f803f2421554e1949552a1b337dc86c543b8f161d34a1d4e71a5ea39c29c8c64721c935a66b49390a71324444878fe5010a4e24a36558d8c9a4e2a752c5431d4a563496e50c7a18e424aacac28b26420ad48cd55938ce21e52a9fcf3f095654faab9c78f150a55caac8d3d115c13b6608c8ed89c2b1e4433c8e14ab1f149c3738f589f6f1e4433c8fb6ab1b19c43ca4cff999e33a467f8d46a887510c3c850bf88ca42fc7ac4d6386de063c6b14d5ba4ce4d046ad8ec0ab1748c48738d42ab133e546fc8d711e02472a95bc78b0e8a4adaac3c047021e077ca1454698f0a0edc86e543d8f0646a447d896d0f0a50f4775931122ae51a2851c785076e428aac2ce77260d55e626a84d70c5d4ebe98893aea8db51b47b64ffb82ae3fea9f7c78b13a23c9c9f7533f96d22f643cc8ae315f62c3c945921f267e2dc4934957916154f163c88f1b15364c0c9f48b7d0f2e38ac5b48bd9151e4b5c99393c51e462bb4887535b999e4d6a905c78f0e164b82a91c10b0646077ca9154f38ade15e43c794f30f21374693393411b2a37429a7ca850f1e1e4454d8f1b269d419e80f878f0f223c6c54d8a8526f64c44925905d20c2418c5cd8efb200637347989067241636a2970c78f0cc24b82abad57520c150f63c191a911f650f4a88523f988648fc9c35573951e4b5a670c5850b0e3d8a854c30527b155d698895749f0b08bc7c254398f1e1c2c8e99438a59b455c96d92cca83b50743cb8911121e3f9499e844d21514fee11393fa98eb039c63a9252a64f40e49938ce0a67f493499f4cb99972310cab9520982ee4822ac1d58315c1482e5c88b9324b23f94905553595361e44a9a8f1b268955ee54d879127be55ea8aec2ab22b9560e9bd9581a62249465488aa524a152060bb8035290155feabe93669887310c6208d6caafb32c46598e98997332e465d8e98987330e461d8d6caaf74f749f295429a6734cc35851058f1617943a49104aa1b54343c752cda59a45b26e7c78b1e4e27449be89db1b9e26ec9bd4fbb99963eeaabccaed15e955de54293d11dea3382a1dd557287635d2abad24b20b955ce9c58dcaa6d342fc9b45571a74240626e8cb911726499c8ed86e522f5) (ReplayFast.packedGroup 6 0x541469b9147272a550c6de903f23ca393c822878b0e9a1d6c3ac8ba51ada4e345708af5245a4a2c6b79171205a49ac878943b25b9335e66b94fea3d31e143c7870b249a1e4c1b0878d1df20a2c94491c71afa06a48f4920ca58753545428f8913fa23ec3c18e8b12da37143c6807b031251c43ca878f0ade043492689bb138a4e1c54795051a6e451c9ca8ad92a861e2c3a69043008e36f481f91e51c9e1d6c3ac87930212041c6ec8361174a4b0c8e381591afa3d6c0d48b17241a318c576904523d22a745528e451f121e0c3c681891d161e4c3ca947129aa04343c2878f0e1615bc08481071bb2410c03d924d0f16467c9618d7d06c206a4906874d0eb61d646aa94fb28764c1c87784072462194c32c8d13076a3cac92b90969c8b35b49c68ae115ea48b49458d6f22e240b49358b0321e2526c6ba943b0c4e4b728b8c78b1e4e27447c4878d0f0601ec0c489bb1d161e143858ba513fa3a443448ff5130623a4a66943d24d641746dc9061204e2dcc6e68f3122e23912a1dc7850e1615bc36386bf0dfd43be31c93071ffa43ba8f4c78b0f1a01ec8f4943b0412083484251e98a8619c43a68785233e1d6c3ac878f0e1615bca7d8ea70c6248c43298659080e344c8f454fb8f0a193c73b864b1d0253ea961c79306c24e12821cad911f654147c487831d1625b46e28d371b7a27f4a6a8a85207e1e3403d818928e21e543c2878f0e1615bc086924d1376451c9ca91e51c9e1d6c3ac8ba50f224ef49a7871d1d8e16ec5b494cd247a410c54792d715c24f34576904b15ea36ac8168b1724d553567c4878329aa4b0a735cd7128d24eca645c7070e16461464554d58f261e340c49021245e5354aa44c8da5263232961c7950f2219c4a38871d0af2150ca6d93bd28863a8c3c9827506c23e243c18e8b0f0a1e340c4807b258617d411c823b23c637f461b878aa5870a2c1b0878300f63fb4952836f05920db49618d772a814b0e3c5828b0e3a15e41b087831d964c3c8c3830b061a4bec3ac875b28b647cc36092d5238e4b0a61bc7910a8619c43c1874d1cce484496e951b017a02346aa8d811a8941265808b0304ca09ac894557f9e7e55fc82e55819b8a27143c589d1270e3c9c6e59580a8e351c43b08794a8e31e543ae87831f121e3403d87930f1651c46b18329008e3c9c56c88fb1d1625b46e294f513fa541469b81891376451c9ca9049150a479472787850f1e1c2c3ca856f138a0a2c7158b7d174a46a457689d1270e550c5479045186e2a747358c37153a1e4c7c4878d06c22bb456c88fb0f063a2c4b68dc529ea27f4a828d371376451c9ca9049150a479472789c5270e550c8228a8f13a21e2ca388f271c562df45d291a9020e04246ec948703522c5c9068eb9262223a46e54e6ba28642c4915817b02ae2c5c73585f5068237649f9930124be498413f90eb1d0a47b40de8203235e07fc7339429231a2b845588d7921e22bd468c88e9222236ac93594a11ade4e744c1904f244939ae5428f8913fa23ec3c18e8b12da37144dd89c50f260a2c9c38a8f154a2bb456c94f52a0a34dc8a3939523ca393caa1904513a2358c3c58f271c562df471e901724da4e345708af5245a4a2c6b7904f204e37348149025173a4e749358b0124b63ae4931931126124dea75cca850f1e4f445708af5245a4a2c6b7904f204e37348149025173a4e74935944b1606496c75c905c986f1e0c7c4878d00f651c46b183290516062461b9143216248ac0bd8e6b06824fcc8b04e6b9f121e343c18c3700f61e4c3c58b17228605ec8588aed15b223ec745896d1b8a53d44fe95051a6e26ec8a3939520922a148f28e4f138a4e1caa19045151e27447938e2b16fa2e948d48e3d11d2372c98893d115c22bd4916928b1ade413c8138dcd205240945ce939d24d6512c92d905d24c6260c7755161a602498413f820d22c130de3ca86710f263e243c6828b06c21e0c03d878b28e20ca40238e8b0f0a41243c7870b0ade041c0848dd9290e4e149398c37253e06a40df91c70412483473592e51c9638346cd80bf00d234d477292531ae2039c7f18d451b3a355c134946521ca18c46f985a50d3e3152a38c7950eba51c2a66c785299a5174a9d84b129f5498e3c9836124c6484c8b65471a0923e244fe88fb0f063a2c4b68dc52a0a34dc4dd9147272a2b6454289c5270e2bb43c58f2729ea47944e88e2b174a46a458b9470a0933e243c1878d031254bc3ca875d209154be3c9878d185e48bc810952ea0932b647c489fd11f61e0c745896d1b8a541469b89bb228e4e54a7a89c5270e4a9c7278aed2af6411458b88fb12da37144dd89c50f264e1c56c95051a6e451c9ca957b15361e443c58f2713a22bb47158b7d174a1e143c191a92aea2a1c54789831dc652cc5708af5245a4a2c824904f204e37348149025173a4e74935944b16022c0c92d905d0ca209a48b68e70a3731c1c8d2879304ea54e47d48e071e4a46e46b38e770d421a8c34e873921ca4bec29d871f25aa3f32abac7851e4e25b478d898311d2372c988925115c22bd4916928b2092413c8138dcd205240945ce939d24d6512c5808b0324b6417432892cd26894c76827931ca7a72e949459049209e409c6e69029204a2e749ce944b20ba260ca9a4e4396fa3714a828d37228e4e5456c934f150a1e3c3cb870708ce)) (q (ReplayFast.packedGroup 6 0x4c6482990271b9a40a4812933915ea2b8447495809c9b2a1454792d715c22bd4916904b20124174925931111d2372a804cb7d20124c6482990271b9a40a48128b9d173e2e445c99155170a0bd47264c3f987e355461d8c8125be3b865438a9b0f221e2c79389d126f63b849888ae115ea48b4825904f204e37348149025173a4c646d5957f201139365b8949b1c994b0e3c287970e0e119c8d2815f2542333ca7b83b524ee33c428f852526ba43947674cf18f2e1c1c23392751eb2425434986911d6633c4a2b9231081a343c6c554d58f2a1d74a6a4c8d83620d8473b826b1aa23232a6acad911f654147c487831d1625b46e28d371b7a27f4a6a8a85207e1e340c4807b258637f44dd9147272a479472789c50f1e1e542b794710f260d845d2878b13a24e1c7939543151e3b1c2fa8239162e2bb48228c3723d21e0c7c4878d00f606243ca879306c251c4a6a878f0ade4b0c6fe878b1d8e17d461b80471d161d340bd8785047a08fc7aa8e4509223644a8a878c9b2336446448d8104ce098464190ef0a823c0c2068dfb1ffa392c7bb808f065a0c747134e459f121e343c1807b03121e543c9836128e253543c792c31bfa1e2c3a68ec70bea15bc61b80471eaa2bb458b8239150a2b64926922b1afa352472287951f121e0c745878529aa1e3c385856f28e21d6c3ac878d00f606243c98361258637f43c5874d1d8e17d461b8d55287539167228c411b2147a65809111251635bc8f48783008e1d343c6818900f637f42a18d97242238340478761222a48ac10494291af947a654e8aa5130647a47f98ae115ea49ac3b08f271f1227f48168e911b7223a4813943d23923732aa0c26104ce1e8a8e4d05d205241848128b731e622e728f4d5150f193fce8e6938d262254b49a84f558f263a9c6cb826904da38347aa8ff2986f1d343c894430a861c747518c369d8f1e0c763804729aa2a147c489fd11f63a2c4b68dc50f1a062403d92c31bfa26ec4e29387151e541469b9147272a2b64aa194710f0a36f481f91e51c9e1e543c98361174a46a4576904523d22a7455291c9160248348888b17251635bc4c1878b13a21d84474933b15c22bd4935902d2a8242928e4cf890f063a2c3c291c90f2a51c43c5919f092248c43c6818900f64b0c6fe8ec7008e42c43c9836118b606bca8a8d918f161d343c18de7201a364472a92111ffa383462f85410c6a35149ae86511aa2481262dc783008e1e2c3a68f890f1a05ec3c9818900f6316c8ce8d911caa48447fe828104fe383429e85410c6a4d74328826904d635d43d18d47063a3544a2351c99f121e343c181891d161e54a3894d500f64b0c6fe8ec7008e47a454289fd11f625b46e295051a6e26ec8a3939515b227149c395431b7a40fc8f28e4f15da41143c5874d0f0a1e3c385856f0f260d8492687590eb648ac8e38b1723923c1c8538e310f263c1c3ca8f890f063a2c3c294710f16467c8e48d4924621e34961818929aa1e3c385924d24563b1c58b91c70eb61d6403d8dfd008e47a4576874d234a2a1456c824b1cbe39146aa943a9c632c04888928b1ade38c454e8783008e3e244fe88fb1d1625b46e295051a6e1e340c4807b1bfa26ec8a39395138a4e1caa1878b1e4e27446de903f23ca393c5d291a90126023447492871b22372c10381fb26222ac48e6936715c2417c8968c6d22e138c6718920f012a02447de92871b223954a1882071c1a51847f1543ba9f650ec8774f078f2a3e243c18e8b0f0a51c43c5919f23923524918878d25860624a6a878f1d8e1e4c03d8dfd008e1d341b0919d287648428e4cf890f1a4b0c3c1818928e21e54745878529aa1e3c385924d24563b1c3c991c70eb61d6403d8dfd008e1e2c3a683611afa06a4906919d1caa38346ba94fb28764c1a8f4c78b0e9a1e148cf878f0f260d843c6878300f6150c7d291e909223c0c37b9231242247248ce51e98f163e943c2878f0e163be48f48d491ce53b1e3c58f2713a23e243c189bb1d1653544b691a911f627f44748dcb2622492ca6a8a851f1227f447d87831d1625b46e295051a6e1e340c4807b258637f44dd9147272a2b644e293872a862a3c3c792d715c2417c916879128e21e542b793bd0b7a510c751871d0a861e2c3a68785233e36f481f91e51c9e46943c9836115da411482e90091ade3b1c2489231186d3b1e38e8ba5249a3b1c3ac875b205a54ec7264c37986e024490852c38f263e243c694710f2a1e0c745878529aa49343c592c320e63c1ca6a8a851f1227f447d87831d1625b46e2878d00f60624a3887950f0a1e3c385856f021a49344dd89c5270e2a3c0848793020e3764821804723d22a7455295051a6e451c9ca8ad92a8636f481f91e51c9e2bb48228b170f16467c3ad875906c22e949068cc91f121e0c3c681891d161e54a3894d5021a04243c981071bb2410c96190730f7e1e2c3a68785233e1e3c385856f0eb61d641b0807b1aaa53eca1d90ef260e48c42038d13076a351c66b90f89993316c6b68e45271a48c432c8ae1076a425c57a90f9245a3324945953f1ade495a783d19f0212041c6ec878f0e1615bc1b090a703523c1c8f18d7d2462352c944920724f5495e93591712059316e3c180bd18b63952722cf8913fa23ec3c18e8b12da37143c6807b031215bc92689bb138a4e1c5478a9d154a) (ReplayFast.packedGroup 6 0x4c3273dc3b51cf53d0e3c885431f121e3403d81891bea0dfc88581590f2a042c3c58fa5238e37f47458785233e1c743838f430f1e4dc46be8dd91d3a353c7dc92d724f53d0e38387910e3a150ca2a8e7b1e064b5ea5c92a0a64b38ac992503ba7460a6c1908b7d15b223ec7c487831d1625b46e295051a6e1e34085837f207601ec8858dd529ea48f49538e4f03121e2c79387931bea05644e88dfd137646a44fe92d71f121e0c74593a31e861e1438386fd15da2b6447d8f890f063a2c4b68dc52a0a34dc3c693a302160dfc81d807b22163754a7a923d254e393c3c981891bea0564ab68a852a86411454790b11bfa05ec6b18f410f163c9c4e889bb235227f4a38934aa5af1e5c5b48e2b1e6e2bb458b878f150a550c547904524e2413c96b8f3b1ac642cc824911125164c645ce902b29de40a477d916f16e249ac57a8ae11f8a4c444748dcaa5af1e3c7158b7d15b225b496b8ae115ea48b49459319173a40aca7790291df645bc5b893092a314d2e5768f890f1a01ec1bf910b02b206246fa8b171e76011c745878508ce0c845be810b1bfa46949508ccf285a35e479f9587245244446ec929f245e4a2c5b393d11ade4c6490f8ae1173a2bd4815926b269653ba7dcc7910ce215e41bf8491091a1bcc78192311f72536c20691b50c5e43946f88ecea9ab3c946b384f1220554d68d2911d19d2440a7a1cf890f063a2c3c293a30f1a01ec0c487950eb61d64383810b1bfa469423386fd199e34c4a9f8f4316ce2df457688fb1f121e0c745896d1b8a4e8c3c6923d15b2541469b903b1baa55ec88894f5254e393c822904b137646a44e888e91b9627f43c58f2726222a447e48ae115ea36ac98c905313062c5c935933916e240ac5c294ef20523bec5cc906322aa53f4830953520b93d0e57688fb1f121e0c745896d1b8a4e8c3c6807b06fe442c91e8ad92a0a34dc085903b1baa55ec88894f5254e393c822832116fa06243c58f271bea05644e889bb235227f47158b171e6e4a2c3c78a851ade2a3c82788e925ae372c570931115ea492c935905d273a41845ce8b73205645bc7a194ee9e6f4dc479b53a38f2a1d749d15107a09e4c8e8889322a7471e543b08ad91f1227f447d87831d161e340c4807b274637f488394d51c9a1e545d287932456471c0ab8159162e4e04a82896d1b8a34dca6e93952a1626ec4e29387254e393c3c5874d15da1e143cb8e911e4e27445b391a928aa364c7818fa5081a23a454e8d751b96473c9889045239a49c45708af5245a4a2c90f90271b9a40a48128b9d24d22dc4a8a9516a7031e3c91795289b2746943c287970e0e119c9508ccf1b254e8e3ca876115b23e244fe88fb2a0a1e0c745896d1b8a542c69b94dd272a39343ca94d50f2e1e14383878d021a4e8c9b58e4f153a1a2462a871b0e2e1e4c08381091bb22bb4883878b1e4e27445b38ba5031201ec8d489bb138a4e1c8e7904527022bb43cb86891d221e14383846716ce2b648d2815f2542333c6c9915915c22c5c57a9271245a4a2c90f90271b9a40a48128b9d240a4c629c0cff11afa2c5c938938113761e1438393a315da3a445d2896d13fa1d6447494cd1b964444988928b239a487c81b5381a45e1e3a81bcae1204e2bd46e6926b206e40a2902d47f29ee3db26c9c78b0e9a1e5c344870708ce364ca2a83b521ca49ec9ae8d67081a0fc49025107a9aa1e5c72686891f121e0c745878b0f0a1c1c3ca878d03121e4438e93a318aa12443c8871d0af21e148cf874d2886150c33892311d46441c9c08e629c9b39343b087949e831e0c03d8b911d823d0413f92609c9b2b647c489fd11f654143c18e8b12da371469b94dd272a542c3c6807b031226ec4e29387254e393c726878b1e4e2744a6a879716ce2e943c991a915da3b1c5768ad91f1227f447d95050f063a2c4b68dc51a6e53749ca950b137627149c392a71c9e39343c58f2713a253543cb8b67174a46a48f48aed15b23e244fe88fb2a0a1e0c745896d1b8a34dca6e93952a1626ec4e29387254e393c3c58f2713a253543cb8b67174a46a4aba8a9d239e411458b92712afe2b848e6931111d2372a8f4c78f150e3ca45479543162e4114938957f15c24e34a388ef49d8f37f47f881091afa48bc58b8a85151e550c47490451b9649c49889591ab2255faa38d31111d2372aabacaed15b23e244fe88fb2a0a1e0c745896d1b8a34dca6e93952a161e340c489bb138a4e1c9538e4f1c9a1e2c79389d129aa2d9c3cb8795174a1e4c8d4867111d2372c9888a911a7e54ac82295752456055c0ac8b1724e255fc570956d27a155d67c4878d021a041c0848dd92585553e543954e9c9b1e543b08f8913fa23ec3c18e8b12da37144dd89c5270e39345438a8f15b2541469b94dd272a2a6c8e7950b27ca393c57690450f222df44e894d516ce1e5c5d28785162e49c4aba896d261155d6a598ae12ae955fe5768b7d2aeb2bd4916928b2632414c99c940a9c9b2b647c489fd11f654143c18e8b12da371469b94dd272a2a6c4dd89c5270e473ca8593e51c9e2bb4822878b1e4e2744a6a879716ce2e948d48e4d1f121e0c56c89fd11f65414745896d1b8a34dca6e9395153626ec4e29387239e542c9f28e4f15da41143c88b7d13a21e2ca6a8b670f2e2e948d48b1724e255d45c88b9322aa0bd4a4d91112516))) (q (q (ReplayFast.packedGroup 6 0x1e2c3a68f2715da3c8c3c888fb12da37143c194f513fa541469b807b1376451c9ca93e5153648f49ef8f43208227448e387850e3a3b0c7658b69174a150c8d48795288617843388ea323be546ca0a8d5513064284a96931111d22a447e4934524de2b8c8888af5209636ac8168b1724d54d56a7893551e6e4bfc9c2878b1f121e343c1807b03123d440ba8f1726aa3a2c3c294f10f223b0c38e854327463aac1ac879528864ef4a4c8fa50bc2546c7518ccb21ca365c7538d5508c2484475d8e0d1bce030c04780910c0244540d694bb2a02328493d92931982395c7c94f378f1e1c2c3ca85e10eb21d6ca038ea69beb1784a8d50098c821e9278bcf170eba1e5278bd3a31f121e343c1818900f63c5c085878b1bfa469488591c70f223a2c3c290090f2223ec7c487831d1625b46e294f513fa541469b878d00f606244dd9147272a4f9478b910b247a2a6c9ef8f4327463c8c5769041021605641908df516fa38ac79b878f2ae63c6c81c911129de3e243c18e8b27461e3403d910b238e06240858dfd234a42f46fa81590f161e149a9900b0f2953be5b4904b209e2da47158f2315da1e2c79389d116fa26ec7c4878d0f0646a447d89fd11d2372c988924b15c62bd46d59319173a40aca7790291df645bc5b88b1724d540263cb84670e7a1e14a0b879529324d349f1500b9e6e482a9f1c7851e061c1c67f4f17a7463c8c5768f170f2e38ac5b48ba516fa23ec7c487831d1625b46e294f513fa541469b89bb228e4e549f289c515361e449c393df1e8641046e295051a6e26ec8a39395153627149c393df1e462bb43c891a9162e49c482790271b9a40a48128b9d26324a2c888926f2ae623a4ac0526fa07249bc9934f43a7d24cd4937cf1b24dd3c5e7c487831d161e3403d818927461e14233873d1e2e37f491591a50f161e14a0b91c70e0e1e449a68f0319fe52643ca4f179f121e0c74587850e0e4e8c3c6807b03121e440868f1702b21e2c7a894f1257645fc6984f179f121e3408491e3020e04349d188fb0f063a2c4b68dc529ea27f4a828d3700f626ec8a3939527ca271454d878523522bb47918f170f163e243c18e8b0f0a1c1c3c6810d08ce46946678d312542057c0ba817b27463c8c57691e31a9e042484181070e7a2e9447d896d1b8a53d44fe95051a6e01ec4dd9147272a4f9454d879123523c9c95d935311d2381c8ec92f71e862b5c727957b208244443ca85e10af219c4a4c8cff1a8e12ec9ae89831aaa455ca499363076a4f8c805878f150e2a447e491d715c251ec57a80bd017e030c6f38dab25ea06ec6b7936720ba40247c28b669e2f3fc43c589d1270e3c9c9ef88e91b964c445488fc9266a4c9c82091111e2e3c9c4dd91a911d2372c988873d238e459c7918aed21062e945be8a9b0f2201ec9768dd92b2643dc3c895931bb201ec9768f27137646a44748dcb26221cf48e391671e462bb48418ba516fa2a6c1b08e2b0352466c3ca94f30bc21cf48b38f0d1bee43faa79c78f150e09d483492f526ce2b8c57a8dab1ade413c8138dcd205240945ce939d162e49aa87bcb6720961e54959878f150e09d4a27906925be4bd48279367204e2b8c87b4f178f163c8c576896d1b8a541469b9147272a2a6c4e2938727be27446e58f2726222a447e4932722222b5c5708af51b5635bc5d28f171e4625b46e295051a6e451c9ca8a9b138a4e1c9ef89d11b961e2c793931115223f24993911115ae2b8457a8dab174a2df4715904f204e37348149025173a4e7458b926a9e2f2d9c58b957ea2ff4d343c293530e0e119c667873d0f2a15e4a4c8cff1a0243946a384bb095612b49b1915b0eb617ec6afcd5f1bdd4c76abf926b16ce4e74715931ca1ef373457a90f6a567526439e91670cc24acc12782531b5e45fa959cf0d1a8e37de6fb83b727c13c3633085e10e0e1cf46aa8da31c0e0fcc3048f0d1cce379c9598f172a1a50bc2ce91169f0b34d4742836f06da4a34949831b1f093d0e6ec9593292e17dc30a938521fe0d849f853a38f2a1d749d18f890f1a1e0c03d81891bea0dfc8858159021637f48d28e8b0f0a3d0ca798d870e1640ec6588cb51c5a1bf46d8503ba0763e243c693a302161e0c0c4807b06fe1e2c3c98df51bfa442c0ac8f430e9a3cec023924f0f2a471c72c85f5047248a40478f352422383429e93b29cb33e243c68f43201a1e0c9d1810b031201ec1bf910b02b237d479d87931bfa53cc3cb8291216605ec858928d1cb140363c1807b04fe030c93054f3a7463e243c6837f1e861e0c03d910b02b206246fa879329e64e8c7c4878d06fe042c7a187831d161e14383807b22160624023903b0f2a471c6fe878b0e9a1e142338783249e469473d85f3081a3f8c80694691c5940363a6878300f64394a8a900ca9e755b43c74e7ba8aa3c0c73d4f439f121e349d1878300f60dfc8858159031237d47a18d8720763d0ca7987969b0f1e5c148879306c21e3c9b882751bd6361c6ec8f74a9734a2c61bd26b205953ce3c8854327463e243c6878300f61e4c0c4837f22161e54338810b0f161d347d2829129e60d846fe8e8b0f0a467c38e870b186e536c7d085ef24623c0c6a494b919f635f488181a9080e5616ac2920c9e8740ec9d187831e861e4a73dc71125423de473d5013950a2bb454d8dcb20264c44a39924b19b6) (ReplayFast.packedGroup 6 0x1e542b787830f163a2c3c2870b2746514c7c487830f1a01ec78b878b1ac64e8c7918aed1d161e1462e878f0e1623eca82896d1b8a34dc4fe89bb2a12451c9ca8a8523ca27145be900d03120a2c71590b31c563e243c1878d0f163c9c9d18f2315da3a2c62e88fb2a0a25b46e28d3713fa26eca849147272a2a148f289c516fa46a40858ba513a24e1c5478d3f266a41043ca87590eb638fc3ae8b69162e49c482790271b9a40a48128b9d26324a2c8889577262223a46e550b3a16237f491591a502f64e1c8e3815702b242f48758a8f1a7e4cd482087950cc215bc3ae87590eb62c5c85985e10ce2482c658864321fe513495293caa1672a7455290b31afa3fbc5b49271209e3ba49c6903922224a2c98c8b9d205637348149025174a1be437e8f3b237e561c64f8d7924fa3d82a29c7972ace3c1634886f50f1e14a439e870b0cc21d643ad950d1e0a500ca18935d28a53ba61458ec526a24a349f94fef8f1e119ca8694311fdd42ce3c18d6321d638ac1458f2315da2df46a781bf1d0a4a941b6928d24da4e3481c9111251635bc82790b30bc21e3c2b786610f0a1c2c9a98ee923f2543468690eea1672da498c8b9d205637348149025174a3cec8594e3fa7463e2478b87950bc231743c786611e462bb447d95050f063a2c4b68dc51a6e27f44dd9509228e4e5454291e5138a1e340848107270e2a3c69f9335208227440858ba51c5601ec3c58f270f0a2df48d4873d276e14a44748dcb262255dc9e891111c7e433c6bc93670f1e15bc385950d2862178439e85290cc2433c85d8f05269a4f5469e91230b724d74a26914120114d9e54e8b17251635bc82790271b9a40a48128b9d273a49ac57a8ae115c62b5c9b3910b274e057c05e8f2caa432e94abf4c5d8f163c5c3c187950eb61d643ae881f249a4e8c7c48e8b0f1a062403d8c5d174a042ca6286f90dfa1bb4a908dfc98bb3c9c9d18f2315da1e0c78b8d631e523e243c689fd11f63a2c4b68dc52a0a34dc4dd9147272a54245be900d0f0a062403d91a918ba1e5c5b3870711d2476497b92a71abe3e243c18e8b0f0a31743cb87070f1a1e549d1818900f6526473c879727464d3478b87830f2a52647c489fd11f63a2c4b68dc52a0a34dc4dd9147272a542479391a90f0a23a48ec92f7254e1cf42338b670bc23c8c576878d238e055c0ac916513a255b46e58b1715ae4c447278a91208234fca9592712afe2b84a5a8a870cc2395ca1090b7278638743498cd927c1357e54e93df27d241046af922b1ea253c4086817b02ea505ca0f92a11d823acc58b83b524e2456481c92209abf3c5c7948f890f1a1e0c745896d235223ec4fe815702b25604ab69039162e2b5ca07d2711efb2b84abf4c5d9e4e4e8c7918aed0f063c5c7c4878d185e1e544fe88fb1d1625b46e295051a6e26ec8a393952a1227145be8189235238ac58b8c5d24563df4083910b11d22b5c4e893871b964a9c9888e4f1522410469f952b22224a2c6b7904f204e37348149025173a4e749358af515c24f6ca4c8f890f1a1e0c3ca93a31d161e140c4807b0e7a1c1c9a68e79238e503c7748d51017e46948728d5ea81f0a2c7c4878d1e2e30bc9d187831d16062403d91c71afa3ba47fc91a50682554c05e940f1e693df65b48f890f1a3c5c58b8e2b27461e0c7918aed185e27f447d8e8b12da3714a828d37228e4e54a8489c516fa06248d4922b020e27449c392a722162b5c727904124e2413c8138dcd205240945ce931925164444a9e8a91262223a46e54c5d85161e0c6b1878d185e0ca48068047031201ec6be8c5d037e3fe405f822100660d047be8e85059e054416f8129225237f262ec28b0f06358c3c68c2f065240340c4807b1afa06fc7fc8341067e554c74282cf017a0b7c16e8f35225231746fe81291ab243ac949935ea2170d846ec93849abf3c3c7f04e798f0a119c7c4878d245653c40869353199e330c7b38d0121ca351c8ad84ad095633d473c8d5e9e2f493478b4cc3a69a3ba425d8cc30f0a119c39e8707269a4d8a752d34d1dd31e14233873d1dd24f8a9adc78508ce1cf4344870726b552a62a18671295130de8888ae125162bd461b4f179e2e3e243c6878300f606249d18e8b0f0a3a94085910b1bfa471c8d2878b26de1d343c885430f2a178438e85792a353a9678b87910a864e8c7c487831d161e3403d81890f0a1c7475287911e2e1c747c487831d161e146fa875d0f2937d66fa8f890f1a042408687911e2e1c749d187831d161e140c4807b26aa3abc3ca94430af219c475193bd295653c46608f890f063a2c3c2878d27463c5c3c8871d02124d5408387950af204347658b69162e2bb479188fb12da3714a7a89fd2a0a34dc4dd9147272a4f946ec8ad71c9e41049388eaf174a1e2c3c886710a863c8c57688fb1b8a541469b89bb228e4e5454d878323521d348ef941511d24c248ec95811ba62b84abd93cc99831e3c38593651cae1d643ad8cc1280e337ca514df58f2e1a2462a87949d4b37f491591a50f16471c3a6919f1d4a4dbc6fa8794a6df13bc9b74cdf99be37ea9e6caf5279a52e2a55c7910a8619c4a6d8eaf0f0601ec6be878b18fa31e4a55944d21fe48443228d551bce52ec1708f8ea6ab3e243c6810d0f223c5c9d187831d1601ec0c4878526aa3c5c7c487831d161e3408693a30f1a)) (q (ReplayFast.packedGroup 6 0x381c877508596fa4444825904f204e37348149025173a4c6458b928aaa8f4e8c7c4878d0f2a062462e87930212376413a807b15b23a2caa3954b1f5254e48f18e07210a1e549dd8f891d161e143858ad912da37243c6807b031226ec8188c5d0f2604246ec836129ba4cdc4fe9395206a4f9472789d12a72381c145919b04ea3ea4aa58e2b2746103c793810b0f2a2e94086879125da2df454d8aed08ce1d749c28e3d238e057c6e3944f22d248f48e7904521de14149318983203e4dec988925115c22bd491694ed1b5635bc82790271b9a40a48128b9d273a2c5c93553bb8eba3e243c6818918ba1e4c0848dd905160d840d882752a9601ec9c28e3d202e057c1b79169289e381418581eb27754216543908512da37244dd90310f1a0d84a6e933713fa4e5481a93e51c9e0a2c8cd8e2b081e0434085879125da2df43c28a9b15da119c383875d270a38f480b91c702be0dbc94d90ef22d2140c282944f1b8e48f48e78a8f208a2a946a7840f174a2bb43ad8b171f4a2c0c983911123da4a2c6338d6f209e409c6e69029204a2e749ce926b15ea2b849c68ab124aa3b140f08e26a10b1d74145879306c2466c13a8fa92a96103c03d93851c7a405c0af836f22d206c41b0828b04ea513c7028ea1061647cc83681e7210a51448f68d45260e35546398c7104ca35646464fa584d251646a28ed31aaa1a4c7598e772346474aa76c7850e161e4433c8b0319b632cc89d871f29f5498e4ca8997029e498a877c785199e3f7479290b39cee439478bc53b260d31763c6810702ae48aa9d1d24d274631747c4878d1e2e1e0c745818900f61e5485990ef0f163e243c6878321662a144fe88fb1d1625b46e295051a6e26ec8a393952746317478b8795021a1e143c7870b0ade1d643ad94ed0e9a1e148cf878f0ade198438585e11f4a3a9ca5492e11bc611841da8e211c0553b654e93030e9a3c9c3ae85e10cc253b44e28f2315da46a44e89387151e514c79389bb12da55dc98888e91b95514e58b911125162da47918aed11f625b46e287831f1253d44fe95051a6e451c9ca91e5260627149c38a8f266a41049388aa513a21e340858ba5021a1e142f0807b235240b49358af528a61904a038503215e23a49c69312a1df37f491591a50f16471c3c2936f0e9a1e3c2b786610e164d942f087590eb643bc78183f321aa103432b8cb7258e37ec9568edb19a250c42ff8fe0a1df1d6c3ac874d0f1e15bc3c2870b0bc23e243c6878300f6430ca0390ef1e6a14f4062931ea9db1e3c39e86890a5242ec86794eca1673e243c68f17185e4e8c3ca85e10f0601ec0c48c5d1d161e143ac875b216642c46fe922b234a05ec3c591c702ae05646be874d1c12353ca0b87971eb6069ca62870b230a1c0478a92c924c23cd41408f1123aa3e2c8b254c59e2e42cc7c487831d164e8c62e878d00f606246fe91a50f1648ac8e38c2f1afa353ca0b8797298a2e940ac8f5b162e055c704878526de27f447d896d1b8a541469b89bb228e4e54a7a89c5270e4a9c3a6817b21621e543ad87591e52178480691a921d61d348d2878529323e947528f031b2e1e5a875ca9d27be4fa48758dc52a0a34dc8a39395138a4e1c9ef8797034e353c3c5874d1e4e27443ae8f290bc23c8c5768f031306435420688e90cae560465b92ad282a40e4884934522223764571928b15ae44b2875cd6321d63fe47ae833f1ffa3e1c9ac92c6a25b2bd489654178f0a505c781935a9b2f150c2f08783008e3e243c6818900f6365c75392111c1a4b9410482011ee13cd63c1818924c23cd47fe943e9ee34694048808f280e3dc2859c78b21662da478b87831f121e340838b1702162e943ca881f0eb61d643ae8f2913fa23ec745896d1b8a541469b807b1376451c9ca89c529ea4e8c7918aed18ba1e14793874d196231743a68f890f063a2c3c2919f21661e5c1458f171ac60ca43c6810d02161e543ad8759185e4e8c2f0900d008e062403d86711f4a150c6cb8ea729524b749088e0d0c8218f432280bd01824b9469a8209041a08049c18d451aaa039ca04904d25263a049e3870b1e2a069c6be8f511c7e3e0a9e3c785278e43e41d88e7299632a749b58cb10e162a1c98193e9208249c49848b691e2e1e0c7c4878d185e041c58b93a31e462bb479488fb1d1625b46e294f513fa541469b89bb228e4e549b58a9d150e4c0c9f4904124e21e5c0858ba52352057c8858ad727ba4444945902d24d62bd4570915925ee23a48ec53099fe24e1c0ac91592ada40e456b8c36996323ec7c487831d1625b46e294f513fa541469b878d00f626ec8a3939526d62a745b48f17020e2c5c0858ba51e5227149d187950bc23c8c5768c5d2352514c65893a31f121e0c74587851e7223ec4b68dc529ea27f4a828d370f1a26ec8a3939526d62a743cb8f1716d230bc0838b1702162e940868f29138a3c8c57691a502be442c56b8e4f208249c4a038a8726064f74888928b205a49ac57a8ae122b24c24aad4cb19fe24e1c0ac93df2ada4fa456b9041239e49c4888928b205a49ac57a8ae111d25602a29c10d0216514c87786bf0dfd38fe0a49128a1673c5c3c18f890f1a042c0868795103e1d6c3ac8e8b00f64e8c2f08c5d0f0a119c3838ecb0e2e380ca29c6c30d8e43ba701c7851e22140c7018f6698bb493462e878f1f12) (q (ReplayFast.packedGroup 6 0x40c499b8c5d16fa2a6c3c893a313fa1e4c56c92ed04ea551c6fe922b234a2744a6e91c70f2a4e5481a93e51c9e53b43cb8b670eba524c6a48c3326e2010c0178ba5162e3e5c7c4878d29262c5c9b88ba5005e010c6198d490312551c915879500f61e2ca7687970eba2d9c56c8e8b12da37244dd903129ba4cdc4fe9395206a4f9472791c713a237f48d2879304ea1e449768c5d16fa4e8c54d8fa121ba260c73194751f253e5e7cb90951306398ca3094751f2551865d287850e0e27f44b68dc90f1a01ec4dd903129ba4e5491591c70f1637f48d290dd25f648c489f94609f2f3e243c69493162e4dc45d280431a920624aa3922b0f2a01ec3c594ed0f2e1d74745878508ce2d9c56c896d1b9226ec81894dd266e27f49ca903527ca393c8e38dfd02f646943c88a9b15da4e8c7cb8e6328ea2a1c9818fab1d5644746748e9927ba4114938957f15c24e345528a8f1b8e48f27d5cd491f123a2c3c2848d24624e8c207879304ea1e3403d919b1fce537c7bd836d06de3c0c8d18f4b1f564a041348de7029247ca7cbcf890f1a524c58b9371174a00bc021807b2a8e3e5c0c4922b0f2a1e2ca7687970eba3a2c3c2870708ce2d9c56c896d1b9226ec81894dd266e27f49ca903527ca393c9d1840f238e37f48d290b10f2609d4a3c8ccf27263aac6ee8ecf1c0e43949408d572ac54e4e3c28467238e1e340bd91a50f2609d456c896d15361e44576919b1fce0db41b7926d2776078c543930327ba4114938957f15c24e345528a8f1b8e48f2a30d4611cb93e4e543896d0f0a2a6c3c88aed13fa371c80f923d239e2a3c82294b3a966503a86ec75d0f0a1c1c23391c712da333c9628e0715da371c91e91cf208a49c49518c3fa6ea3ee666d9106a58b4a6c6b38eb321ca3f4ca6c84d91cb94eee90693bb1fa9524ea768b670f2e4e8c7c4878d031201ecaa3878b081e48ac3ca8159238e37f48d2879313763174745896d0f0a27f46ec8d7d2106353c0d28dc7247a524c248848d1e06468c918955d23823d2ca338eab223a4b145d28fc123da3ee2962c793034a09d47d3896d1306407c5768ad91b9240c4a6e9337272a40d49f28e4f1536473c822878b0eba3c9c4e892c50f0a1c1c233878b081e1e4c13a87910cf230fc05e826d1f3638d46bc90dd1a8d30fe5768ad912da372481894dd266e4e5481a93e51c9e2a6c8e790450f161d743c2870708ce3c9c4e88b7d259a37049bd908526223cfca4d8a9128d230fa962c99526f64c449288ae115ea48b48258b172afd524e7c4878d1d16062491587950f2231743c98dd9238e01ec6fe878b1afa056484187850e0e119c9d1840f234a09d4a3c8f65199e4bc47558ddd1d9e381c87292791aae02a4ab1d5631bcd53b67c4878d0312551c91593a31d1601ec3c98dfd234a1e2c8e3879529da31744fe896d1b9226ec81894dd272a2b6499b903527ca393c0ac828b25de2e947508d49008600bc8c2834106923e8458b8b691c5605ec5be8a9b15da371c91e91cf208a49c482790271b9a40a48128b9d26324a2c8888b01047e010c0c487910cf2524c73151858f2606c41b0828b081e09d43c287911f5254e48cd8fe91c0e537c94d8d4308b643bc3859185258a3e4c9c98e629d432da43c981b106c238ac145840f0f1a471c8d2827515b225b43c28a9b0f222bb46ec8d7d2a963ea4a9c919b1fd2381c7508f251aa2371c79f923d2082473c5768e771e7e3dec2f890849d433814750918723fe4bc2977c3211bd64bbaa76c79306c20a2c7c4878d0312551c9158795238e01ec3c58dfd02f646943c892ed18ba3a2c3c293a30cf2119c9118d4926e2010c01794ed091a398c9188fe90682513c94d92431e063acc3519074a9db3e2474587850e0e119c145878d0f2a471c0c4807b1bfa46943c9827527461e4433c9479199e46e47d0834129da3e243c6807b23da14ec74290e505c60b846b38de71c0e3e6aa76c7590eb63f2c73387451cc6452c73f86490c8e351aa27c793036209d47038faf2927010c13a807b2502314405e80a70156030c69a91191d0a47b46418e671a8a09ac0a493eca8eb1e1424692310e0e119c3c8867921ce562ca3493b5234651d42c686ef1ed2524ca724fe98f260d8420795392336381ca6f8fe8a4471e1438384670f260d8420791c71bb235f4a9c8d4f25e2381c7f4d29b1e05551e3c58f890f1a1e4c084810d04ea01ec74587852746551c3cb87071fd20a7c8418d7d00c2488c053947a9fd33fa47c4878d02161e54aa387970eba3a2c3c2870708ce2d9c0c48c5d0f2604246ec8ba5021a09d43c8807b25da2b644b68dc9137640c49d1867915362bb44fe92c320d2513ca6e92df1b8e4e54a7a923d27ca473c7279045210a2c0466d94ed0a0a333a7f4ca87294e3e243c6810b0f2a551c3cb875d1d161e14383846716ce062462e8793021237645d2810d04ea2b644b68dc900f626ec8188a9b15da27f4a6e939527ca4c0c7278fe915b22a1ca5389fd12da37244dd90310eba1e343c994dd272a4f94727827500f62df454d8aed02be41a4a278dc725be48f48e78a8f208a42148788c3f1306407a7f4cf5129e23d4ca7b8fe902f605d46678f65193249dc1b7926d1c0e4f7493c9045017a02fc96f8cdb21093e963c2870708ce1e4c7b292f11bb63772978c793034a4bc4906919b2777) (ReplayFast.packedGroup 6 0x2e949d18791234a1e54911802f1a921e4c0d883611c562bb44fe92ed11f254144b68dc52a163c9c69b94e91baa4f9454d923d27be3d0c56c91cf208a26ec4e891c70eba1c1c2338b1716fa15e413a9479199e46e47d092c50eb21d6c703953f1f363ebc474911118ca4a2c6b7904f204e37348149025173a4e749358af515c24944ac093111fca4b349bd8983203d3e9657687911f1227f497688f92a0a25b46e2878d2a1634dca748dd527ca2a6c91e93df1e862b648e79045137605640ab91c70f2a1d7458b93a3081e1e4c085810d02ce04240af91e3174a37648418d4f1f4a140c28288e925be057c0b391c70eba103c2bc879304ea19e41b0954b1f5254e471e901722d249cc703836f238251ac21183c51b663d1c7a48d790a1e3e7484d84511aba444c89c87a4a8d73acc6a18c551da63974655875b227e51646b88f7b260e19648f6853b0b4651ac9298cef1d5a34d296fcb6724e255fc57095811222243c92c844d01a24b7c84251398e6a3f82877c78d02ae471c8e0840f0f22537c7818797234a3a848778d49227133c693b870708ce4a84a028cf10b163ccc6cf54d18cf2108c1e2941aa10b336c8424cad82b2471c6be90831f49421e755941999d2506282cd2cd26f5476e8d28ccf02b2471c3ae840f0f222bb46be908325e23aac88e8ce91e7e476c84250ada15a3eda799c3bd1e6641648438cad0be65342843ceb3210e345c6758d09252d329654d89bb11f25414818896d1b8a451c9ca8a8726062d9c3838467199e1d7456c950927ca393c4e28b7d081e1e4433c8aed194a32a421183c51e8e260c67380cb01a23b8c84391db259a4bd466d93b91ba60ff49ee9041151e416c7708cbb252e4fc29b1c7850cf2329c65483c509224d8ca0d52eda7464bb49998f891d161e143c887950f1654c48cf9230a5db493497653378bfa0d849398634991b099464651c18be647029ddc78508ce1c1c9dd52ed8f164bb47918f891d1625b46e4878d00f606244dd9031266e31745be8a9b0f222bb49d189fd198642c46fe922b234a05eca6e91c702b21e549ca9499206a4f94752879716d20a2c71592ef174a432c952915b1d0e4acc619802f1b8e48f49ef8f43208245d456b8275036209241209281254602f405580c31a6a381488c8f87252647fca9b8ca2a2b74e8c3c88f891d161e3403d818925da330c6fe91a52456471c3ca90cb0e924a9462e815929323a943cb828b25de2e947158b6912da37244dd903129ba4cdc4fe9395206a4f947918b7d15362bb471e915aa5673c8c5768dd922b72b5c727904122e9432e85a840f0f0a537c78190ca99874e8c9768f231f123a2c4b68dc90f1a01ec0c489bb206231745be878515da27f4085810d02122e943ca8cc30f2e2da41458e2b22b653c495984bf22162b5c58b8dc729ea451c4e2939527ca393c8209271209e409c6e69029204a2e7498c928b22224e1cabd52b38f223c8c4b68dc9137640c43c28a9b15da27f49b790cb254a1d24a4b8de515ae459c58b8e991b8e53d48a389c5207a4e54727904124e2413c8138dcd205240945ce9319251644449c3957aa1971e149b7938f0af2178420794df1ef6432c320863d27fe329c22d919722ca1d6c87d53ffa3464ffa8adcf231b9226ec818933715362bb44fe91c729ba4e5481a93e522b62b5c727904122eb3c8c5768b1724e2413c6e3923d239e44449459319173a40948018dcd0eba40a28adc791293215e42f086791bb20d848cd8f7b0c8218f42fe86090c0e3f848ad87590eb613b4872948d085e45d43d24cc3a5da1e443ca94990af217847c4878d021a4e8c207807b03123a2c3c2867908ce1c1c9a68cc31f123a2c4b692ed0f1a01ec0c487851b8e53d44fe89bb1b9240c48a3939527ca1e443ca949902162e94084810d1e46317454d8aed2746471c0ac815f1afa48f475293df0a0a3d0c82092b320e23e244fe93a30f1a3a2c4b6818918ba4bb4085810d02121e443ca8dc7247a3c8c57694f5137637248189147272a4f9454d93df1e8641047158f2315da26ec4b68dc920621e146e39147272a2a6c03d91c702b2057c6be89d10f225264752850525662b5c8e791110e7a459c3ae8ba51e4e2df48348f0f017a4b34a76507196ce3c8c57689bb12da372481887851b8e451c9ca8ad7239e4444825873d22ce1d742f08b7d20e225b46e490311b8e451c9ca91cf2222412c78780bd1b82413c8138b17248941c68388da3150e3a645478aa5271a2b8458b957e99873d44a78817b02ea4aec9a98cc31d4a333c7038d0123ae4d746a3947b078a35548a580bd018a02fc06184411bce136ca878f7b23da4b4c1458f84a9db25b46e490311b8e451c9ca91cf2222260c80f937b262249445708af51b5635bc82790271b9a40a48128b9d273a2c5c93550699c562b5c39e91c722ce1d742f08f2316fa2a6c57690711b462a1c74c8a8f154a4e345708af51b5635bc82790271b9a40a48128b9d273a2c5c93552b3937637248188dc7228e4e5454d93df21061cf48b3875d0f2215e45d28f2316fa19e457682751bb24acc8348a8725ea37045478aa5271a4c9c888954716ce412c82790271b9a40a48128b9d26322c5c9455547a69a1cf42bc85e106c2466c7bd863d0bfa18247f093b50eb6444c3498ed2a5db3e24745896d1b921e3403d81891376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343c8d09231078a3eda8b4d2ed11f254144b68dc51a6e1e543ae8b171e4e1e4456c8a9b15da3e244fe94e91baa48f4a8589bb27ca4f7c7a191cf208a260c771916916ce49c48dc88e90dfa41645d28f7ca3732bb43c88f8913fa4bb447c950512da37143c6950b1e4e34dca748dd527ca2a6c91e93df1e862b648e79045162e45a45b392710f261e543ae91b913063b8c0ab8e9f053e069411c816102ca3cbc4dd8fa5238e1c1c23393a3081e15e433c92f10a0614144748ff7053e069411c879113fa23e4a82896d1b8a542c69b94e91baa4f9454d923d27be3d0c4dd89d1238e1d743ad840f0af209d433c83c523a6425c6d98f471f2635e4a638ba51f8243b48f68fb7244e4b548558ce722713fde82c8ae12afe2e941908fc123da34a42f992311d6639746558d7119aa3fdc6b54cd5881e1e4433c84dd281a18c47518f471f6e335467691f69a531e443ad840f0af219e47478fcb0c6e1be43788d1f0e8a37c46f087a51a523db282cc9d124a2560482c9310a5e31e4c0d282390e0e119c13a91f1199e4bc47558ddd1da2381c8728fa70a7651f43268693260e399c26b918f246145a67c4878d02ae46e474f829f0f26069411c87950eba260c0b0808115da1e444fe92ed11f254144b68dc52a163c9c69b94e91baa4f9454d923d27be3d0c56c91cf208a26ec4e88fa502b22c5c5be93a30eb609d4715836122d2488caa58fa91c7a4bbca5685030a0a498c5d2890f11d256045708af5245a4a2c6b7904f204e37348149025173a4e74935944b160641743279356a3733e947c4878d02ae471c9d1840f0f221e542bc879304ea4bb433c91b91bfa4a54a689391091a356c5b38cad1bb200bc7cf8e0723823acc98b8fd30d46476c7f04d5b9f121e349d187910f2a4e447d291b91bfa1bf45d292ed11f225b44c18ee3031642c457689fd2a0a3714a858f271a6e53a46ea93e5153648f49ef8f4315b2473c82289bb13a205640ab91c70eba2c5c9388d5b2afe51d457051dba7ae3e72656c28b1fd14e467c4878d27461e443ca8fa5237237f4a68818b252a42c457689fd25da23e4a82896d1b8a542c69b94e91baa4f9454d923d27be3d0c56c91cf208a26ec0ac8157238e1c1c2338b17081e15e43c98679280a4e445b392711ab63d946568fa123b532b63c887951f4a46e49d1867908ce103c94a870725da50149c88b671f121e346fe90b102b2055c8e3875d15b21e4c7b28f67195a55e48569079064237ac17b8ea306060beca0d8f452386376c06a8ddd251a3f9a6adc7950eba2c5c5be875b1e4e2b643c992ed11f22bb47c489fd0a0614148c68ae115ea55fc9168ba525160c8414d8deb05ee4c6418190532672356c8158dcd20523bec5cc8b8516e249ac5808ea91605463647489d115364944ac0931124b23f94966956b26f54e467c4878d274637f4a68818b252a05640ab91c70eba1c1c20785790f2609d433c828b22d24bbc78b8fa10682376401791db0a0614146ed8f9d238249047598e851da64bec3ad91ed227e18dc31782d70e8a35c43d293911f21476e6ed92c49e2f1e4c1b091c71f5238f49398de919ee439473b8f16a3732bb43c88f8913fa4bb447c950512da3714a858f271a6e53a46ea93e5153648f49ef8f4315b2473c82289bb13a2471c3ca875d162e4e8c8d291b916ce49c48ed89831dc651d4570957f0dfa2e928edcaed0f223e244fe92ed11f254144b68dc50f1a542c7938d3729d237549f28a9b247a4f7c7a18ad9239e411458b91b916ce49c48d28fa5137627440ac81570f2a1d74383846716fa1e4ca3c8ccf2af2476c6ec90ad1bd64634474937519b6413c888928b26322e748158dcd20523bec5cc8b8516e249ac57a8ae124a2560498892591fca4b349bd8983203d476e7c4878d28f246e45b391a5238e1c1c23393a3081e1e443ca85790f2609d456c92ed215a476c21085f325323d2c37c86f128da346c68051db9f124e8c9768ad90f2a46948dc8b670f1a51e423387071f4a476c856832102b2055c6f582f705f6333c576879113fa23e4a82896d1b8a542c69b94e91baa4f9454d923d27be3d0c8e79045162e49c40bd90b11376471c3ae8b7d081e1e4c13a8eb3210e35f48c6937519b6413c888928b26322e748158dcd20523bec5cc8b8516e249ac57a8ae111d256044878d111fca0234946946d1fda3404755947ca8eb124454d879124a24c449bd899528ea553aabcc29b2159416692c8fe520b1421e6a7908725e142b63838467199e2bb43c889fd11f254144b68dc52a163c9c69b94e91baa4f9454d923d27be3d0c8e79045162e49c44dd89d10eba2df45d2957f15c24944988953f974a2bb43ac875b130654fc771911126f64a2ca7e90f4a3b72d9c8d28aed0f223e244fe92ed11f254144b68dc50f1a542c69b94e91baa4f9454d923d27be3d0c56c91cf208a05640ab91c72746103c3ca85790f2635241e28d7d23b606949788ba51d560c840ec928f05ee47b485651b99f121e340ae91a51f4a055c8e393a3081e1e443ca85790f2609d4976867906c206c414592231a9200bc8dc848d1fd248c41a0957908424a647a58f9b0dde3ebc6328c4b1a6a3a148f68c830c6e536c6a2864d22e555e624692310af23acc78193171fa614fc35192771d9e381cabc93d724f146e67c4878d02ae3e940ac828b25de) (ReplayFast.packedGroup 6 0x3d0c56c91cf208a49c482781570f264e8c0858109174a3764a4f94b38f2609d43cb8fa9137625b47158b6916fa2b6454d8aed204e37348149025173a4c64945911120662c0c57a864d04d22b849c588e92b0145a69d1840f0f2a1e4c3c88f890f1a45a407e81772966471c77f8f4f010201fca68908326ba525ca6f54b3a2d200d47c4878d02ee03f438384672746103c3c887950af21e4c13a92ed0cf252cc0ab81591ada12442468499092a125c91892431e5e020474f90831bb2353c37b86ef1fd23c0caae929b1e96519ca368eab1a3633f476a4d6d9e4e4bb447c95051f1245a43c689d1201e03f48a987950eba2c5c5be93a30f221d6c20785790f2609d456c867915362bb44fe815702b226ec81894dd272a40d49f28e4f1ada3cbc0b280811d3e260c6ec9083034a34b461a923d174a473c822911315da2b647c4878d2a0a26ec81894dd1e4e274480789fd272a40d49f28e4f1536473c8228ba50f26260c8a98b7d0f2238ac1b094812a7252b4703890f11d240649bd931124a22b8457a922d251635bc82790271b9a40a48128b9d273a49aca4d8f25246a517434e8ed2a2272d9c938957f15c24944988937b1e92444c28288e920322444487844d1ba2312c7dc511388ce444c2078911121e113404294ad1f4e3aac768918909ae42ca889c8e9203135b656c8f8922d21e340bb92ed11f254144dd903129ba3c9c4e8900f13fa4e5481a93e51c9e1e4c01a91530f2a2c5c9d18275226e3e7c7038d6d16ce444c3c6879129a2470475989bb0eba1c1c3ad840f1e4e15e447c950515362bb44fe829b174a3b4c97d8759130634b491e91cf208a49c4abf8ae124a24c449bd913f291a359c95485031c65444e6b68b671f121e349d187910f2a45a489b94d125da1e4c13a8177006a3e7c70391c11d662b6447c9505137640c4a6e8f2713a2403c4fe9395206a4f94727815902ae454c3ae8707162e1d6c2bc8a9b15da30d45d28ed325f6260c3ac8d2d247a473c82292712afe2b84928931126f6444c474901912224cf4a4691391a09444e9d188f91ace444c99e88e9203152ce7c4878d02ee03f43ae93a3081e19e477f8f4f1e5e020403f8f0129a2420c663949728564aa4a5985f30bea439475994f728f93b566a391911da9490e248848d2462119c3c8875b081e15e433c92951f3e381c8e092431ace3c947818eb30e6a1ce427884ed0a7e42647668d470e320f0c8748d951f7d3d265be8aed1e92331c7518e63028230fa89fc8f9267a23a480c4d6d9f121e349d187910f2a45a489b94d125da1e4c13a8177006a03f494a8f9f1c0e4704759806315b223e4a8289bb2062537479389d1201e27f49ca903527ca393c0ac815722a61d743838b1716fa2a6c5768e2b0516520418892ef1ada2e9497d8983227e34b491e91cf208a3c5c1a0823f160244449458d6f209e409c6e69029204a2e749ce926b15ea2b849c68aa5151e2a1cac58e5d1ae232148ae95069e2f0a2c3c98361081e19e48cd8f17255232d466393d7238545a63ca93a3081e1e4c97687910cf23e243c691691a1e3cbc04087c500fe420ca4b94e315b23e244fe92ed11f254144b68dc50f1a343c04087950eba1e4c03f950b1a6e53749ca93e51c9e4e8c207879122d2420ca4b94df13063b8c58b8f2715362bb49ae94d111d23174915910b021626ec5b38ba5138a4e1c8e79059208a503aa71d4e3092235dc2468f4f246251d2a71c79322d23e243c68d0f010201fc84194971e5e4e8c20792ed0f2219e4a718fa11bb248cc7808c5ca9c73e249d187910cf24bb43c9840f0f2a1d748b48d0f1e5e1e34040807f2106525ca5987c50e0e119ca7b94e31f124e8c3c8867925da1e4c20787950eba45a46878f2f0f1a020403f9083292e52cc5b38b1715da2b644fe88f92a0a25b46e2950b1a6e53749ca93e51c9e2a6c4dd89c5270e473c822927113063b8c793810b174a55fca908ae0a9c73d3c78094d12552501491990e50be6538aa90c8e920b152ce1b0910b270a31747d094759e0248ca687d16925da23e4a82896d1b8a34dc3ca875d0e0e119c58b93a3081e2b643c987910cf22a6c5768f8913fa3fc48d289bb228e54244e2939527ca393c68784911aee12344c1922b1c2227449c38ee3239e41148dc9475097a4d74ac594df150e525c547828b053652caa3ac48d092248c43ae8b17081e3c9c3c8867915da51d4a904d0f95b24bb447c950512da371469b8f8913fa45a44dd9509228e4e549f28e4f138a1e543ae8b172746103c3c8879315362bb43c68d0f097a12ec67882390476478c4e893872456473ca68904526ba562ca6f8a87292e2a3c4c1828b05363b8ca594cf19a1e45a47c48ff1234a119c3838f650f1a1e543ae93a3081e1e442bc879304ea4bb433c89fd29ee4e1493b83611c0e3e6c6788423078a4d8c84b8ca52456042c5d24cf1a34a4d7467884db29bd46e666990db1ed152ce5b38ba52965343e8b48f891fe246943838467199e1e3456c92ed11f254144b68dc51a6e27f44dd9509228e4e549f28e4f138a1e543ae8b172746103c79387910f2619e454d8aed1a1e3e8411c823b23c64e1c91591cf208a4634a90cae115ea48b49458d6f2856525c145829b16ce5482a15d42b2551343e3ae840f0f2215e433c94f7270a3b3c1b090e50a7651f484a8693292e)) (q (ReplayFast.packedGroup 6 0x15e42f09499271e1d6c3ac8f031ea24c7c7a8879122d24d349d18795271e3c0c3ac875d293217842bc87070e7a119c9268f271e464bb447c950515362bb47c489fd0f1a471c0ab815913a226ec807903129ba4e5481a93e527c6454c0bb80352ade2e9458b911f0102408c91c9083150e260c9818d2d247a3d0c5479041154a3ad498e8ad71bb2551c6538eb324b94f8e7c4878d25da23e4a8289bb2062537479389d1201e27f49ca903527ca45a423391c722ca1cf48b3815902ae3d443ca87590eba4e8c3c8875b271e52642f08579269a49342078f230cf22a6c576896d27c637148d2923d27be3d0c8c690411baa3cbc0409239210619749b08deb0df21bc48c58ce5299e3b529b0cb170f223c8c54d8ba526c14c7e9158f0129a24d746a18eb31c0232ac6b8931f280a331c7978efea63f103c33c942b1a8e4c7c9528745279245ec8f692191da5447e23391650e7a459c9a693a3271e3c0c3ad85e10af2103c33c8f890f1a37f494a911f29a2350c7598cab1da6351c78883c31d2e3d146778f0e9bab3c0c383840f0cf21e346fe929529a250146a18eb329d332ac6a34f518f2245a49d187950eb21d743ad94990bc215e4383924d1e4e4bb47c4878d021603f408387d702123d4447c950512da371469b8ba50eb21d749268f2315361e4457689fd0f1a471c0ac94e91baa48f4a85908313764f949ef8f4320822c5c8c693609ea32c5c4748f511f121e343eb80fd0af2058c73c4f519ea2408c03f9239150e420c4c194a729222b5c4dd92ed11f23e243c680fd12da3b8ca828dc51a6e042c5d291691e462a6c57689fd228e4e549f28e4f2082536a9ccd3992639536e6e295051a6e451c9ca89c5270e416498e54918bc2525c2fe8f7aa6c34c7456b8dd90e7a459c9a6938f1e0652642f085790e0e119c20786792a8e329c6a18eb3195649d46a386030c2a50149b08634a63b2df457691cf22224a2c6b78ae115ea4c728c6cf272319329e2f08ca70846474c9da94910c223f7a88fd2951f3a447c9eb8fe0a2d31e2c3c887950af24e8c33c840f22d24ccc2a1871d21e654c43a6923129b6468487293bea2d349349d1840f0f221e542bc879325da19e47c4878d22d21e1407e81772a062b647c489fd25da23e4a8291690f0a1e340bb896f1b8a542c69b94dd272a4f9472789d10f264bac01a80fd22a62c5c793879504ea2a6c57692ab02ae05648e789bb208a55bc5d2948d010237644c18ee326f64c449288ae115ea48b49458d6f29021e143c9875d2afe2d9c84e8e3d06de5472a40c79728de5204aa59150a91b45a43c280351f121e340bb80fd0f2609d47cf8063291a1e543c892ed1f121e348b4878502ae0564ab78ba515da2b644fe88f92a0a25bc6e2950b1a6e53749ca93e51c9e2a6c95591cf208a26ec4e89153162e3c9c3ae958327463e243c6878501fa05dc94a9137238e00d43c98275051645ac79e909d1e2e0adc095834105ad560e4c18b671dc649c4ac1957ea91b1e5ca37948122a1540e77f8f4f1e5e020403f94b31e0253448418797198e525c3ae94df1c924d746f4942b21ca17cc2fa92312a0614ec8d08eb329ee18c46f08d170c8e1c0ca4651698f2a1e4c97687911f121e348b487971ada03f4646879705161e4c1888f0b022e06c41b08f8d1f121e347fd92eb006a03f413a900302ca02046ec949f266238f2801cf890f1a05dc89b818b24823e72646d4b31dfd35b68b4879705164e8c20787950f264bb43c886791ada525ca6f94b3191a400c248848d1c224d7491891a3246532369d1840f0f221e543c991690f2e0a2c6b6949729be09d497686791f121e347f891a502ea400c9158e11031653449ae8cf7191a3e84a15923319a6436c7eb91a2991b1e4c3cb828b292e0d849c2954b1f5217c46468f7aa6634cc491b54b3a746103c145949729be19e47c4878d1e5e0204a598d4d18ba3c04a688cc726ba48c4a1554b385160d846ec945aa0073e243c687950f26041c084875d221535b697688f92a0a25b46e28d3722d21e5c1458e2b16d22c5c5be8f270f221e5456c8a9b15da3e244fe878d02ae0564a748dd5247a542c4dd93e527be3d0c8e7904524e2413c6b6816725de260c5d28ee311d241645708af5245a4a2c98c8b9d204a400c6e6875d205135b65be91690f2e38ac5b48b1715da1e447c489fd25da23e4a82896d1b8a1e34a858d3729d237549f28a9b247a4f7c7a18ad9239e4114938904f137605640ab828b0f260d8413a93a31ada4bbc5d294b30692409c6e69029204a2e7498c928b222240cc5808b0315ea08fc3268d8115c24e2c4749580a96745a46b694b30f2e3e243c6815702b20a2c9778ba50f2227f497688f92a0a25b46e2950b1a6e53a46ea93e5153648f49ef8f430f2a4e8c6a494d11d4237f2a59c7971f121e340ab815905164bbc5d290b116fa38ac5b48b1715da1e444fe92ed11f254144b68dc52a1634dca748dd527ca2a6c91e93df1e862b648e7904524e2413c8e3879306c24e8c207879504ea19e4939954b1f5252cc3cb95391c0e1e4c13a8fa906c21e349398157238e0a2c0d891a502ba3a8404990ef230a311c64554b39bfa4a540c58cf7191a18d42f894b29adb2df48b487971c562da458b8aed0f223e244fe92ed11f254144b68dc50f1a542c69b94e91baa4f9454d923d27be) (ReplayFast.packedGroup 6 0x4a846988ccf299a440c1da8e351a5e4b145d283210de24ddc3a292a50f0a1c2c2338ccf0f22159c6f88dd927921e14255942d1c3a469a9e4d4e507e233acac58e6725c647b49735103a9b23dec4b687910f1e371c91e878d0f8a05748d2878508ce2bb456c8a9b1e362a144fe8f27137627446dd903f207a393c6e4903129ba4e549a790450e16471c207875b0eb21d7492685670cf24a846988ccf299a0ed48728d2f258a3f8c5d28ceb19ea1bc488150d995da2bd49168ad915361e443c78f1b150a36ec81f903d1c9e41149458d6f16fa1bf44c18ba5203e3bbe9929519273955167c489fd0f1a26ec4b68dc9206253749ca8a9b0f2245a43c78f1b150a3c9c4e88dbb207e40f43ca875d249a042c08687d702ce2e94aa28aed15b22a6c3c8878f1e362a144fe8f27137627446dd903f207a393c4b68dc9206253749ca934f208a1d6c3ac875d249a371c91e94cd162e34baaa2cb17278a371c91e54cd8f0a1c2c5808b03299a53ec38c85bb0dbe55126d7c78508ce1c2c8f88ccf1b5e0ed470392c4a7771e1438591c7081e1e4c1b081a923364eec9068f7b0a06192ca7d9459299e1c642dd9544a05740ac777536f8cf24b643c7870b081e159c9b790d907ea45249e484f11f8e190c8b3844329d63f7495287450e9647b439d936d1c3a3a1438c90d705ca126c7e853df85160d1c5b3957e9a5f2a6c6974fb7881e1e445808b030c4a188c32692a921ca3b5c1e18fb6a65b2e94145834716ce49c4abf8ae12ae648f44c18d2ca5db49c47214d2faae64c7271ac7910f1e159c873935d1d9e4474674953509e613b48728db50e3e1c6471a86471a5d4c965be90532afe409c5b393251b9945a69d1879122d24bb489a878aa5db4bb43c553e5a71a3d4698c8e5b95c22e7457a902b24d637345b88e5aa5db4e8c2078f2722d23c8c97688f92a0a1e4433c8a9b15da3e244fe878d249a3d443c2896f22a603f46e28d372a162744a6e939527ca1e542bc85e129324e3c3ae932d25da45a49268f510f2a1d742f087910af23e244fe88f92a0a1e143c6896f1b8a542c69b94dd272a4f944e891532746103c7938f230cf22a6c57692ab02ae05649ef8f432ade26ec8208ba525d602048119239162e2a1c4c18a8f275a2a9475a926f15c6444457a928b24d635bc816957f263a2d9c99b8ad6a5d749347a887851f121e340ab81592ade2e948b48f2315da1e444fe92ed11f254140bb896f1b8a542c69b94dd272a4f9454d92ab27be3d0c82089bb238e1e543ae93a3271e52644e8803501fa454c2078f270cf23a2494a94d1162e4bac39e934d1a86260c22f8ee326f64c44928931d1bb62b5a996ceff24563cbc040902300fe48e458b8f0129a2420c5439491198e260c56b90e51dc6393c9be9041270e2a3c8e78aa522224a2c6b7932d0f1a1e1477f807f0102420c9158f01269a4d746a192331c8e37a46a694571ae24e6c63e9373059d4cb63cb932d25de26ec5d293ad1d6a4cfa99bcdd9266d376e6ed906d27ae3f7a7a8d24d2746103c8b492ed0f2219e47c4878d1ea21e5c14587950af217843ae930f231a48ac78094d11b1e00d477f8ffb06223cbc040902300fe35048eb8d4f034e4d747cc923318fe515a6c7cf890f1a4e8c3c88795249a4c3c7a8875d231a48aca689169271e52642f085790f2e0a2c7158b69081e2df479192ed11f2541433c8aed13fa25b46e28d371b1e2c5c82c902300fe48e4a598a8715ae260c771957b174a1be49778d4d1a864c5c2fc8d08a0b345a49d188e9162e4bb447c9505249a3e244fe87950eba3d443cb896d1b8a363c3c6930f231a48ac69b94dd272a4f943c894d1051638ac5b48f2716fa3c8c54d8aed2a4e26ec4e2938727be3d0c8209271209e432ca4b8ad7239e44449459319173a40ac6e690291df645bc5b8926b15ea2b8482c89831dc5432e20794df26ba432a8c6d1690f2e2da479192ed11f22bb47c4878d021603f40838109174a25b48858ad7162e4632abdca9b29ba4e549f293031c9e4104938904f204e37348149025173a4c6494591112af648fc9ee518daa0a3e244fe8dc51b1e34dc7158b7d1376451c4e2939527ca393c8209271209e409c6e69029204a2e7498c928b22224e1cabd530f8f2a1d743c891690bc215e47a8879705162da492693a3081e3c9c79192ed11f2541433c8a9b15da3e244fe878d02ae05644e889bb201e40c4a6e9395206a4f949878f890f1a4bb447c9505137640c4a6e8f2713a2403c4fe9395206a4f943ca875d1ea21e5c7158b69249a2df48b48f2315361e44576810b01fa2e944b68dc5247a4f7c7a1904123194c3e9778ba5261e454c01a8311162e4bac797902324723a7c8eb8a87034e260c9818f991a5a31fc91e93371e862a3c56b9041154a54ac9388eb5186d4c3e47c9505137640c4a6e8f2713a2403c4fe9395206a4f943ae8e2b249a2df47918a9b0f222bb44b68dc5247a4f7c7a1904123194bae7c4878d22a61e5c0ac815705164bbc5d29505137640c4a6e8f2713a2403c4fe9395206a4f947158b6916fa2bb4744818b25d62b5c727904124e2413c8138dcd205240945ce931925164444abd923d130634b2975c797062200d40bb828b25d641b4920930ea31b2c5c938918d209e49bc9914f51a49a4e8c207916925da1e4433c8f890f1a119c383934d0f2a))) (q (q (ReplayFast.packedGroup 6 0x40ac77d916f16e254644c19018a0cf2b645768ee32a322dc45c2906729f22e62996d34f2ae62b845768af5245a4a2c6b7957f1a5e2d9c9f58cda9a532bb456c8a9b0f2245a43c78f1b150a3e244fe8f27137627446dd903f207a393c6988e8b11f2541481894dd272a4d3c82291530f2a1d7492693a3162e23a4aa2923d2ae62b8465a8d2905364cb2694cad922d23e244fe878d137634c474588f92a0a40c4a6e9395269e1e3c8a993a30f221e543c991c702b2551491e957315c22bb457a922d15363c6c5428f2713a236ec81f903d1c9e411458b928b1ade119c0bb80fd02ae103c3ad87590eba49345be86791a524e8c3c891690f1e1e543c991c71f121e340ac8d31162e2bb456c8a9b1e362a144fe8f27137627446dd903f207a393c74588f92a0a40c4a6e9395269e41140bb80fd22a6055c3ad87590eba49342b391631c3a0d046ec8239010200b492492951e5a062c87192411602260c7428d2d23da48f46978ba50de2485c6f08d711dae3e42694cb672afe4c645d2905326720c8437c86f1215240ac77d8d291e3a1d1487e8df11bb208e4040802d24923cb4871818b160249ac5b88b8517324ba40679374a1fb119c3c787050eb61d642b38d172aca3db48728503093a340c7f090fd1cc219546714cb595da2bd49168ad915361e443c78f1b150a36ec81f903d1c9e41149458d6f16fa159c33c8cb3196a44ec7c086f1130640645d28eee9e3b103ca6c8f1c9a531c143c68177081e1e442b386791e02142474790c50cbe08e469491ed0a76439489e92a50e8a37c416c93790f4944f67f194631ae23a8c62682d5227a40046705545aa0a260c69650e3847a08fc7cf4e1d8f260d843828f890f1a05dc07e93a3081e159c33c8e3d23363deca6c942b21ca3a3c8628fe31bd2197c0d48509241a193c73b94591c3a33d4a6790e29a631e4c69887971c562da4aa28aed15b22a6c3c891690f1e3c6c5428f8913fa3c9c4dd89d11b7640fc81e8e4f12da372481894dd272a4d3c82287950eba49345be93a3209627f44dd896d1b9240c4a6e939515361e443c78f1b150a3c9c4e88dbb207e40f43ae924d2a761bf45d294e4aa7746943cb8e2b16d22bb456c8a9b0f221e3c78d8a8513fa3c9c4dd89d11b7640fc81e8e4f12da372481894dd272a4d3c822875b0eb21d749268b7d0ace19e458b9271209e371c91e9573278a2b845d28af50de248b489d928b2a7644ca825d14311f2371491e957315c22bd4916904b209e2c5c94588e926322e748158efb22de2dc4935951916022c0c6df82692b19539658b93c51b8e48f2899d31924d644ca698d54515da2b6454d879122d21e3c78d8a851f1227f479389bb13a236ec81f903d1c9e25b46e4903129ba4e549a790450f0a471c3ca875b0eb21d749268b7d0ace4e8c33c8b171a6217cc2f785f50cb23c0c4c188e9203e371c91e957315c22bd4916951925164e746b79053264a2e94190829b0df21bc489d94e527461e4433c913b08ce3e243c691c7081e4694a9a94d50e6a37c4a4484c71bd23f8c284940d1c3a3ed2a72d14311f247ac9188cab1e7e53947f2901316e62e145cf902b1df64b9c75b4d31962e55145768ad915361e448b4878f1e362a147c489fd1e4e26ec4e88dbb207e40f4727896d1b9240c4a6e9395269e41143c2924d1a62450c47c8dc5247a55cc5708af5245a4a2c6b78d3305160a6c7214d33a2d21e3c3c2870b08ce3e244fe93a3249a1e54793878d13a226ec4b68ad91b9240c4a6e9395269e1e44aa28d31228623e46e2923d2ae62b846998b170eba4362699caed15ea48b454d8f1b150a36ec81f903d1c9e411458b928b1ade055c8e3840f0f261d6c3ac875d16fa159c33c8d331b164a943a28dd91a92020494a9405258a140c70e8983203e54649ce9325174a1bc46f0910123da4394a429218a58b1e3c3c890e7162e1e1420785670cf24b146d790932a7641cc69793b51b6a2e949718ceb2845362e56c91691f1227f43c689bb12da372481894dd272a4d3c92695451a62450c47c8dc5247a55cc5708aed15ea48b454d87910f1e3c6c5428f2713a236ec81f903d1c9e411458b928b1ade1e14233870b238e1e4c3ca875b0eb21d745be8567274619e44748d33254a1d146f88e3d16ce390c98c93390df21bc4829902b1a2e3db489d8efb1b16140c70e8de1130647b4314901f1d0a2c0ca8c900105e62dc4a39938b20394b9ea7e8b98a847508c9734d338f1e1e14385846711d22b644dd896d1b9240c4a6e9395269e2bb457a922d15361e4478d8a851e4e27446dd903f207a393c8228b17251635bc207875b0eba2df42b386791ef653647b385031a6632cc96d913b1f021bc49e98e2b1c8534ce31791ed15b2372481894dd272a4d3c5768af5245a2a6c3c8878f1e362a1479389d11b7640fc81e8e4f208a2c5c9458d6f16fa159ca1590e51d1e3f6c7f189831ae2407ca8c939d264a2e9419086f90de2503462682d51d46400489e85bb0b0a34ca7b3d4d91ef61e14233870b081e47c46678f67076a43949628fe319d65552698cb170f0a119caa28aed15b22a6c3c891690f1e3c6c5428f8913fa3c9c3c689bb13a236ec81f903d1c9e25b46e4903129ba4e549a790450e16055c8e393a3081e1e4c3ca875b0eb21d7492685670cf246940ae87c51b8e48f4ab98ae121b2) (ReplayFast.packedGroup 6 0x2b8498c93d120a64c4481394fd260930e654e8aa51872055c3c98dd915b21e143c5875d12da3c9c4dd89d102b22bb47158e3903520d84952920d1ef653641348eb929424c449bd8983203d30e65b392712afe2b848e6938d262230e4abe8fb929fb25b44dd89d129fa4dec4c1901ea79f2b8457a93cf2649491e5be957f25162b8498c93d120a6409c9888dcd1b9640a448890251ba22e7265cd1cd271a32e49885105a20a1e2aa4ec78524ea52749234fe786da3f9c64e8e84a17f4a5485f54dfa9be4d74a155169a7461e4433c91690f1e159c698933321e61e543c5840f2a621d3476b94109cdf499c9a08dd10f4a14247374dc39b8640aa8f5c42323d5516625e84bb26ba3c0c1e294409fb7103c8cd920d1ef63f6c2849458a47337c47b35105897e4412698c79122d21e3c2b393a30cf23e243c687951a6219842f09239228a3a2c7448f010f16103c85a913b0b7a436c37590d6a16b1e448b48d310f2a1e3c33085e1249a3e243c685672472451407e8e891e024e8ca688eff238e42d49a6879705163c6c54d8a8513fa3a2c47c9505137640c46de903f207a53749ca878b2932103c0bb875b0eb21d7433c8f1d21ca4a943a28e471ae239849558b171cae4f145d283210df21bb490c943523da3b746c1846d242939863c7870b26de140c24e8e60a69b1e3c2b3873d0e0a14a485d8eb3219e4da476e51458f161e448b48d310f0a45143c7870b0f2a19847c4878d0ace178491c875b0eb249349d18679271e4d343cb828b285e3e244b6878527461e448b487951a624e3c9a687970516471c2f0878d26de371c91e89fd1b9226ec81894dd272a2a6c3c78f1b150a3c9c4e8900f207e40f428191a52932103c330856724721d6c3ac875d249a19e48728b17278a2e9408586f11d1e4a54a158e471bd21d146b893ab243150be7f891a526de12eca57853f1cce360c37b9406a28b1e3c2b39144a69b17843c786610ace1cf49a68529285e3acc98b90cf26ba32ac9054d318f161e4c3ca924d22d24e8c3c886791f121e342078d31232e3a2c07e922b1dfe3c04a688f2f010201fca598cc721061e5ca4b94df26ba48cc67b90d10ca636d28cbcd312746103c3c987950eba49343c891690f1e159c33c8f890f1a1e1438591970be617bc2fa86530cb23c0c9c292ed23d63aac1b0922b24624d743cb8f010312116c3498cab198e32fc90190e519c63f828cbd1690f1e1e143858d312746103c3c98795249a1e4433c8f890f1a465c4b68dc922d21e3c3c2870b1a624e8c2078ad90f261e5492687911e362a1433c8a9b15da3e244fe878d21ce119c58b8dc71a6e36f481f903d1c9e4bb49158f0103125344a6e88f926ba4e549a790452ae625b43c28aed13fa0a2c14d8b6724e226ec7215573a92e55128cbc7970516525ca6f92ed24563c040c494d129664d74a93942b246610848cb5545a85648cca02848d23454bb656c8a9b0f2245a43c78f1b150a3e244fe896d1b924e8c3ca8dc71a6e36f481f903d1c9e2c5c3c28d310f261d74926867915da1e34085810d020e04246ec910b16ce26ec96191471fe24e5403d934f11f241149764d319e4e2b643c987950eba49345be879122d21e3c2b38f1b150a2a6c57693a31f1227f43c691c713a226ec6dd903f207a393c69891531d1603f447c9505206253749ca934f208a551458b89831a5a48f4ab98ae115ea48b49458d6f1f6e2b648b48f8913fa1e344dd8d311d1623e4a82903129ba4e549a791530f221e54aa28659130634b491e957315c22bb457a922d15361e3c78d8a851e4e27446dd903f207a393c8228b17251635bc329817701fa471c3ad87590eba49345be8567274619e4a8c878f0e0a17d42f785f30f22159c78191eb24623acc9718cab22622b649a7957315c22bb457a922d251635bc07e840f0f262df43c8878f0ace19e479f8db51a5e49ac6a984f1174a4e74190905329162d9c5b89339170a40ac77d8b9926ea37440a0955f1e8d54664b78ee326f65464988939d2496414c992905d174a1bc489d906116ce2dc499c8b85288a40aa7dbc79716d251bc9e28e2b26322e948278b9d0de240ac77d916f16e249ac581925b1f6e188c8408e631d463852a22cefb20c72e6483191552889418671593eb173a336c81590611df62dcc8b75131876e16f4795548b85360c846b8840f1c7a522c6f492a922623352aa2caed15b22a6c3c891690f1e3c6c5428f8913fa3c9c4dd89d11b7640fc81e8e4f1a623a2c47c9505206253749ca934f208a454c3c987950eba49345be954515da2b6454d879122d21e3c78d8a851f1227f4793878d137627446dd903f207a393c6988e8b11f2541481894dd272a4d3c822817701fa1e543ae924d274634a4955957315c22c5c4748cb5265a2e9414d9169249a1e543ae8ad91f121e3469880fd02ee27f44dd8e8b11f2541481894dd272a2bb454d87910f1e3c6c5428f2713a236ec81f903d1c9e4d3c8228d2925561d643ad896f2ae62b8457a922d162e4e8c4748cb5265a2e949458d6f22a62df483383211f121e340bb80fd02b2055c8e387931c3a35cc18083411bb208e46228c4923de3dfc924812b22b9419e5b3931920a64ce48158efb1306419aaa2c79716d251bc715828b162e49c4474904f2a8a48f4ab993c515c22e9457a8e19245a446c9459319173a)) (q (ReplayFast.packedGroup 6 0x6fc7048f291e4e27441948ff928a22d9c93893af0e7a4e3c207846722ce45948e953af92de4aac63a8a8f2a86446cabf8dcb275d49fe8b4950d1f121e340ac8c2f210654bca478ba51d1623e40bb915302ae55b43c98f2315da2b5c9e18a87294e27f44dd93a30f2a54a4474902f206253749ca91e51c9e410458b878b0eba06fc2078f2713a20ca45be929524fe0d0496582cf1ae238ec4c193a11a5a406491e937b151e550c98891111dea4a2c83b8deea4ff54bc7c491692a1a1e340ac8c2f2106523c5d28e8b11f200d40bb81572ada1e4c7918aed15ae4f0c54394a713fa26ec9d187952a5223a4817903129ba4e548f28e4f20822c5c39e878b0eba17847048f2713a23fe4a28927f16ce429c9388e690c7e4e2c6c6923d151e550cabf8ae127b6558475f95109bdf35bc9e74ebf93064062a97cf890f1a055c0ac91692ada1e4c7918aed15ae54349e18a87294e27f44dd93a30f2a471c6179529205e40c4a6e939523ca393c8208b170e7a1e2c3ae938f0bc206fc6a790831c12103c79389d10ce60ca45be878512da3c0c383846722ce45946e3923d151e550c888928b1ade54bc79793b10cba198c8e98341059e0b646b892b725c63d5c9ff91ad0eb6260c932901f26f64c4477a907715c22bd4935939d264a2e94a6586f91d7d54be3c284671f121e340ab815922d255b43c991c70f16459439e91672a1a1c1c3ca93a3271e54a46a78f03185e4f0c2f081bf2106382420783292a5e0d0419f8c79059e0b646b892b725c64ed47ab93ff1b321d6c6f78d5d217e1e3415882df1e2a3e646b0821d1af243849508dfca17f42fcac7860b27cd54be6a78ff924fe429c85f51d38ce617849d886630cba119c3838d4f1e061cf47fc927f214e4fd47ac927521a63acc3ad91d3263542fe39e878b271e178420786730f0a3c0c383846722ce49d49fa8f590d26434c68093ff234a42fc6a353c39f121e340ab815922d255b43c9873d0f2a1784a9481bf1a9e30bc84193a30e0a14a4a57845f0d264f0c3588ff905ca0d04742550d91d23e249d18b7d0f2a1e3408680fd02162e94a868b690f2e38ac57691690f163c9c4fe89bb12da372481894dd272a27446dd90352a5e1e3c542949f0fae04240b3815923c6420c8fd85e10f260d842fa81a9241a40cc54e8e3906de479456c8e4f253e405c58b8dc7247a2a3caa194b1208a3ae492d92591f86317c6319311221e372c13c8ab11d8a23e40fe81fb27d940ce4dd896d1b9240c4a6e878b1e4e27446dd89fd272a40d48f285e115b2393c58b878515da371c91e8a8f2a864114938904f204e37348149025173a4c64945911120662c0c92d8af50ca2193457092cd2ac24dec4c1901ea3f719cc3c7856f0f0a1c2ca4f878d137625b46e4903129ba1e2c79389d11b7627f49ca9035150a479458b8ba502ae471c57691fb1e4619846e3923d151e34fc99a904124e2413c8138dcd205240945ce931925164444aa18ad71bb248d28fdd49f0f1a26ec4b68dc9206253743c58f2713a236ec4fe9395206a479458b8ba502ae2bb43c98ad91bb206a41b08e4f241a466c8fd878b23363dec7e5920d0f0a1c2c20791c70eb616942cf875929f613bc7ed8fe3095a33e47e851fb9ef62a746e3826d247a52c291ac36123363dec8a486070c06182491a91faaa5f38ac58b878d02b2478c0df8109210603f44b6810b174a1f5c4dd89d102ae0ca45be89fd2ada54bc7fc8ad71e460d241a082cf1b8e04a491e8983132a4a9c80f937b1c9e4c448208a9124e254f4883550d962e3e243c689bb01fa25b46e4903129ba1e2c79389d11b7627f49ca903502b2478c08490830f0a042c5d2810d02ae1e545be916915da4e8c3ae950d0bc217cc3c98ad92ada53843c78a8523ca260c7278dc7203e48f45479543208a3702a86cf890f1a042c07e87850e0e05648f18d4f174a059c08487d7021a4e8c3c5840f238e1e5433991692a1a3e243c680fd0f0a119c3ca810b0f161d7458b89bb12da372481894dd1e4e27446dd89fd272a40d48b4815923c606fc6a7810921062e940af8167021a055c8e3832916fa2bb49d18f291c1255b43c98ad71e461cf48b28dc7247a4a9c727904123ae1e4c2949421295e1d643ad8693262a3154693912aa3af2a1c547954322224a2c6b791d706820b3c0948983132a407c9bd93111dea4e349e751d78e7a4e3c23387070eba353c20786731ff249fc5b390a72afe4fd493a8f5915c23acc34990d327b6108c1e293ff21ca475c8af8db2aa1b1e3c2b78c390e7a543433094af1ca6459c8da8f0529d1370688b8a9d154a3704a398c8122ae43c49a8938d263937069bd931127a24c745808b0324b63ae43288dc0a22f1e3c2f087930bea17cc383840f238e47ac88b92311d66194c2d085a519564af4795929d254a0ce41db958498731e344dd896d1b9240c4a6e878b1e4e27446dd89fd272a40d454291e51b8e48f45478d3f266a1d7458b8b7d15da2b64aa1904518722bb43c689bb12da372481894dd0f163c9c4e88dbb13fa4e5481a8a8523ca1e3c6e3923d151e34fc99a8ad92a8641143ac875d162e05648418b7d0eb653343c6878b0eb6055c3c98dd90ade1d746a7878502b2471c71c81a906c24a949068f670a0a4eec83987850e164ed47bd8693195653eaa66d4cd16ce4444938957f2516) (q (ReplayFast.packedGroup 6 0x31d49528e3d16ce49c4abf8ae127a24c44ab5937a98eb1e4c9d1878b081e471c3ca867322d20ca47e58f7b1e3a3c6467b91ed21d2436c16782d518ea3d7c19c917d24355536771937b26224f445708af5245a4fae9458d6f2afe4c945b3939d27d655329ccca9d27313cae5d28f891d1654a43c787050f2a15bc9d1878b081e19ccac883b721d2331c32a8f2aab232d9c7c489fd0f1a26ec74588f92a0a40c4a6e93952a1a54a43c787050f2a45a43c5875d0ade4e8c2078f27238e19cc1949591195e147c8478fd324ea3d8c8f694fd1a0635c467792531e8a40040a0955eab2326ec4e88dbb13fa2a1481f91e51c9e3a2c47c950522a61e2c8e38aed2b221e2c8e38d431956260c8ee9570ab23350c9bd8cab13064c4479f8d2d208248f49388a8f2a865642a06c4211e96464c8de50cd962e1e543ad87951f1245a4a94878f0eb22b643c58f27137627446dd89fd150a40fc74588f92a0a40c4a6e939523ca393c5d291530e0a1d743c991c706522bb49d19463254a1d148cd8e3d06be0d6c5b38d5d1b1a48f45479543208a49c4abf8ae127a24c449bd89832031518e3c787590ade1e2c20786731f96518c91990cd19ee50c432a8edaa61745a47c4878d1afa01146a4950d216254a43c787050f2a1e2c3ae8ad90f263c9c4dd89d11b7627f4542903f2746103c8e3867306522bb43c2896d08ce1d646e4903129ba4e548f28e4f162e4c2c2f985ef24623acc7818e01195623a46b8940d1b8e534c7ca923d03120574547954311f250148228f3f22224a2c6b793df0f1e1d642b7875b0f1e50c487285250ca644829efd2a927be1d2caca829b16ce2e9492353df83164aa46f8919b2b2a4c847b68fe106b6325c8008e072356313a985cb1715b23e243c6878b1e4e26ec4e88dbb13fa54a4542903f12da372481894dd272a479472787950eb21d743c98aed274623a46e3923d151e550c8228e6b254a1d2c71e8b6724e24c2c14d8ba527be2b849e893111966062447c92471b9645048884cb39f1227f43c6878b1e4e54a4542896d274645a43c7950d0f2a23a46e3923d151e2b6457689bb13a236ec81f8dc9206253749ca91e51c9e550c8228b170f261d7473592a51c7a2d9c938930b05362e949ef8ae127a24c4419e90950e961d143c2875908ce35f40228d490e0a0ca49cf91a5196655448e38e010f1e1d642b7878b081e26ec4e886731d3210c44c193b1203e197c6694e999c763e4482a94311d324e345528a9d21ce562c8d193b518da37e47a59193190e3144a248d44aaa323e49238dcb2222244448780d12146336a8a0c911121e03442268cda996735c4a6954fd8f16103c8e38e3b1f2241547008d47098e47047e94cd3a4ca4dea985caed15b23e243c6878b1e4e26ec4e88dbb13fa54a4542903f12da372481894dd272a479472793a322d21e3ca8687950ade23a46e3923d2a86411458b87930eba39ac9528e3d16ce49c43a58745151e1d646be804521621c14207867316fa37c48cd835f06b64c2c7808189031623e49368cd315da2b643c58f27137627446dd8a85207e25b46e4903129ba4e548f28e4f208a49c40ab81590f0a1d643ae8793081e471c1948f3b29fa2e9465984ef228238ec9238d71222255447ca4cd3a50e46cc6bc8d5d1b964c449e88ae115ea48b4945931920a64ce48158efb25e643a46698cc6a6173e243c6878b1cd61d2c3a292a513fa26ec4b68dc9206253749ca9529150a371c91e9543151e1e548b4950d0f1e1e143ac84671afa0114382856f238e0ca49cf91a5223a3b3c67494311d3253f49438d791ed23cac6fc865f1cfd4bce9ba8cdb25e535768f08d5d261553f6576878b1e4e26ec4e88dbb150a40fc4b68dc9206253749ca91e51c9e4114938875d02b2055c5be8f3b174a55fc57093d1271a4c445528a9d040a53f4965904f29364c8a735c78522d23e243c68d7d008a5434a94878f0e0a1e542b793a30f16103c8e38673065239ac7808189285648cc1db90e919a539ae3c594d90f0a119c207939f234a562473594d299a7334c21090df1ebd3ffe3c9828b06c2466c7e58f7b23da3ffc69a92b4aa533e243c6815722d205649d187950ce60ca461795291c1255b484181bf0f2617849e187971ff2069c1a0833f05b20b7416f902f006a0c44941952f21c23a2479793c129824ec2817cf890f1a26ec0ab916902b25434ab68793274654a49e187971ff240bc81894dd0f163c9c4e88dbb13fa4e5481a8329185e420c0df834105b20b8458b834929962e947158b690f2a17847918ad70ce62df4576878512da371c91e92a71c9e4acc8208a9d24e24b6482794a1204e37348149025173a4c6494591112a7a2a44988937b1306407aa97c21d04e207e29e1c7951f121e340ab815922d255b43c985e11e462b5ca9481bf185e420c704950d0f163c9c4dd89d1274619cc1948aed13fa1d749e18a87294e2c5c474902f206253749ca91e51c9e4104a978e8b291e00d447c8ba524fe3cbc9d88d9928a20d0463c92cb1ee63e6410d831122362d9c6c69271247a2a3caa1957f15c24f6c96c9561130636daa28c79524fe3cbc8b4950d1f121e340ac8c2f210654bca478ba51d1623e401a817702ae55b43c98f2315da2b5c9e18a87294e27f44dd93a3238e54a4474902f206253749ca91e51c9e410458b878b0eba) (ReplayFast.packedGroup 6 0xed471b8f6b1ebe315c83784af268d3bf6853878508ce1e2c20786fd0df248e477e94272336544a9d9cf890f1a509403d88f912da371491e879502ae45a43c5875d13063b8c3c289fd137635eca6e93951d3e353c58b8ad92a521e3c2b789d127462e949d985f31e0637029d9d3a31f121e343c5840f238e4adc5768ad91e4e26ec4e88dbb13fa54a4542903f0f261e548b481590eba50944c18d7b29ba4e548f28e4f00f623e44b68dc5247a550c8228a8f1dc61e3c3c287590102420c58b8f2f0ade19cc19493b12326197c3ad926526f64c449e88ae115ea48b49458d6f2afe2d9c1b08fff23363544a6c93b2a84b54343ca8f890f1a45a43c593a3081e50940bb9295189e4c2c32c8f20a6173e243c6879502ae45a40ac950d26165094744818b27461e2c0bb875d053e06fc7f390b10f26103c19493eb1e123cec8c090a905fa3a6c77b91ab1db25624952919b05b2466464a8c8ea7d72e949f58795189e17cc7c489fd0f1a26eca128e8b11f2541481894dd272a54349d1878b02ee4a548a9930b1a9e54a43c791690eba2b643c9856f081e27441948f031306477458b8d2d247a37047a2829f0f16471c9d0911b09de38ec77b8de91ae231ea7a2c8e92031313ea8693a31f121e343c5942502ee4a547448e8b26160a7c8b481bf2a521e3c3ca856f081e471c3398329189e3a8c0978f211e8a0b3c95294d9285633dc67790e921b63cb432a94b6989f45a4194879527463e243c6878b081e54340ab8159261606fc14f942502ee3a240c5875d1fce42c43c98c4f1f121e34a128e89031605dc3ca815722d20564a86875d26160a7c0df8fe7216254a43c78329219a3c2479d811d1d363cb46488c8ea19b4e8c7c4878d2a1a4c2ca128e8911d21e2c0c58177252a0a7c8664c4fa3ba4fac5d28f091e76460417e8e9b1dee46ac76c9589233609448cc8c4f019235129f5cad91f1227f43c689bb284a3a2c47c9505206253749ca9529150a4aacaa18a8f0f163c9c8a989d112de260c771937b26224f445708aed15ea48b48b4950d23ba36ec81f91e51c9e41140bb87950eba2df458b93ea991f323c10c5425a6160a7c8b481bf1a9e5434a94878f0e0a2b643c98f890f1a4e8c3c5840f137627448e387950ce60ca44fe878512da119c6e4903129ba4e54a1285f31e06260c80f8dc7247a31447518041008e510434992e31ae20b5461d91832302429c7b19001076e501495092949877353c2f98f030eba1e3c2b78b171b8131465768ad91f121e343c58f27137627446dd89fd2a522a1481f896d1b9240c4a6e939523ca393c3c284670f1e5434382930b1a9e055c8b481590f2a50942f98f0311d2371c91e9543208a2a3c9d18983203e0a7c3ae87930ade103c8e3867316fa2c5c6e091831e762d9c77b927118a23c040c4940511f254cc98893d115c22bd4916928b2632414c99c902b1df64bcc61d947322363bac82e944b16e22e148314c518f1a37f4a6992a11ae20ed46285533a6f654cca884c51a5c648c26e0caed1e4e36ec542903f23ca393caa19045151e0a7c3c78b7d174a3702a12c78508ce4c2c14f9169037e353ca94878f0e0a1e4c7c4878d238e1e5419493a3284a2e946288c33025e33a4aa24c33a2d21e4c9859425174a314402380411d461e547c4950d2a521e3c3c2875908ce30cc6a787050ade4e8c3c5840f238e19cc1948dfd187246942468f0323464ed494c8f4b23263c847a3865f0eb61bdc7ff8509214651b4869931a99d34a941675425a74645a4a94878f1f121e34a8687950f0a119c14f81bf1a9e1c143c5840f238e19cc19491832302429c37e9239234a450c70992952a8a50149528df123360b64a5f824d04a2509291cc78508ce15bc3c5840f0ce648e48538785284e52fc67486fb21a63402965c78b081e3c64a694c5195da2b647c4878d0f163c9c4dd89d11b7627f4a948a85207e25b46e4903129ba4e548f28e4f274645a43c7879511d2371c91e9543208a2a3c58b87850eb2119c985829f037e353c382875d0f26103c8e3832918a23c040c488f92a8a4a943a58e3d059e4b2c5b38d7124e238eca4d924698a34e8c8b495290f1e3e24a8687950ade1e14233930b053e30cc6a787050f16103c8e38673065237f461c91a5091a3c0ca698df9234647047a58d7128d2464c37b8c511ffe55946f88e7ca937526c888554583123c043c2878b081e19ccaa2530baa1a54a43c787050f2a3e243c6815722d205643c5875d15b23c9c4dd89d11b7627f4542903f238e4e8c3398b7d15da35f46a480452616454c74581771d124a1447c8b17174a541481894dd272a47947278c750be648c4759898323ba34b491e8a8f2a86411484a85ef0be62e947818cab25f61964a4d9351283616a49cc509592de553263acad91f121e343c58f27137627446dd89fd2a522a1481f930b1d1623e4a82903129ba4e548f28e4f02b2055c8b49285174a3a240c58d7d162e54349d18177252a011401691531a921e543ae878f0ade103c8e3867315da3cb44748c75212a0a2c5b3940d1e5625bc9558a8f2a864114938957f15c24f44988956b26f531d64748ad91f121e343c58f27137627446dd89fd2a522a1481f8e8b11f2541481894dd272a47947278ba5162e05dc8a9950d0f1e1c143ca875d0f2615bc57690cd12de4aac5479543208a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c3a287952a1a54a43c7878508ce01146a48341068a1c142b793a3081e471c33983291ac641ac780815d1b5e10847598fd31ae24c847ca82cf190a31dc8f68d451cce423c6a98d190dfa350ca02846d1a8d41ae3c6939f0dfa4a82636cba515b23e243c6878b1e4e26ec4e88dbb13fa54a4542903f12da372481894dd272a47947278793284a08e47d08e6b0e961d143c2846722d2055c6ec80451a923a7c58b8341068a54343c787050f2a1d749d1840f238e19cc1948b7d15da260c6b188f91b8a3b8c91e8a8f2a8641146368f0102ba41ac2108eb311d23f4c6b882cf190a47b4a99908f26223c0c6a193d1280a11b45708f3f15ea44449358dab1ebd41ae47c878f0eb22c5c56c87930ade19cc5768f8913fa4ec48c98f4d0cbe41ac474926526f64c449e88ae115ea48b49458d6f248e2d9caa98e7501a23cb2636caed15b21e343c58f27137627446dd89fd150a40fc4b68dc9206253749ca91e51c9e371491e9543208a2a3c4c18ee30f0a1e4c0ab8dd91a922c5c11c8fa10eba1e3c8e3939f18da534c6fc8d711ed210847598e012346562c8478a9d0c522a945818ff326393da65768ad90f163c9c4dd89d11b762a1481f896d1b9240c4a6e939523ca393c822874b0e8a1e3c3c287590f262c5c7d0875d0ce62df49d88f690cbe312c93290f126f64444988928b27a237ba6d7cf010f2a1e3c3c2875908ce3e842b793a30f16103c339916906523e243c6941b2762464c6638f4d0dfa197c6d78d211ed6432473f90e52abe3e42a8ac69127693d7e9ce8d6f26493f4e759878f0eb215bc3c58f911c0250c490a8fd30a3e43941db8f5e9ac71e1423382391f4239ac8b48f890f1a055c6ec80451a920d041a2950d2a521e3c38287950ade4e8c3c5840f238e0ca40c491431ac65454a698df9234a05ec6b8946926023da421084311d6638ec82a8e0118a53da63c28467234a51a43c5874b0e8a1d640ab8dd91a923e842b791c70ce64ec48c9865f1cfe51e47b486f71af249e470392771ace135ca7e5425aa1a54a43c787050f2a3e243c6815722d205643c5875d15b21e4c79389bb13a236ec4fe8a85207e15bc9d1840f238e19cc1948b7d15da5094797807b01021f140b28e9f162e23e48418d4f130654146bd94dd272a479472791eb22a63b9c9cb8d2d21e248f48208a8f2a8644449458d6f1b823a8c7908f470a12143c7a491831e123cec8c08b671dee429c98c8d4520a6531c2f993391e06046ca41533992de3b8c9bd931127a22b8457a926b26722dc48158b851df64bcc5cc8cd10cce3742a63cd530f1e15bc9d891930cce197c37c94c71ec635e486994cf1ebe46446a34f499f121e34a12816522d20ca43ca815702b254343c5875d23d64e5c77390f115da2b644fe89bb130635eca6e93952a522a1403d88f92a0a454c696923d2a86444479389d11b7640fc8f28e4f20822c5c9458d6f151e02048418e9f1e5e1e3c5be93a3174a3d249e787951f12260ca8291531a5a48f48b483292a1a4e5c77390f113fa26ec6bd94dd272a54a44e8878b222e4e8a7a4cb171dce43c45769111251615bc3398b7d23263d247ff934121e9520ea2094831c3d43d65b390f49b833e243c6942502ca45a419487930f2a055c0ac950d0f161d748f593971dce43c45768ad913fa26ec4c18d7b29ba4e54a948a8500f623e4a8291531a5a48f4aa191111e4e27446dd903f23ca393c8208b17251635bc547808121063a7c797878f0e0a15bc9d1840f238e19cc5be94d31bf235c495b8dc123063c248c08b670236429c98c896f20a63b8c9bd931127a22b8457a926b26722dc48158b851df64bcc5cc8cc719a2499c284850f292937069d18f890f1a1e2c20791c7284a05948b4950d0f2a055c0ac875d29a635c495b91eb06524e5c77390f115da2b644fe89bb130635eca6e93952a522a1403d88f92a0a454c696923d2a86444479389d11b7640fc8f28e4f20822c5c9458d6f151e02048418e9f1e5e1e3c5be8ba51e92445c9e7c96f1dc64dec98893d1279d445e2f98ba5150a2a3c7938dbb207e47947278aed2082353c3ae878f0ade3c0c88b8dc1153a23a4552931d20324e34621911a9e932c5c77390f115da4444945856f081e19cc5be93b12326199c32f875b1ffe2d9c7a493190a12414c3d2902724ce4c128f5d1691f121e340ab94251d3e06fc6a781590102420c03d87951e5e54a43c787050f2615bc9d1878b081e471c33983290f0a119c3ac91eb1d4601047908f470a12143c9d991832302429c77e85f31e06510434992e31a563d8c6b88d2505aa3d7c1db90009dfb429c3c284670ce64ec437e8efd0cbe1be491c8d711a563d8c68286e105a94ece9d187951f121e340ab916902b25434a9487590f165094797840f23d63c84287867300f63a8c7a38dd100822bb456c8f27137627446dd89fd150a40fc3c9875d130635eca6e939523ca393c47c896d1b8a48f4aa19045151e3a7c0df808121062c5c0b2832916fa2e949d98d7105aa31bc8789111251635bc82790271b9a40a48128b9d26324e745b3926b253e2bd41058ae1153a23a45528cb8a3d71e1423391691f121e340ab94251d3e06fc6a781590102420c3c987952a1a0594a94878f0e0a15bc8e383292746534c6fc8d712766460c79d91811dee429c77e85f31e064b8c91893ff23d6) (ReplayFast.packedGroup 6 0x4e8c8b38dc7247a2a3c69f933520821e543c7875b0eb2376402282391d3e2c5c9c787852ace0a2c1a093f3069238ac38586610bc215bc8e38b7d26de42f47f78a9d26a22da45529271271a413c81c911125164c645ce902b204a2e9479d86fd250e46546bc8e0a9d2b2b5c7279041162e4f0447487590eb63cbc6e3923d151e550c888928b1ade413c74a8c3d22364f948d29143252a23e46e5931127a22b8457a926b273a2e748158efb22de2dc45b4873d28054f969c787852ace38ac145878f0e161784791856f16fa2bb49b790bd1fde2a749a88b69154a4f927f0c6150c263f828b3c7951f121e348b4950d2a5250943c593a3271e1e14ab38e2b05163c9c4dd89d11b7627f4542903f12da372481894dd272a47943c7870b0cc21784791856f238e0ca45be8aed246a2b5c7279041162e46ec9e088e91e5e371c91e8a8f2a8644449458d6f209e3a546f88c3d22ce449488e938b22864a5447c94031b962da49888e5ba6324f4472d4e958eb61d6456b878b271e1e14ab38e2b0f1e1c2c4b686610bc23c8c2b78f27137627448e38b7d15da3dec4c18f39203e4dec98893d115c22bd4935939d173a40ac8128efb174a45bc37e8b71280e2da48d2873d252a500e3c7870b0a52500c9b48e94a23b1e3c3c2870b224a469488e8d471d2a430c28e8f02a46b1e3c33085e10ce648d2ab3c78f0e1619842b787972ace14a4a0154259f121e340ab8793284a1e5c1458361206605dc8b1946f0472376474f90c5005a062c83692411f1a090c12391bca8df54347c49033284a1e5c3c587931d1623e4a82946f16d22b648b487952a521e3c54293a3081e2bb458b875d0f1a1e2c1b0927302ae056414590b9174a3c9c4dd89d11b7627f481f903129ba4e548f28e4f22a638ac1948b7d130634b491e9543208a49c482790271b9a40a48128b9d26324a2c8888b0124b64204a589589153a0114105929f1af942e679d90b8a06750943cb8e2b05162da456c87931f121e343c58f27137627446dd89fd2a522a1481f815722d205643ca878f0ade4e8c207867306522df4576878512da1c2c6e4903129ba4e548f28e4f20663cec8c18fa106920d0411c8dd927e62c5c74f9525250e43c47d98d7920823104938904f21a652844c18dc7203e48f49bd8a8f2a864c4488893d11ea1460e7c4878d02b245a40ab90331e7654a43c7950d0f0a1c2c3c994250f2e0d8414587950ade4e8c3c5840f238e0ca493991831d3e35f46a48045250e4adcac48d790be617bc9188f0308b646547b591a5096e4e7c95490e51a32342c9834f51a5163d42869d0d3236a46c468c8d0b1f9940ce56c8f890f1a1e2c79389bb13a236ec4fe9529150a40fc4b68dc9206253749ca91e51c9e50943cb828b16d21e4c0ab91692a1a1e3c5768ba520660d241a082391bb23a7c8d98dc7247946ce58b93f31c560ca45be8f890f1a550c8229271209e409c6e69029204a2e7498c928b22222c04581925b21e208f411f826504d652c48d98e75153a081410482d9223244a47cf5033974a2b647c4878d0f163c9c4dd89d11b7627f4a948a85207e25b46e4903129ba4e548f28e4f0f2650943cb8e2b16d245a43ca8b7d15da40cc023804511f235f46e2929f247a2c5c10581fd151e550c54e8ab1208a2a94938938d209e2b8457a922d25164c645ce90250eba40aa819d4250f2e3e243c58ba515b23c9c4dd89d11b7627f4a948a85207e25b46e4903129ba4e548f28e4f0f1e45a47158b690f2a2df457692b70be240cc3c994250f2e1e5495b85f11c7a0dbc2f987851f121e348b4950d0bde3c0c145901727461e2c207832906c249ccac495290f1e1c2c2b791c70ce601ec0c491432162534c8d28d711e323ac47f1843521ca51046ab91a108b64b3c0aa8153235651249fc503391f2371491e9543208a2c5c938904f204e37348149025173a4c6494591111602496c8198a9d296144a616e9128a56f50943cb8f890f1a1e2c3c9836124e654a43c791690f0a1c2c3ca856f2746103c8e3867306524adc3ca94250f2e3e243c6878b0f260d8493993a329b254a43c791692a1a15bc20791c70ce60ca40c494d3259635c42188fe3232643946a88ffea56f4adc780942b1aa20edc8748fff0f7e53fa95bc795284a1e5c7c4878d0f161e4c1b0927327465364a94878f22d254343c2870b0ade103c8e3832929a64b2c6b885090a1e4adc7f190e51aa20edc7ff87bf29fe1d646c4542595b21e4c7c4878d0f163c9c4dd89fd2a52055c8b481592a1a1e543ae94250472376458b804518da3a2c94288f9174a541481894dd272a47747c4878d02ae1e4ca1282391d3e31b4744818b2a1a4e8c3c58177252a05648b492851bb200b474580451a922c5c1a28fa12a521e3c3828ad9238e1e541948f9d0842470c75988e928c63cac3a591631fa6490499054638eb6518a7cecf890f1a05643c994250472055c8b48c6d250a2e94a8693a31d3e1e2c0bb92951bb200b474580451a922c5c1a083451f422b643ca95290f1e15bc20791c70ce6464c6638f4d1f3a47d484f88e9281a554c7599590a3bb25bc3c689bb13a236ec4fe8a85207e47947278e8b11f254140bb915316fa2bb44c191dd1a5a48f45479543208a5532636c793284a31b47c4878d02ae37648b482391d3e056479d92871af254943c58fa11cd6)) (q (ReplayFast.packedGroup 6 0xb849c5818503160b741678c9b23560d0c4fe818911f254146e28d3729ba4e54a8589d11e021fb47938b1715b22df45769015270e4a9c72794b31c562df44fe878d209226ec8208dcb24e24c448278a912a7a48848888ba52516532c72d54b39cca3cbca598e9f1e422a747d889832b12473c4dd82af1de6401c8228d61239a49c493694c915c24cfc57a8ba524d6532c5b88a8522de36a2a3ed31127a141ee83d8b670f2e3c9c7c4878d1b7651f491589d1031223e4a82900f1e024e8c2078b1715b21e4c3ca867322d20ca45be8aed13fa1d744dd8f532062454c77f94dd1e5e020403f9395198e3c848418983206a525c6969589138a05049c3937519b64a9c727904124e2413ca0c8b7d0236045c618956d1e122a145d28d68a83325bc771937b26222a44a9e922122222e9494594bd26324f445ce8ae120562bd4a0c4f538f2636ec3ca907b0f2e1d744dd94f716ce3e243c6947d2456062447c95051e024e8c2078b1715b219cc8b4832916fa2bb44fe878512da371469b950b29ba4e542338707138a4e1c9538e4f1ea617cc2f78f03280a4a847328f2f010201fca0d8f212106525c7248c612b1232f43c2879708ce1c1c2078673280a3b7c8728de9097651649ae83b51ed633d46a38da5265e11dc7648da6997b1e3c543956d2a863534822923124e2534465e91591ed62b8467a815315ea3cfc9ba922d1b564bcc8278d1c9ea71e1483d87970e0e119c3ca875d1b7653dc7c4878d28fa48ac0c48f012746103c3c9867322d23d4c3c78c2f245e31a483d8b67162e2bb456c8f8913fa1e346dd947d2456062447c950512da371469b94dd272a542c3c987950f2e1d744dd89c5270e4a9c7278f53150e550c8229271151e1e3c3c2870708ce53dc4e88f012746103c7938673234a49dc8dc8ecf097a33ac95294972ad20a6c68b8e93174a55fc57093db29a255849ae89831a1254b47174ceb8f2e49dc383840f18c23deca6c8fcb19d6351ca008cf51a0e3c0ca3c4c699cca3cbc03f8e9f2836420c6a68c69292e50dc6308fcb2466500467a8d07097a3c0c6a18cbd1ed550669798efa9a3b4c645ce8efb20553b7e3cb85251dbe3d6468e9306a5431e1478187970e0e119c8d292a1231e4d7475994189ea71e1483d87970e0e36eca7b8f890f1a51f491581891e024e8c20787930f2a19cc7a987850f2e1c1c2338f890f1a062478091a5237252747674f539cca3cbc040807f2762420ca4b8c611c3648cca008cf5097a437e2c490dea0f73e243c68dbb28fa48ac0c2818b2746103c3c987950ce645a4194828b06c241eca4b8f5306da31842f884bf22f235c4a1591ed1aa2494c7ff82dd235551f69d18b1715b21e4c6dd879522d23e244fe878d0216043407e81070fae1e144b6947d0f2e2d9c2338707137635947c4878d01fa25b46e487931b761e5408593a322d251f43cb875d137640c45b38ba5020e04347938b1715b219cc57689fd25863fc4474807b00fe371c47c956d130654244e2914713a24e1c9f78a851dc64a9c54795431c9e4114938957f15c24f44988937b265254426b2c78f150e3ca491782752ada3a7c6b28c591fe253c4a3c8ccf1eca3e6c05394a71b9240c46e39147272a479472789c511f21d745d28f2716fa2bb44e89387151e550c82292712afe2b849c68ef52a7e4c42994d52d265151f63c9828b06c2516a767c7971f121e340bb87851d9e50ac87292a52ad251f2a4ec4bd0976527428f8f031a860ed49504dbba7461e54339916906522df45768f8913fa1e348e3815702b21e2c4e889bb1e4e103c6dd950d2a521e3c542856f207e509479185e1271e19848b38e8b02ee23e4a82903129ba4e548f292ab06920d141a08b1727824b4474788e91e5e433c7808e2b21724fcca1a8ba5236e2b5c72790411e3230f488d8d8d247a550c888928b1ade413c8138dcd205240945ce931916d21cf4759932b26d247e2955cf890f1a1e2c79389bb13a236ec4fe9529150a40fc8b38e8b11f2541481894dd272a47940bb87950f1e509433093a3271e1784791815722d20564a86856f238e19cc5be8aed25563e248b38e8b11f254143c681770f2a54a43c794250cc21e2c9d1938f0bc23c8c0ab916902b254342b78a85238e19cc1948aed0e16559c14590b9246a2e9456b8b1723763a3c47487590eb6405c780818b030a33dc95287451be2466c61e93f31cc2500c1ae911b153a49b46c6910ea5574aac5478d3f266a410458b91bb25a23a3c78090cf051638ac85c8ba52176539c780878f0cc217842b7840f0ce63deca15860321d142ee56b954322224a2c6b7904f204e37348149025173a4c645b4873d21763acc9b48dde9e334ab478c9432a36f376401691b6a19f1e3c3cb873d0e0a14a485d8eb3219e431a874d0e921b63eec66691fc99ef3c043c5840f255a4524a158cf721d23b6a8b3c7952a521e3ca1286611f121e2c9d1938f0bc23c8c79389bb13a236ec4fe8a85207e45a4a86856f238e0ca45be8aed0f0a25b46e4903129ba4e548f29567051638ac8b3834906824fcc74a91672a521e3c7c4878d02ae1e143858795284a19842b7878b238e091411c82490eb21d6c9b78fad21ae3d84a188fe0a6df50947918aed1f121e343c58f27137627446dd89fd2a522a1481f896d1b9240c4a6e939523ca055c8b481592a1a) (q (ReplayFast.packedGroup 6 0x4e34775933ea9e341ec7918aed27461e546dd8f890f1a041c084810b201e2b5c4fe80fd12da3724a508749254a26ec81894dd272a0a2c6e3950b138a4e1c9538e4f20822c5c6f28e2b0f0a2e943eb810d16fa3fc4a7891b1150e550c888928b1ade413c8138dcd205240945ce9319273a2da493592bb28f22bd4570917f22b145263cb8b672ace1d7458b8dc71a6e45243a2874b283e3cbc03d807f27824ec4ab68a870cba198ca6e950b15ae49949ca905123ca260c8888e4f203e4a2c820937d263249c49c39053264a409c5708dcd22b240a4737923aa83f1e143cb870708ce1cf42078f890f1a3fc4a78941f25764d4c3488693276a17ec305863728263d628a4c7850f2e1c1c233873d271e17843398f890f1a45247bd94d90c7a54547978e9f2762353c33185f924ea3d649fa86931a024ffc281875b299d54563c28f890f1a3fc4a789514a99f533c6f6533fa4e24cfa8d8c785081e1784339870b0cc24b44a0392fd23621474a57935d08b633faa50d3a30f2a36ec83d8f890f1a041c084810b201e2b5c71580fd12da37243c28ba50fae04342f08f2316fa2bb44fe8f7b29b23ce458b94a1150e371ca538d3729ba4e548f28e4f20824afc03d92c120a244449458d6f209e409c6e69029204a2e749ce926b15ea2b844dd951ea57f3c8c5768f890f1a043407e87d7021617847bd94a1150e529c4fe896d1b92371c69b94dd272a47947279041162e536433991490f0a2e947f894f1137627149c3954322224a2c6b7904f2a2a2da498c8b9d257e502aa8fc8f9150e274479389c5270e2a3c8ac951f2ac1414647c8dc91a6e53749ca9543270e41449be55158f0a1cf495d84670e0e33fc2fd86011a0212eca8a86b0a9431e142f093c1280e3cbca7854078f0a1c2c3ac875b280d403e1458dd906c2516a83dc78b162e2b643c98dbb27461e54339916906522df45768f8913fa1e34793840f20f63e8411d823923c648ac7808189031606144e888f92a0a403ca5091531dfe4e6c7978ffb054203a47d8941b198e1e5c5b389bb292e3c748188c611f96386c25f94dd2abe169c8aa8e49272a260c0a08143022e045454e836d206a34b466d896f27b24dac4e28ee323c249b4727938726f641048e7931111d249c48e6922115c22e9457a94bd25e55286a508b670f2e3e244fe878d1b761e4c83d823b0472478c915818911f254144b68dc51a6e53749ca950b13a2062c7938b1715b21e548b48aed27461d746a687450e96525c150829b1d3e55b45d28ff1150a26ec0bd875923ca2714727938711d22a3caa1904524e255fc9238ae122224f445808b03262209ac6ae8dca9a9b52843cb87850e0e1e543ae846716ce3e244fe878d1b761e4c83d823b0472478c915818911f254144b68dc51a6e53749ca950b13a23c047d093a3081e3c9c58b8ad90ce645a45768d4d05420a6c8418e9f2ada2e946a49527150a26ec8dc91e5138a537c7279387153a23a45479543154a411465c940e9a9b36ec9d18f890f1a1e4c83d823b0472478c915840f18c235c48b483290f2a3e847e591ed24a653647bd94a10eba06247808b1715b219cc724836d1a9a3e243c6922b081e31843cb878508ce0624780867306523c847bd8f890f1a48ac2078c610f2e1e14383875d08ce2d9c4fe818911f254144b68dc51a6e53749ca950b1e022c5c339832916fa2bb48d2817b237226ec78e89c5097a12ec9c392a71c9e325c7c489fd0f1a062447c950512da371469b94dd272a542c4dd89c5270e4a9c7278f01081e1e5c3c287070ce6119c8d291b91e3a12ec25e817b11d23f2c8f694d90eba06140c58f27162e0ca457691d51c46108c8d194df1d66147c54e8f63239e3f6480090451e7e3e040208dbf1afe536c0ea8ba49c474ec470d858d1c45325e5429543208a49c464b84232346537c759851f1ec63f648d68ebd1b4a415c6d04c978f0a1c1c0c581891e022c5ca0d8e1b2abe455464b914b2992326c9104f219cca3cbc79093b12466386cac484bd1fb233d469184c321be52fa691c7970f0a1c1c711914b0b121bdc7b14d4d8f1e55b46a68d231f1227f43c6818911f254144b68dc52a1634dca6e9395150e4794727878f1f9647b43cb87850e0e1d742338b67030a062c780840f0ce60ca45be8aed234a05ec8dc91d513763c744e284bd270e550c8229271224e108c8d194df1d66341c8ac8f6315c24004abf8041174a07546bf5127950e1e3c8f6818b03123c04576941b1e42386caaf85a71afe455464b94c903aa2e948e84d239cca3cbc7a6941b198e4ec469185a70eb2449c33790051b5a36846548da6a5e74bcc5428da899371bf45d254a18f0a1e543c9907b1f424e8c6dd828b292e53647c4878d047608e48f1840f18c235c48b483291f9647b492982e1294225b464d93a30f2a1e4c83d8fa11b760a2ca4b94d91f121e3411d823923c648ac2078c611ae245a41948fcb23da494c170938b03160b74167834313fa062447c950512da371469b94dd272a542c3c289d11e023c9c58b8ad90ce62bb415b84670e0e0ac46188e9f2ada35047f89527150a3524a9189bb209246e48f294df174a27144748e4f153a4e1c6e59041263a2a3ca3e4c9b91d22da49d187950f2641ec7d08dbb0516525ca6c8f890f1a08ec11c91e32456103c6308d7122d20ca47e591ed24a6) (ReplayFast.packedGroup 6 0x54e414b8e0722124704ac49306a4574714983921d0d7a1b1437f50218f16103c3399020aa931e4c1b08dbb0f16467c3a693a3081e45a43ca881f04ea06c4aa48d4f04720a5c0e98fa928b644248e393fd260e35d47819588aa931e4c1b093a30f16103c92691691f121e343ca86731b7635f4aa4922b1c220a640c4945b1f424082ac4d3ff1ced40866ff91a329871e2c3a694c3239539963c291691f121e343c987950eba49349d186731b761e2c207874d1cca1e146dd878b233e1d349d1840f22d20ca47c4878d0f2a1d6c3ac870b20423524022810924625624a6b8dff1ca24ed436686b90d8e4d7468f91cb25723f8c73f9559229140863c2870b1b761e2c8cf874d2746103c8b48f890f1a1e4c3ca881f0eb61d643ae924d0ce640843c2870b1b761e2c8cf874d2746103c8b48f890f1a1e543ad8759249a19cca2a84672346352c9178d4328aa1a24385878b233e1d34207881f0ce63e243c6810b021a315436386c922ee4ff491886531cf64ffc6898ff121ca41ea6a1cd430be612f48e0929919ba4ff4a6c93b52a8a35d468f86cd1bfa351c95c8fe3234a428c74083b7198a50c47df50218f2e4084858879306c236ec3c5874d2746103c7c4878d0f2a042c08681070fae37648859487238e06a46ba920d29f64c1c35f86c725f542c68588f010312472c23786cd221a48c43298659265e50e2858d0b10f261e5c1b0828b06521e3462e922b1bfa37646be817b1c7a405c0d482cd06de0b249068c4d1e263a3464991ab2a8231aa732c78f185e09d491790211afa1e5c34484670e0e399463086cd0d7645dc7b685f529ed39963cb84671f121e34085810723c631546ec80610d6a51b2810c79306c236ec3c5874d2746103c8b48f890f1a1e54339922f204235f4a438c611f4244326a1d3a31b761e143c5919f28aa468c233870b0e9a207c9268f890f1a39ec6a18e651c264a548e395452aae42343299438a0f7471c7f14d4b8f0a119c6dd94550e161e2c3a693a31f121e346be8ff11cf6352c2f984bd23c655149154dbba49a36ea8a4c5090a1e1e926ddc78b1f121e346dd91492456062478093a3081e1e5483d85e10ce638ac3cb873d2ace3bfc79793b11c36559c8b493a30f2a41ec2f091491b763e2477f8f2f27821e3c9fb8ba50f1a020403f90830ce64ec4a488ad7150e529c331840f24563c040c48f4d22a638ac3cb875d16ce2c5c7918b7d13fa1d2c6e889bb2061386e6308f7b1c3617e467c8cf31f9e48247ac503191f25414576903129ba4e548f28e4f208249c482790271b9a40a48128b9d26324a2c8889543270e27144c18d2caacf1e5471587970eba41ec39e8b6727462c5c7c4878d1b764524915818911f25414780938f081e1784791867316fa45a457689fd0f0a25b4ab384670e0e37146178d372a1653749ca912f25423cbc03f93c127623d348418a870cba198ca4891e515ae393c820927128021d143a592651ba24144827911125164c645ce902b1df62e645c28b7124d62bd457089bb11f237144e2951f270e52648ac5401881e17843398f7b2802386a950cf890f1a4a847f854018bf25002897d12f0f2d38ae8a4879520f617846dd93a30ce645a47c4878d1c563bfc7fd8f2f00fe3a7c9e093b10f1e366401a8e09034e41f2715c28b20f64e8c4748b171f121e346dd91492456062447c950513a206140c58f270f2a1784791916906522bb44fe878512da371469b950b29ba4e5471592a5187a515ca4b8feb1bca4fcc88d8ad706ba0d648a689bb202a49b46e5938726224a9c5488e4f2a7a4104888928b1ade532ca938f2f1d3e4f040df8c7f18f21e3c74291d5055a3c52a65cad7162e532c3c2938f0bc246c437b8f030a3a360c31492fca9971e3c54394cb1dea2e949c694a09c573e244fe878d1b764524915818911f254144b68dc51a6e53749ca950b1c5641ec9d188e9162e3c0420787950bc23c8c339916906522df45768c61255a3dec6b891ed24a60b84171911b202a4e1c9538d3f1e5e4f04a0d93b1198e1e3c54385a71d064414a658a8f153a4f6c7278ba52082474498e8b689a7f3e244fe878d1b764524915818911f254144b68dc51a6e53749ca950b20f64e8c474840f18c235c48b483290f2a19cc95691ed24a60b8c170911b202a4e1c953828b059e0db42f08f7b0f0a2c5c4e8818503163c9c7918aed1fe2549c4dd817b1b9649b49888a911a7e4fa4820900f1e4e23a44b689bb1b964c443c285e11ef63ce458b8f2316fa2bb433092d1276e501c86586fd153a47344c18ba5268a40e4571911115ea4a2c9358d6f273a4c94816500f8f1e2a1c61794cb1dea2e949c6903922224a2c6b794a115ae403c304860725f23ec2a50ce2b1e462df45768ae115ea49ac9ce8db9173a40943ae902aa25f1a44897514d81d23ec4159914ca29341ec3ca93a3271e103c2f08f231b7619cc8b48b7d15da3e244fe878d0216043407e81070fae2e943c2896d1b9245249d187951b7641ec7c4878d020e0424085900f15ae0a2c07e896d1b921e145d28f270bc23c8c339916906522bb44fe89d129424a943a487450e963fac61e93f3223626ec58b903111d253746e393952a1627149c392a71c9e4104a788f2f00f63a7c9e093b111f206fc3c78a870cba198c6e58e851e52550c547926526220ad477a898316d2)))) (q (q (ReplayFast.packedGroup 6 0x274407e875d15da055c0b289bb26f64c44548953d208a49c46be86fd174a55b49e88ae115ea48b4945921f204e37348149025173a49a45b8832924d63b9c9cb90f09afb55246dd8e9122d23e243c687930f2a1d643ad881f1cca1c14a2a916316ce2c5c5768ad913fa493474588f92a0a454c9d189831a5a34dca6e93952a1625bc771937d270e4a9c727878b1e4e27444dd937b26222a44a9e904524e21a2478f840f0e9a471c6ba8f81010235f40b281571f4201fc79780fd0eba3de4a988f890f1a055cab69168aa634f445708af5245a4a2c90f9531246243048728f3f1a8e3f8c9358d531ae22dc470f8f3121022e740dc81a3205640945d28f3b251d54c65b38e91162e2bb447c9505130634b469b94dd272a542c771937d270e4a9c727878b1e4e27449bd9311152254f4822927127a22b8457a922d2516487c5428689081e19cca9893b129862a7432f850911d239047758ce120ba2acca258eed20c94aa67a78c611e0211bc6638d470d9a4cba744c79722c61e4c1b08dbb1f1249343c681770f161d349d1840f01fa3a2c3ca86731dfe3a2494a91c723964aa423890210bea19649188cc71a9243946c2853d03524c1c326920ca0cb2dc48328f311b872e7c6e151639f121e343c9924d1cca05dc7d0807f010203f48b487950eba0d848b18f5b1c72516c6be81a928ee483484e813f028604f43c9836f251a4abc7e193faa8ab36eca2a8f89249a1e340bb878b0e9a4e8c20780fd1d1619cc77f9295238e472c8458471286248548108cc70ca648c4872918f0a4a166aaa4cf89249a39943c680fd0f2636ec8b493a32a921c2c6dd8f89249a39943c681770f16467c3a693a3081e03f474591690f261e5440f875b0eb21d74339868908ce515490a9349010201fc7d091c5243a3c7c7a78c611e0211bca618cc71a8e17cc9978f030d8a1adc7658eab25614d267c4878d01fa49340bb8dbb28aa48543c5874d2746103c74586731dfe3a2494a91c72986331c95493a92692194ca188525076a166aaa4c7972a923e8403f879701023d6c3c987951e5e0d843c5919f0e9a103ca9c945b238e05946be8d751a9e06a47c6920d240231bc8be849124623942aa4cdbb1f124934732878d02ee1e2c8cf874d2746103c07e8e8b0f2a207c77f9295238e40846ba908d0ca619649188d492a9250e2755ceab252139967c4878d1cca01fc0408785249a1e4c6dd916927463e84704878f2a721e5c7c4878d274645a46dd87851cca020403f8793249a3e84704878f2a7209d43c5919f0e9a103c03d87951e5e1d6c3ac86730d12119c3839389092248c46ff93b129863dec781935d1a3e14247a58e4128d94e268b48f890f1a1e4c3ca875b1b761a243c284670e0e1d64704878f04ea39949d1924d1f42020403f953927123a4403d878b233e2c5c3e28f2f0eba37248b48f890f1a1e4c704878f1cca01fc0ab956c9b9348bc5b38ad91f1227f44b68dc911f23714a858d3729ba4e5454391e51c9e45a43c78f29274636ec4c18ee30f161d34207878d0f2a19cc57691e3273e3184780846f280a530c79f9231208253449388a9d11d24c0c80893dd270e44448ac928b15c2487c57a926b16e23cc45ce902b204a2e949488eab0d763db2a9cc78b233e1d3420787930f2a207c1b08f5b2a72516c70391c71afa47046ba8d4f1e063ea2704c793249a39947d08dbb0f0a1e2c8cf874d2746103c7c4878d00fe1f1404091690f2a3cbc40f86731c124ff46dd8f890f1a1e54a2a878508ce1c2c3c58e6500f63cbc9d18f4d09223c0c9ae90909e9b4e8c8b48dbb1f121e343ca87851cca4ff490e86890e163c7c233878b233e1d34207807b11f22c5c03f87c51e5e207c3ad87590eba49343398f4d0f0a119c4748b671b763a444b693a313063b8c7c489fd1b92371469b94dd272a542c4e8878b22d21e343ca8ad915da042c8f18ba51df231547fa8a9d26d650747279011270e473c8229271267648bc3c9533b950a2a3c552933b15c22bd4916928b243e409c6e69029204a2e7498c947f29ed3d367a78c611e0211bca0294c31e9a351c9d49231088a34ec1da92b1098647c2704c79706c23d6ca2d91c702ae35f40b28d751a9e06a470494ad28ee483490084911e0648c47a591931f4548063c5840f0e9a35d4385919f103e48042f98653246251049ff94391d4639dc9154fa1a7461e2c2078f890f1a01fc3e2807b0f2a3cbc3398dbb1f4208e4a6191e31fa953dea7b92b0a43b1a243858f1f28aa119c3c5919f0e9a103c7c4878d00f63cbc40f91c702ce05948488f0324394246344878b081e207c3ad86730be63d2c9d89193298651b42849090a43b1e2ca2093ff1d4643947f18d71243a3dbc9d253fda7461e2c2078f890f1a399403f87c5010201ec8b487930f2a3cbc3c2924d0ce636ec9fe810702ce478c6ec9588a7fb47147d0823929863f56780939ea38b020403f8f5b0f260d843ca94550f16467c3a6840f1e5e207c339945b238e055c6be81651aea06a49068e09238a124478192311e96464c7ea51c58f16103c3a68d7528aa467c40f92010be6194c918944127fe50e47518e77238a4c1c90e86c527494806207867327623dec9008e771e964ffa704c793035238247d48f0323824ff4a33833d221156261b0829728b53ea60e98793034a353c13a840f1f52) (ReplayFast.packedGroup 4 0x2b646dd8aed13fa49343ae8e6522a63a2c07e817711f254143c5840f0e9a260c6968d372a1653749ca95490f1e2a1c83f8c2f23ca1e5c5b38e4f1d224df46dd8e6522d21e4caa4907f0f2e1a247c4878d0f1e30bc74593a3249a05dc3c5874d081e03f43ca881f0ce6467c383922f1e5e01fc7a78f890f1a45a473280fd2a921e3c617922f0f2601fc0ab956c9e9f3d3c6308f0108de40842f985ef1e064c1c8238ecaa6fb25bc771937d270e550c8228eff1e5e01fc58b92711b0a3d3c6308f0108de11c4a618cc724623cfca68911122b24a2c570921f15ea49ac5b88f31173a40ac8129047174936167c4878d00fe45a43c781572ad93bfe6dd87970d1209d47c4878d22d230bc0bb878b0e9a4e8c20780fd1d161e543398eff252a36148e391cb1a9e0694238921528be331c8465307998e1b143599307265e385c7b1508d8f2e1e2c3a6840f211a4ea4844853d1ec63454983522f8f261e3c926922f1b09552673295491d123e249268e650f1a05dc74593a31b7655243c5874d081e03f43ca881f0eb61d6433986890e0a515479791631e3e4aa4aa48dbb1d2245a47c4878d0f261e543ac875b103e3994382945522c62d9c58b807f15b227f49268e8b11f254148a989831a5a34dca6e93952a1625bc771937d270e4a9c727878b1e4e)) (q (ReplayFast.packedGroup 3 0x26ec8ac8a8f11d2198c741932720364d0c570911115ea4a2c9358d6f1b722dcc79891e71b854b1e92692c70f0a36ec3c5874d2746103c73287950ce617846ff938f1aea453c8cfd19f1eae3c0c9ff4d758f1611bc6ba91c718c14b1e7c4878d1cca36ec9d187950f0a1e2c8cf810d0e9a103c33985e11bfe4e3c7bd8f570c8218f49ff92c708de11848e585090a1e43ec3ac8e030db212b49bf53658f2a39946dd93651f121e34a57817701fa1e2c3a693a3081e178479793c0a95f1e146dd878b233e39949b293a30f2a1784a574f2f8f163cbc8d1929508e2472a6ffc5ef1bfd39969d191691f121e343c987950ce6) (q (ReplayFast.packedGroup 2 0x1e643ae8794a49b49347328f2315da45a49b2878f1e522a1ca538dbb27461e2c89a8a9d207a3e244fe92c71d1623e4a82898322a634b469b94dd272a4c0c9f490410f1a05dc07e874d081e3c9c4e88d750f2a19cc2f08dff271e3dec3ae914f1cda3cbc31e919f1f02331c4b785090a1e3b8c6e78b172762) (ReplayFast.packedGroup 0 0x1e243c08787249a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000800000000040001000000000000080044000000050000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000800000000040001000000000000080044000000050000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000800000000040001000000000000080044000000050000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 54, 86, 90, 103, 156, 174, 215, 235, 251] 0x800080000800000000040001000000000000080044000000050000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

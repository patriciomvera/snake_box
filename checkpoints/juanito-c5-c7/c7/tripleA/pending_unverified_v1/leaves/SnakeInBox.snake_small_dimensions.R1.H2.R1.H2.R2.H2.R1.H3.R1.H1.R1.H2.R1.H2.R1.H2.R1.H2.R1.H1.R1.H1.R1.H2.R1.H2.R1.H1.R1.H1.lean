import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xb956b2d4)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x1358ba)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc21742884d)) (.fork (leaf 0x13a2644a815) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfbdf025c)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd259d338)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x129e4c496)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x11e23445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x12c828)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xc4581300)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11e635468)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e23a4688c9)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x108609264)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdcdb2362)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13466127c)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x5d03a)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb212423845) (leaf 0xed5d3254)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0xbe57523a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x117e2826c)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1422744c895)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15787e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1015fb260)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xd75a7248)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13d8ca)) (leaf 0x1e23b4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15e23c1780f)) (.fork (leaf 0x340580a012223044010) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x121812)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124e42274)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11a884)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10ce12266)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12781e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13be704de)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023e4788e1)) (.fork (leaf 0x14622c42883) (leaf 0x14685c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xea5cd252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xbbd702de)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x114e2226a)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1d638c35863)) (.fork (leaf 0x13e2644b893) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfddf425e)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd4da2246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12c6514a0)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x5a09406805)) (.fork (leaf 0x15a27446885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda13425845) (leaf 0xf4de23c2)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x120810)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12163b272)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xb0559232)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x10a60d418)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdf5b724c)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x137e6827e)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 19 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xf3)) (.fork (leaf 0x19226444887) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x19216424809) (leaf 0xf05d93b0)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x11e88c)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xda19431825) (leaf 0x11b62f26e)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x104e02262)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xdadae24a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13165b27a)) (leaf 0x400788ee1d834058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x620b414825)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf95eb3d4)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x122814)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x127e48276)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb6d662ca)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x134838)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x128820)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x142e7e284)) (leaf 0x2023fc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 4, 100] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 12 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 36 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 34 2 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1458da))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1298a2)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11c888)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x113e2026a)) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1b634c2d853)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfcdf225c)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x123896)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13c8c8)) (leaf 0x1fe3c4778af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x5209404805)) (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf3de03be)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xc6d8630a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11fe38270)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc708df)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10960b414)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12689c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f84e)) (leaf 0x1161f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x64048)) (.fork (leaf 0x12e23c43883) (leaf 0x148860))) (.fork (.fork (leaf 0x19216424845) (leaf 0x12b826)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc057923a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1378be)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13225c4a889) (leaf 0x158880))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1035ff260)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xd95ab248)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13065927a)) (leaf 0x2023c4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf85e925a)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xcdd94242)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x126645274)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xb4d622c2)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10de14266)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xe2dbe24e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x142854)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 1 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x54028)) (.fork (leaf 0x18a23444885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12a8a4)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbd5732e4)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13683c)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x19a31446885)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xffdf825e)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd5da4346)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x12d6534a4)) (leaf 0x1e23bc748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a2344280d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf5de43c6)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xca58d240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12363f272)) (leaf 0x1e23a464869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb255d2b8)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x1338b6)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe05b924c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x10617b) (leaf 0x13a66d280)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x19226448889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xf15db3b4)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc357f2fc)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11d633270)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x2bf))) (.fork (.fork (leaf 0x109159) (leaf 0x106605262)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdbdb035e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13365f27c)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x19231c24847)) (.fork (leaf 0x16a25449885) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xfadee25c)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x128e4a492)) (leaf 0x1e23b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xb7d68236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x110e1a268)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe5dc4386)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x145e84286)) (leaf 0x1fe3bc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xe7dc838e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xba56d2d8)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11361f26a)) (leaf 0x1c237c6e861)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1aa2644a885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfc5f125c)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd2d9e33a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12a64d498)) (leaf 0x1e23bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x2a04c02803)) (.fork (leaf 0x15a23445885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf35df258)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xc5d84306)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11ee3646a)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e23b4688cd)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a412)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xdd5b3364)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x134e6227c)) (leaf 0x3e83f07c0f51e43906a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 2 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 31 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 37 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05404805) (leaf 0x43)) (.fork (leaf 0x3105209411822042882) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb214424845) (leaf 0xee5d5254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbf57723a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x118e2a26c)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1722dc4c897)) (.fork (leaf 0x1ae2644b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1025fd260)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xd85a9248)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x105177) (leaf 0x12fe5827a)) (leaf 0x2023c4768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a624c29813)) (.fork (leaf 0x1a626c4b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xccd92242)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x125643274)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb4561234)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x10d613266)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xe1dbc24e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13ee764ea)) (leaf 0x1fe3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 66] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 8 2 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 14 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x4c018)) (.fork (leaf 0x12621441803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbc5712e0)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11562326a)) (leaf 0x20238450861)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x13a25446885)) (.fork (leaf 0x16e2644b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xfedf625e)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd55a3344)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12ce524a2)) (leaf 0x1e23bc768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11e21c07807)) (.fork (leaf 0x13a2344280d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf55e33c4)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xc958b240)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x12263d272)) (leaf 0x1f23c474869)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xb155b2b4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10ae0e41a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdfdb824c)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x10317b) (leaf 0x140850)) (leaf 0x3ec3e07b8f21cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 19 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 39 0 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x7e07c)) (.fork (leaf 0x19226444885) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf0dda3b2)) (leaf 0x1ae31c43847))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc257d23c)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11c63126e)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0x105159) (leaf 0x105603404)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdb5af35c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13e84c)) (leaf 0x400788ee1d83a058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13a25449885) (leaf 0x151872))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12e8ac)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd0599244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x128649490)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x11b886)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x10fe18268)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xe55c3250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x1438d6)) (leaf 0x1fe3ec778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 18 4 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 9 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x2023fc788e1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe95cb252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbb56f238)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xc216428821) (leaf 0x11462126a)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1aa2744a885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12f82e)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xd45a1246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12be5049e)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x11221404805)) (.fork (leaf 0x15a2744888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf45e13c0)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc7d8830e)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x139842)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x119802)) (leaf 0x11519b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c416)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xdedb624c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x136e6627e)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 35 3 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 0 0 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x70060)) (.fork (leaf 0x18e23c43883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19216428849) (leaf 0xefdd8256)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc157b2f4)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11a62d26e)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1722d4548a5)) (.fork (leaf 0x1722844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x131832)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x12581a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x130e5a27a)) (leaf 0x400788ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1422741081d)) (.fork (leaf 0x1a62cc4d893) (leaf 0x150870))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf8dea25a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xced96242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13b846)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xb5d642c6)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10e615266)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe3dc024e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x141e7c284)) (leaf 0x2023fc7d8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(inc h 18 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 36 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0x5a034)) (.fork (leaf 0x3105209411821441004) (leaf 0x1478de))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xecdd2254)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x11d80a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x116e2626c)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ae2644b887) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130830)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd65a5348)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12de544a6)) (leaf 0x1e23bc688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xcb58f240)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a8c4)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb355f2bc)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10c611266)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe0dba24c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x10a17b) (leaf 0x13b66f280)) (leaf 0x1f23dc6c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 29 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x15226444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf1ddc3b6)) (leaf 0x1d232444849))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc3d802fe)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11de34466)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a2334648c5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x107607262)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdc5b1360)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x133e6027c)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xf21a42c849)) (.fork (leaf 0x16a2744c895) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xfb5ef25c)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xd1d9c336)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x10616d) (leaf 0x12964b494)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0xb85692d0)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x111e1c268)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x144858)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe7dc8250)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xb9d6c2d6)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x112e1e26a)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xfa1b42e84d)) (.fork (leaf 0x16a2644a885) (leaf 0x153876))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfbdf03de)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd2d9e244)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x12a64d276)) (leaf 0x1e23bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15626c4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12c8a8)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc4d82302)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11ee36270)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c2374688cd)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x108e0a264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xdd5b324a)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1346614c0)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 2 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x60040)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeddd4254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xbed7623a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11862926c)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1722d44c895)) (.fork (leaf 0x16e2644b817) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x101dfc260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xd7da8248)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x12f65727a)) (leaf 0x1e23b4748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e23c2780f)) (.fork (leaf 0x1a626c4a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf75e73cc)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x121892)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x124e42482)) (leaf 0x1f63bc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb3d60234)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ce12422)) (leaf 0x1151dd))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12789e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x13e6754e8)) (leaf 0x1f23a45c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(filled h 31 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x42004)) (.fork (leaf 0x14624c42883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x107145) (leaf 0xeadce252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbc571238)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x114e22442)) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x19231444885)) (.fork (leaf 0x13225c49887) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfe5f525e)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd4da2342)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12ce52278)) (leaf 0x1e23bc768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x9a11406805)) (.fork (leaf 0x19a27446885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xf55e3258)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x120890)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x121e3c272)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xb0d5a2b2)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10ae0e264)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdf5b736c)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x102a03) (leaf 0x13866927e)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x7c078)) (.fork (leaf 0x15226444885) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf0dda256)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc1d7c23c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11be3026e)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3605009912c25044018) (leaf 0x2b9))) (.fork (.fork (leaf 0x2b0360300590ac15024018) (leaf 0x105603262)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13165b4b4)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x15229c14827)) (.fork (leaf 0x13a2644a893) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12e82c)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x122894)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x128649276)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x11b806)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x10f617268)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1288a0)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x143856)) (leaf 0x2023fc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 12, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xe8dca252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbad6e238)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x113e2043e)) (leaf 0x1c23746c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x16a2744a885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfcdf23e2)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xd3da0246)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12be50278)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x9211404805)) (.fork (leaf 0x15a24446885) (leaf 0x14c868))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf45e1258)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc758730c)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11fe3846e)) (leaf 0x1f23c4748e5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023fc788ef)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c264)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde5b524c)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f8ce)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 6 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x6604c)) (.fork (leaf 0x14e23c43883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12b8a6)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x119e2c26e)) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23745089d)) (.fork (leaf 0x1722644b889) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e00260)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd9dac248)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1306594b0)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc21741081d)) (.fork (leaf 0x1a626c49883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf85e93d0)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xce595242)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x126e46274)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xb55632c4)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10de14426)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1428d4)) (leaf 0x2023fc7d8df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 36 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 20 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [128, 125, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x5602c)) (.fork (leaf 0x3105209411822042804) (leaf 0x14785e))) (.fork (.fork (leaf 0xce12423807) (leaf 0xec5d1254)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xbdd742e6)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11662526c)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13e2644b817) (leaf 0x1568fc))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1005f925e)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd65a5246)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12de54278)) (leaf 0x1e23bc748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12d82a)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xcad8e240)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13a844)) (leaf 0x1e23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb2d5e2ba)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10be10266)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x10817b) (leaf 0x13ae6e280)) (leaf 0x1f23dc74879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 29 2 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1922a44c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf1ddc256)) (leaf 0x1d232462849))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc3d8023c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11de34270)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762744d88b) (leaf 0x63e))) (.fork (.fork (leaf 0x10c159) (leaf 0x106e06262)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdc5b124a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13365f4bc)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xc216428849)) (.fork (leaf 0x13a2644a885) (leaf 0x152874))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xfadee3da)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xd1d9c244)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x10316d) (leaf 0x12964b276)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0xb8569236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x11161b268)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x146685286)) (leaf 0x1fe3bc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14585a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x129822)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x11c808)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x11361f43c)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13225442815) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfc5f13e0)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x123816)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13c848)) (leaf 0x1fe3c4778cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x10a20c02803)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc6585308)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11f637270)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023c4708d1)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10960b264)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12681c)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x134e624c2)) (leaf 0x1141f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0xc3)) (.fork (leaf 0x12e23c44887) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xb212422809) (leaf 0xeedd63aa)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xbfd7823a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13783e)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1c236450899)) (.fork (leaf 0x1422644b895) (leaf 0x18c711620))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x102dfe260)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xd8daa248)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12fe584ae)) (leaf 0x1e23b4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13a2540e815)) (.fork (leaf 0x1a625c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf7de83ce)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcd593242)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x125e44274)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xb45612c0)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10d613424)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe25bd24e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13f6774ec)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 20 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x4e01c)) (.fork (leaf 0x14621441803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12a824)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbcd722e2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x115623444)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x15a29446885)) (.fork (leaf 0x13225c49817) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xff5f725e)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xd5da4246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12d653278)) (leaf 0x1e23bc768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd212414809)) (.fork (leaf 0x19a2b446885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf5de4258)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xc9d8c240)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x122e3e272)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133836)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x104a07) (leaf 0x1408d0)) (leaf 0x1161f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 28 7 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x7f07e)) (.fork (leaf 0x13222442809) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf15db256)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc2d7e23c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1388c0)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1762744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0x108159) (leaf 0x105e04262)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdbdb024a)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13e8cc)) (leaf 0x400788ee1d83a068070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xa213424845)) (.fork (leaf 0x16a2744a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfa5ed25c)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd0d9a244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x128e4a276)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xb7567236)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x110619268)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xe5dc4250)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x145683286)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x2023fc788c1)) (.fork (leaf 0x14621c42883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe9dcc252)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbbd70238)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x114621440)) (leaf 0x2023846e861)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c33863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12f8ae)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd45a1340)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ea1e43a855) (leaf 0x12c651278)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x3a05406805)) (.fork (leaf 0x19a2b44888d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xf4de2258)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc8589310)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x120e3a272)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x119882)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10a60d264)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xdedb636a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13766727e)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x73)) (.fork (leaf 0x13222443885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19214424809) (leaf 0xf05d9256)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11e80c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xda19431845) (leaf 0x11ae2e26e)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1b22e450899) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1318b2)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x12589a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x130e5a4b2)) (leaf 0x400788ee1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1c628c31823)) (.fork (leaf 0x1a62cc49883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf8dea3d2)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0xcf597242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13b8c6)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xb65652c8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x10e615428)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c124e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14267d284)) (leaf 0x2023fc7d87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 30 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 76 [80, 92, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 36 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x5b036)) (.fork (leaf 0x3105209411021441004) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xecdd23a2)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x11d88a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11762726c)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3345688d)) (.fork (leaf 0x13225c43817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1308b0)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x124818)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13d84a)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622444788d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf6de625a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xcbd90240)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x124641274)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11a804)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10c611420)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe0dba372)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x13be70280)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 17 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 20 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 7 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x790da1ac35061092)) (.fork (leaf 0x19226444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf25dd3b8)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xc458123c)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11e635270)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c2364688c9)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x132834)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x133e604be)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x19a32c2684b)) (.fork (leaf 0x1aa2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x104151) (leaf 0xfb5ef3dc)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd259d244)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x129e4c276)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xb8d6a2d2)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13583a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1448d8)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 18 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 5 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x391450189f3133e33144d48997133226244bd8973094e2052662ce131c9638f47208cc91c8a38ec501899f140a27b472789d9137e331449b89491c9a25644b4897c9c9f27cc4f889c710da2722726ce3d1c82332471d89f313e226fc4e089ad135e269c4ca8cc5126e25244ac896912f225c44b980c1099e205a662c9af135a27cc4f8892f1262030c26888169c97384c72589ee9c27278470989e29c97392c7228e4913ba277c4e389c9198a25ec4cc8e43137e391e4d68869135d390e4cf89a8998b27244e3897110ce25ca724ce451c922602722ce451c7625aa722ce451992256a722ce411c8a252a725ce3d1c95390671e8e41127138f671e8e3f124938f671e8d7f1c72243c4888907121223e447288df109a2382725ce4b1c8239147248e3b199227144cf89a9138626bc4d689391296256c4b58981133225ec4be897112e625a44ac8949126e24bc49880c909aa205a724ce491c7625b2724ce4919922572724ce451c922532722ce411c8a24f2720ce411c7e249a720ce3d1c82245271ecd7f1c7a23ea6bfc8f31c1a23d2725ce4b133e26aa725ce4b1c8a392471d8cc91c7e38f44cd899d130e26246bf8927127a25344ae896d12fe26044b9896b12b6252c49c8925198a23ec487890909522052662c8f3198a23d26bfce411c7a244c48a890911f635fc47a4e4b9c9638ec6648e491c8a38fc7208e3d1c72260c4c2897112da25744a6893b127a24bc4938913122a241c47e802111be2392722ce3f1c8a24a271fc91d1c1e247a725ce3b1c9625ba71dc9611c32258a725ccc91c96257a664c9511c22254a725ce491c96253a724ce491c8a24fc4a0892f12522474664891e9c97392c72489429c97392c71d892c9c97392c71f891a9c97392c72189049c97392c72388f09c9732e465b88dc9c9338ec722892a9c7738fc71d89189c7f390c71f89029c87391c72188ee9c8f32dc65a88da9c8b38ec72089169c7738fc71d89009c7f390c71f88ec9c8732d465988d89c8338ec71e88fe9c7738fc71d88ea9c7f32cc65888d69c7b38ec71c88e89c7732c465788d49c7332bc65688d29c6b38d463c4e3798ee38d64178c749c5338a45ac4e339c522d5a718ce2916a938be7148b529c5b38a45a84e2b969e38a64128b4c9c4f0024448800a9c4b0024447800a9c470024446800a9c43001444480069c3f001444380069c3b001444280069c370024437800a9c33001443280069c2f000443180029c2b000443080029c27000442f80029c23000442e80029c1f000442c80029c1b000442a80029c1720c441388429c1320bc41288409c0f209c418883e9c0b2094417883c9c071da40054e018ece002a6ffc765001537f63b1800a9bf71d840054df98ebe002a6fbc75d001537d63a1800a9be71d040054df18e7e002a6f7c73d001537b639d800a9bd71ce40054de98e6a002a6f3c73300153796398800a9bc71cbc0054de18e5a002a6efc72b0015377600587290011376e00587270011376600587250011375e00587230011375636780069ba71b340034dd18d96001a6e7c6c9000d373636380069b971aac0034dc98d52001a6e3c6a7000d371635280069b871a8c0034dc18d42001a6dfc69f000d36f634d80069b771a640034db98d2e001a6dbc695000d36d634980069b671a440034db18d1e001a6d7c68d000d36b6003868b000936ae0038689000936a600386870009369e00386850009369600386830009368e00386810009368633380029b3f15ec0014d9d8a12002a6cdc5070015366623780069b2f11b40034d9588d6001a6c9c469000d364623380069b1f11940034d8d88c6001a6c5c45f0005362622180029b0f11040014d85885a000a6c1c42b0005360621480029aff109c0014d7d86ce00226bdc365001135e61b180089aef0d840044d7586be00226b9c35d001135c61ad80089adf0d640044d6d86ae00226b5c343001135a61a080089acf0cfc0044d65867a00226b1c33b0011358619c80089abf0cdc0044d5d866a00226adc3310011356619780089aaf0cb40044d55865600226a9c3290011354600483270015353e00483250015353600483230015352e004832100153526004831f0015351e16580049a8b0b240024d43858e00126a0c2c5000934fe16180049a7b0b040024d3b857e001269cc2bd000934de15180049a6b0a840024d33853e0012698c29d000934be14d80049a5b0a640024d2b852e0012694c2950009349e14980049a4b0a440024d23851e0012690c28d0009347e14580049a3b001414480069a37001414380069a33001414280069a2f001414180069a2b001414080069a2709b40004d1184d60002687c2690001343613380009a1709940004d09831a0002683c18b000134160c480009a07043c0044d01821a002267fc10b001133f6084800899f7041c0044cf9820a002267bc103001133d6080800899e703fc0044cf181d60002677c0e9000133b6073800099d703940004ce9811e0012673c08d00093396045800499c702240024ce1810e001266fc08500093376041800499b702040024cd980fe001266bc07d0001335603d800099a7000403c800299a3000403b8002999f01740004ccd80b60002665c0590001332602b8000998f01540004cc5807e0002661c03d0001330601d8000997f00e40004cbd806e) (ReplayFast.packedGroup 6 0x34b47ce500584f23eec4145003892a12847035001900e20da77fc1951dfe208a7ffc837100222e44034fdd900220da7f0cfe11fb93ff633b87169ff720ac12e885304c53fe640d885103013fde2c2858104053fd617482ed1c093fce40f88a50b613fc62a38533103606440c14fef8dda1c6a7f6c0af016a38127f5c7770ce21ec27f4c133024e38226ffc5710ada37fc76c4fe78ef23f961f388349fc7207c1ca83b69fc307c42fb88209fbf07b40f988231fbb17e440f4fdb8c4618a47b74fd98d621adc7034fd78d8a1b0c1db4fd5859e0ba418e4fd381763c747024fd1905a1c6c6df87169f9f04b409888389f9b11e47e5c5950b5d3f264098423112610727d5cfab0fa6207a7e3c7b711661eba7e2c81700d6036a7e1c81f033a06f27e0c76f1c153efe338867f1f7b09644154cfd902600c478b8cfd1ad638227ddc7b511821ec27dcc13d1c113ede27788169f6b3ecc1e788369f671fa441a83cd10413ec618d882c9f5f096c4154fad9f52212c73a4fab9dc20e7c4194fa99026336c672802c9f4f038440b4fa599b638127d1c81f1f3a165c0ce88209f433ddc7af8ed09f3f19d44154f9d8376207a7cdc3b710653e6640f8cdd19b206ea7cbc1d310413bd677a88349cb3206c08b8e589f2b0b9c16e82e3105a1c5c7c9c67110553af61c68ebd10653e4641582711f1f081412c4f8d8b6a20527c5c83703ca0e547634f898d661ab47034f87902e13ac44a84e89f0b206c0bf818519f23e0e6b98e089f03036440b4f7f84e209cc416880d0f5d3df611988289ef7205c275889d09dd3de61ba83e69eef1e043be8e0a9eeb20b438b87190db21ba47034f738372207a7b8c78d0f1e382a7b7c4b5097620ea7b6c447089a20ea7b5c82d0e2e232438f4f699026114c7b3c60908353d9641a83c31ec70fac44183e89ec307741004f5f8f0a1dfc7054f5d8236144c40c4f5b82a220627acc81b0ee214ec2b74f57906a0b5479a4f55836e207a7a9c81310a63d3a7a8c3ed10693d3e01788129e8b3d145fb4f439e86311a7a6cf4517f13d2e7a28bfa9e933d0c6244f47902e1b4c25e84e89e8b2fcc70f8bf49e87310c7128c449e83207c0f281b69e7f20d41e583e89df314ec77c4f37903e079479b4f0b9e16302a79ecf0b18193cee7858c0e9e73306c17b8c1c9e6f0e540db4dbd902e13942748dbd1b1a381a79ac3c107cd3cce40b8f291c0e12dc2734f31903206447344f2f89723c747818e1f1c093cb671183329e57178c4104f2988ee123c7034f27837e207a792c6df106a0b944154f23903615b42bb8dfb1df13c861d381a49e3f054c40c4f1d897e02fc4104f1b87ca20d278cc3c307cd3c5e11c88289e2b206c2b685771bf61dec7054f13846e20a2693c8371a4e34ac2034f1187d220d2787c81b0ae622bc2b84f0d8a4604ec40f4f0b980e38846044ecf8a8e3b3a784c81b1ade35ec0c14d75880a35d42034f0786aa1d6c40c4df78f5e1eb46f88df71c153c163758e069e071b5436e8e069e03206408a81271cd13bfe0c9858910313bf66e584a11b8e207c0f28efb900620da77cc5331c153bde03488129deb0e2c1f24eef9c461dcc7774ef39aca3822778c4530cb93bbe30c87369ddb03d427e88169dd70c6c4408e429dd31b947034ee78a6a14fc7054ee58842204a771c82d0dca1b4c38e4ee18f9e1f3440f83a1106d3b7e3ac86770f593b7617283e49db70b7416d881708b620aa76cc5170a16382a76bc71910593b561e287e9106d3b4e0ad81611c113b4620488369d9f15240af8e0b1d9b38947044ecb85520a947024ec9903614dc28585749d8f101c41b4ec586aa0eda761c3770ef2206a760c81f026606f275fc23b10513af63df881c9d7732ac65d4e539ca62f4a75cce5317a13ade7298bce9d6b394c5e64e159c2a2a6a759ce1515313ac670a8a969d5f385454a4ead9c2a2a4a755ce151521392e7258a26998b33145094ea9998a2842753ccc5141d3a966628a0c9d4733145054e139c2627b2750ce1313d53a7e70989e89d3b384c4f34e9b9c262792724ce4913b53a6672489d89c8b39144de4e979c8a26ea720ce4113253a5672089909caf395c4bb4e939cae25d271dce3b12cd3a4671d8964999333244ab4e8f9992255271ece3d128d394672889349d1b39444994e3f9c7e248a745ce3f124135fe6bf88f89d1335fc47b4e399c72239a743ce3911c93a1665688d09d0720c43ea4e8190621f1273fc8310b3539f641783d09cf720bc1d14e79904a084273bc82f034139d601a88129ce716347388395103d39c62c685971cdf06f440f4e6d906e20d41f48301080d39ae0ed81bc9cd3055c40c4e678cd21e1c3db4e65862a349c18c4e63904e204c415820f0c3d398629085251c15397e414820504e208ca72ec8290ce219fc41582050465396e33887770f5939660c8817e9ca72f2470b8bca9c2b2a3470a8a8e9c870c5c4164e499c8a27047248e429c8b39047228e529c93391472489989c83395c72089789c8b3904722897c9caf25c44b98e559caa205c24088149cab025440984871029394e4ca899f134d39067208e3b12d139067208cc912b1390671e8e41129138f67288e3d126d394649789311c9b393440b845508ba204c038881a9c9b01b403a881308b2206a725ccc51c962852662ca071c362822725ce4b1c92)) (q (ReplayFast.packedGroup 6 0x272c74d4e3d9c7a395a747ce8f1d2538f671e8e3a9d1f3a3c7484e3d9c7a3322747ce8f128a3a344858e8a9d133a2474288e2a31b0abc8c5d0911051462675e8834a30f329c6548ebaa08b41144195083a106205a84fc51b213d399666d8e649bff37fc40d4f759dc63dd28c2c47d1039460e23e88149f9b3f3440e4fd59faa20b2807d00f105946060fe88229d8b3b144194e5d8cee397272ace55012d3eae1da88329f673ecc7d54f619ec2208a7a9cf531ce935d66ba8836a2ff38841664e0f9c1e017a8bec1d7104145ee0e88820a2f3386c0885177880a20da8bac5e7104145ce2ba881aa2e315cc40d516f8ade206a8b6c571103545ae2ee8820a2d3177c41051678bc220828b2c25f1055458e11a8828a2c30ed4419515f8ffe20da8aec7fd106d456e2758816a2b300c44095157805a204a8aac1551031454e0a78818a2a31794410514f89ce205a8a6c71f1059452e38d882ca2931c8441651478e3a20b273dcee11cf54516713876aa287386423851419c4a1d1289fc643105144f62058836a277198c41551398cca20aa89bc647105144d67118736a267107440951318306206a897c1ff104544b60c2881aa25705fc40d51298406208a893c3bb106544960fe8822a24708044115121863a20b288fc3eb106944762bb881aa23713a440b511989ca205a88bc4ed102d44562118812a227037440b511189662052887c5af1039443606f8816a21709744155109862a20b2883c26310554416130882a9d073b84741510381b6205a880c717105943fe0198812a1fb00ac4094e119c22118287dc641105143e63228828a1ef18fc41450f584ee09c43d6874d10513b3e0b28ecea1e710dc40a4d9f9b3e1e0c41d50f18cba20aa76ac6770f713ed67da8ed5104143be70e869ca1db1e1c3c4883aa1d720cc1ca9094a08316cc40c4ee19dc24102842c4e51f6e36bc6e89084a1d316f440e50e79c4a0d127d1c58d1f4535fe6bf890c9fc33f8455050e59fc22a8a871cfe1154943865788af4a1bf2bc457b50dd95e22bca86dcb191639436658c8b1ea1af2c6458d5061a0c22cb286ad061165d434e8308b2aa0bf417c5f6505da0ba305282dd05b187d416682c8c4ea0af415c62b5035a06a31fa81bd037190d415682a8c96a1a33f8455350cf9fc22aa2866caf115f1432e5788afaa1932bc457e50c796322c82862cb191645430e58c8b24a183418459850bfa0c22cca85ed05f17dd42ee82f8bf0a173417460b50b7a0ba306285ad05b188142ce82c8c50a163415c62c50af9fc22aaa856d061166942ae82a8c98998b331451250a9a06a3202853d0371911392e7258a3ea14b16f440c50a38a8614dc7054ee1872e3b8441950a186fe0e14704509f8c221dd439b509d8822103c41d509b903601cc1ba817ea1333fb40e95097906e36fc6e18802a12b0ee4419509381e620b435d8814a1231b1440a508f9c9a01cc272508d8afe1eb2845ce4d08a241dc4094e6b9cd6207a844c1811035421e1cc83bca10b365c7035083905a1c6c840c4e509d2374c794507f879238227d5cfab07ea201a83ec3f3106e41ac80b4d939b1e364c795507b8ce220ac0359076a0f30fcc41b8fab20d6200a83bc6711f7e08144155075896e12f47035073905601bc7c850718b16161c101506f883e204a836ce4d08a2116c7c88812a0d7079c300881ea0d320cc1a983b4a0cf0c644165065847a091441c50638782101a74cc81d116e16ba724c813005621140184e879dbe20a271cc56d1035393e40d85330ae938fe27f850303f9394605c8e049c27267c4d24e4b9c9633166628e131c82395c71d8cc91c7a394471f8d7f121a242472788191c72204c02589069c73384c7208e571c76332471e8e511c7e35fc4868909102a10dc4834e4f9c26390472b8e3b199238f47288e3f1afe24344848907087a2052709ce131c8a267c4d24e139c26280475089ff1c9e27526bfcd7f1c723a1446788cd1d0e237c42388e09c27384c7248e97135e26b474c89c710d227227f0cfe110362a7c2c28a9c9fc32a7477f8a9ea0c341844108fe110462ca40ef8b26a0c3418441b8b290bfe2c9a7f0cb291fc22c9a830cb291fbe2c9a82fcbe91c3a2faa82ec83520ba205c60882e7182541766098f251821416e61d8e23187941666268f071895415e6298e2718a9415682a8821106a325476a8c92a0ab32547da8c92a06b40d441a50379906321481b90419f5620da81bd037208220ca817c073205d414e75e83e49ccb0c5418c8e651a4a35047025051826e04bc41c504f96b6182c5ae504d96da2dbc31886271075412e2df8814a0933fa47ad50479c42381a822c3bb072a405a821c591033a207a820cc83072e321281fcca3194940f61ca83baa07702c405c8ecaa07303e42808822a06f320c7708c84a06b31ec75e8c7ca067075441050318252049441c502f86ea0602816c21b107140ae7f48154a05304ac09c8e089f3f09dc7cf502786e23822812c98709462622811c18510b6060a810ca290a4628aa7fcc81b1ff2060a80fcf070f69407616d8834a03720ac33088bd0cbd406620d8812a02f20dc7d59010a02b0ab44194ebf846a212c75f4f078eaa3c1c41950139c7e3942808c805106d403e1568314a01b2d6c30d8b5ca0172db45b78217043e20e2804c1991c11401680287b0a00f) (ReplayFast.packedGroup 6 0x3e746b48f26a413451c4618ed69f1f3e3c41552079fd23d52902c81320de226488a4cfb99f63bca8e4ce4d2391480e41484350c1243da900c82d2212419c69f8ecaa3ff3ddc3db51fd906e1db43b98e0b1eee1ebc6f69010a3f70e6c7cd51f99836477460e4f7198ca3dc463151f7822a45e27b3cf67102547d670585930a6645428f9ce0b1eee1f2c8084f67886a3d9a8f8cd9d22e5477637c91dc9a6f34dc79351ef86a20d2c70451ed98ca1e2c63151eba01e20a28f4c36f1e5b083479651e7905a3ec443d9066a3cb19bc41551e39eee1ec2828cf771fb940c681890511c1147863b8853b1e1d477e29d8e0aa3bb1bcc70351db90423b3c8a851d99a4a38128ebc4931c0d475617982f91071473e5c08b7d232a473a8e9c49f107547468e3881ea39f2e5c5c98bad1752438c8e6d0d117ba2f6c8cc8cc9185e395a8e5c39d1f35471e8e38818a393159c89551c79fd245528e2c049102543ce02590f31025470e6cc8e06a38302440498e04a37f346c68c88331d960e7484a51bd85621afc41950afa15e2e9a8ddcb8b174d38f65c58ba29c572d845b94e8f9d1e2de2717cb6116f1434e8698e2e9e9b3d347155035a1a638aa86fcac321bd437656190dca0b341645594fe19fc22aca82bd05714c142c65238a60a173415c533505d948e299a860ca1d145d3a8e50e8a34a06f40dc7514e9b9d363a8a857d0af21af435c747ce8f21823d367a68f3b9e76417485c9059a0b242ce8599057a0ae3a9675290b0a1073f448414ea59d4a40dc81a509f8e9a427a732ce65105940de70990369aff35fc71e4e959afe3a52720cd7f1c81466e6bf919aa15f35fc85750d79afe435a747cd7f1d1d43066bf90c09e9b35fc7a64f3b9afe3cea82ecd7f20b942e66bf90b8a0b335fc82c50b39afe42ca82bcd7f20ad42c66bf90b09d4b35fc75250359afe40d281bcd7f206d404e6bf90129c2735fc709519d9afe46728dcc6ff0dc546de37f84cca36b1e4431051b38f2215328d8c1f9057546be17f82b8a35b0e1c0b851ab870e014a8d4c3870245469e1c38212a34b0e9c1d251a3874e0ad28d0c3d707a9467e1eb837a9c8b0f4c0d14e419c8239128cdce41136d4676720919c9d2b3a548cd5013a02626ca71ece3d1365467680989b8a33738f44dc4e139c7a384a855d0ab193d38ee71d8c9e9c6b31a471a4e9398d63a4a746cc691d2542d685a8c609caf395c63050bba1763a32755ceab1d19466685d8c24a32f3aac6124e539766394a872cbb321c946565d890e4a3272e145cd519197062e6a861cb85173938a67148b6aa0c341845b550c9a192430a85fd0c9217d3d2e7a590bea31f2af456950a9957a2b5270aca711c2942de53890b69c97392c52c4ea19c96295a74bce971d41391672290a8a027404c4d14e3d9c7a268a742cca119493a2646f8e889d17238474450a791be429a748c8e1214d416e82d8c5ea17b42f47484e8da17a309a664d0bd1841417e82f8c1e9d23417c6114e3d9c7a2632720ce3d1c81404e71e9012a15732448554e3b991e42aa82acc8d20a938d66398e349d2731c471a4e3798de38da85acc352169395e61990b4a1772f8485d4eab97be42ea729cbc71ca543965e28e529d732f0c75c50e397823ae275bcbbf1d6d43465de8eb69d6b2eec75a50cf97723ad2857d0af1719435e86b8b74a15f435c5b84e8f9d1e2d8a86bce8f16bd38a65a58e28a0c32d247144e33968e38ca718cb451c6143565a18e309c5f2d047174e2d967e38ba860d0c11c5938ae59d8e2c9d1f3a3c71550c19d1e2cf2861cb17218542fe58a90c2a18b2c4c86250ad96224312863cb0f218d3d1658690c6a1b32c2c86c50db961243627a6cf4d21b5434e58290da9d1f3a3c8694f4d9d1e2c1a864caef21913d2e57690c8a1972bac8654f0b95d2432a866cae721993cf657290cca1bf2b8c86f50e195c2437a79dcf3b21c1437656e90e09d1f3a3c86e4f3b95be3a3e7478ac0a0bb2b14747ce8f156142e67478ab49c2b2a2470a50b795163852759ca871d653d0e5428eb29d632a0c7584f4995023ac2757ca7f1d5d3ab653e8eaea0b341647564fe194f23ab2747ce8f1fc1416653d8e8f9d1e297a859ca631d1f3a3c522505794923a3e7478a2ca16328c4747ce8f14353a967478a1e9d5327f47544ea793f63a9a81ad0351d493a8e4fb8ea49d1f3a3c75150359d1e27e2750c9d71d4142a64ea8ea09d3f274c74f4e9d93a23a7a81bd0371d393a6e4e68e9c9d1f3a3c74d5037939e3a3e74789b09c273a3c4da4e419c82384a74ace951c253a3e4d08e8f1315404e747898e9aff35fc8094ebb99523aea744c8cd1d11429e4678e889c6b38d48534e379c6e40da71ace35215138de71b9034a16b42d4858505ba0b6415a85ad0b52165416e82d9058a16b42d47a4505ba0b63d0a85acc392169416e61b905aa17742ec85b50bda17a42e282fd05f20b942ee85d8f3aa17b42f479e505fa0be3c2a85dd0bb180942f685e8c02a0bf417c60050bba1763d2a85ed0bd1e99417e82f8f44a1772f9c85d50bd97ca42f282fcbe320bd38ae59c8e2aa187430c85650c5a18a42fa863d0c72181436686c90d4a1b7436c83050d3a1a62c0c86b50dd95b6437270ace15215d3ace75990ce9d633ac48684eaf9d5e438a756cead21c93f867f08a771d553a8e4fa8ea29d37))) (q (q (ReplayFast.packedGroup 6 0x19c488452fba5f64a1c90651cda50e4bec8e652a3a5f64a1c95151cfa50e4bec8e75199a5f64a1c8cc50bda5f642f294dd29b244e435a79dd29b244e3cea859d227253642ca752d29b244e3a92750cea11c2942de75090b69aff489c6bf4e95a44e3a52809d2272025384e9138e12a33b489c8ce50b9a44e4a6c85c4ea3a5363a8a81bd227206d39067208ea8a337489c8cd50afa536489c8574eaba5f63aaa747d29b244e3a3a85dd2fb217542d694390b4a1834a6c8604e57a50e395a82dd28720b5465e97d919699934bec664505fa5f6417a82bd2272536415a7a6d22725363d3282cd22725364162990d29b14414c7e94d8a22998b331451e531d9ae633fc704531b8b82205298ccd8f1ba2381a98bc01110714c5640f839b1aca39ba761cec306ea4c4e40d858522e53af675e8fb51e214c462ff85f5225d4c3e40b907522b54c3640d806f1cb14c2e1388f9f21ed4c2629c852f107541ae726845720d63e02779cd771de54c1e40b911711524462982ce4d08b644aa981c60d22694c06104860b10514bfe5d08649173d4bf608981191c113a5e30290ee9c8f433c75a8e3da54238f2725ccf31c114bbe419906905564bba750ccc51d42290c5208e4b145221cc5154e41a44e39044e489c71c8e3a5a950cbb525422eda97dcbfd25f620a45ff92fd237a20b297ecbfd231a2ffa97dcbfd21222ffa943cc5d25b6316a662ccc525374a6c40992871032286408f8a16a5374a6c40d8a190a3a285a943ca17250e286294dca171eba2862913c8151212241c913843d1031392e51d8e4a9d2f466c74b5243a4864a6c4144db99b7236d480c52f9a2aa215c73452ada4824ab441052f790fa449a97ac8351f6a0b8c7f251f58bd647d2979c98724322622978c8351f6a447a7c7cf8f10554bbe1538e04a5db2d6c1048b5ca133426441052eb814202947024f8f80d63e3a974c83505c63c6a973c16910414b9630290f6a5c742c47f0519d933e4672970ccdf1f3943f6409820521f94b7e7d7887722154b761708e04a5b73b0c41a51f3a3e620da96cc9af098a26b296bd1671b2e45426cccd951b323caa8d0d1a104fd4b564108ef922a141f67da907ca0d70b8c4154fdf9fbe41aa969d07b10514b461038828a59f0e6c73752cd88a2145471c5293869e4a4a92ac81b102e122c88c8e4d08a644ac92a8f84a523207408d92909dcb365477252cb905a452c45f9146a49b493440f52c9902e11447c391191ba6497a963c8ad221d4b1640b845109164462961d0a11da148fe2ea910ea3f70d1c8fd520d97022e5c872882d24d230a45be92a317262e845cf8baf0496438c7048bdd241a48fa960c70722be3b843ee8f9aa57f31943c58c62a3332e045cb8bad21c643945ee9199239e395c5b28c2f1c5a332486d8bdb21c243445638ba9156e2e4c7568b7b14ca2dbc5b6862f24594a8e4168c2925454af60b98a74a5772dbc43c8b6ca5732d6c1078b5ca56f208c95ac1e522454ace0ed9122a47f2ddc8cc8b8f1cae2eac91f52b1935e12fc4d65249a1b6299492490e0a55f2adc5635249a4922b1a956ca5d1d9e296a955cf0722c14aa610390eea54f306c60e92a585fa0bec70252a3a4d2473a950cba110fe2e7a94fcee922954a7629d85330e8e1d3470550a7a14e1054744529b96b6184c5ae52999c163ddc3a387b6a52f1d343089134a2c7458c43b8f12a52b2e845cf824d048220e2949c3491c114a4645a910e9be337c47ee51f5a3ea20826f8cdf11df54a3e30e91349cc328ac7308a28a51b2dbc10c8b6ca5172ddc5c75289a14e105c74452879eba144440d52859036499c71c84e31f014a0e30290f0a1473b3485152819f0221a4071527f9c163ddc3a487b4a4fb2e841258b9ea4f32b1c93c527b9c36428293ac4c124e93f266ca8fc8a4f3438486d8e2ca39b38bc5ca8baf21c638ac5c88bab239949de933806b0a2a204a93acfd3097249ce70f8e06a4e32dec5c9509f9c46427a937c60f21dd49b60318067107149ae0308065107149a660d86f1183935c66b89104a4cf39340bb8e38a4cb3be48b3506ba0d620da92cc52924b1498e7839154a4c32e841238b9ea4bf11d42468e06a4bb28ac8148a28a4b7306c60e82eb05de381292cc5271c15495e7c3911b1026393472c525586e620aa929d0ed0bfa4042928cc652142318a927c8171c0e41d423a8fb6a49b076c410524b898212e470352499d5a2ada923ce8d1c7549169108e8ca4872d6c1038b5ca48329740b18a5aa47f43446178bdb19913bfe77f881aa47b39c47e18820a3df04640898fe923de3d6a91dc5490a8e382a7aecf5d10393afe75f8828a47320b47749208a46f205c228923588f6446277bce4d01a23bdc40b8f25223148ce4168ee9228d3df678b8d291ef948c641586d508b613c46ea901aa45f20a4228845b102620ac72fc0491cbd48b652e90a314b548ae67580a710714126424811d209148a687984331eb53bde23e84831dee205a913c90721e62422912caad20862aba911c4910932381a910cc651ebe318a904d2091059487e515813514514876410815b243706648be502d842a40b2774c6e91dd1486605480a31c09485e7cf87aca42b20ac0378f8ea3bf45cc72791dea427113c3398e109dcf11247739170a42326bc05b89aca41f2e843258b9ea41b2dbc10e8b6ca417) (ReplayFast.packedGroup 6 0x115c415537797522e9475c8eb726ed509628d8e389b3738e46cd916ca8472f5c7cf8bd4a84301cc40d51d99f324762a0fc2052209354e1a98d529d0f3bfc1a98e86a83b0da4704541ba5b64bc2a0cc4532766206a6a9c67710514ebe7708f070fb6449a6b8cd711f793d767ae93af1035455e40b911922ae3dea6b0cd612256354c7c252278cde19dc913882b05b620b2a0bc43f1029505677f85812249504e5bb90d1172a2ea2a08cf070fbe45827f1cf070fc616d47f14f2f9ef6446405d8f2ea5674acc411524990422bfc9a39248a7d3205c36d93e8a81f081c88353f585b64fd2a06c7e522cd502e23e8814a1fb393422891c5a38a43f2a04c2d51fc9501e1e38fe4a80b19c4880540387923f92a00cf031d2d4c5e4098e7519824c5a9ffccdf1f2d4ff61e082d11fc938067009174a7f73f947da91daa2af1b7483a4d019026340473a884b22ad4fe67928fe4a6d73504698936aa7ef20647f492f8a7eb09c488453f3903201249e051eb9f3e19c433791eaa7e320d41e082d11e214fbe23e8814a6f74dec41453ed89123a5a9f5c04910514fa622d9118a7cf20cc1a98f9aa48f20dc74291ed248d4b7e8c686c1105935ce4158d731afa4b7a8d2d1a503ed4f9640d877522e540e641b8efb11964572792cf252072205a6cfc7471b3d4f8e251881e9ffb3ff441653e19e0644629eece4d27b94f7e1a78fe8a7bb3c9406b9118a7b73b4c89653d99e4a4f5e76d82dd22314f5696d8777279220aa9e9d17d1af63e5a9e8cb8925762e1a9e7c7ad1bd61ec29e6d003103e411c7f48f26a5d34b6c97453cba79620d29e4d3c910694f2e1ba93c985b63c6a9e3c8351d7a220c97853c5a61244726cfc5392612367c33487b2a787206421a843710524f061a991529ddb3bb440a53bf8f0619a43d74eff8b0a3bfa9decd4322154eee4108ef920ea45d445d9168a0d7114483553b9906e43b441d86ed22bd4ede26f8f80a76b1d443d653b386ea20aa749c8171e4a4c3a8ccd04f23314a1681c9284a5831c449605255a58a495282dd05b1d2533166628a54a63f33145294e419c824c7a9d8c19d221d4ebe28c881ca0730b9c41a4eed8a0a3bb441151fd918a47f29d3d3a7105947be8f78818a0d741ac40b531ba636206293bc58524ed41268248818a3bf477c40d4ee79dce206a842d085102d4e169c28836a72b4e5440b5391a722205a99fd33f10253f462818fd0a75316d440e52cda59a206a90bd2db242d47868f0881a9dfb3f7c77e52f9a5f22062933c58524cd47267ae91c8a5134a24409539d903a20549ce85b5103d4e769ce882d10464ea440a80f32072123c41586dd275e16f440c53af9046045c43888132252114c0ed93ada60e20829d5d04320654ea64119181032220642de8814a74f0b447f28d3f1f614e963e187bd22c14e8e3d988cb0f594e861e4911ea73f164c887539d906a20ac36e8823273a1f0c6dd86710b564e7c08b88711c7e204c8928453272a43c406a83771e354e7e40c85bd10294e76247882b0dba4e7487786171026045c40c85bd10294e7635a8814a73716f440c53999d1600547484dc196de18d45b6537f971e2e449bf8b889de319bc77850f9a1f2370487b538583de4e129cbc353055a4582782c6e71e094e56245845322314e4e08b8812a09f4ae4827882aa72313e423e9118a71f3e146ab912aa71b205c27d9118a717417c61853898b7a205293dd27b1ebd4e1e1568828a40f481c40f5385872a3b429c1c45722dd4e0621a843f1ea54dfe5c392bb1c554df61788838a6f744fc45e90faa5c3339c97053799c9a01cc71c537797b64cd2728c0b11ca14dd675c933517b64dce8688eb725422e929b8c1691d994dbe17782eb23ba4db670c8e049cbf397c4144ef190561824778536b99be38129b4cdf31bea40427e8cf2506163f428f9c837101247ca9b3c5ed10394d960c891249acb35a46b28ed0a6c74a1c4165361906a0b5c79f535fa2c234ac89350bba32a2eb48718bdd175243445ed90bb174a433c5ec90bd216a30bc9aecc3118523ce482f535ba3363a549ab92f2a6b326bc4d692b11fa62082766d22d265e3b32971d0db21b22c0486e934725c54d5e4d78f1d13594d566169353a0b6319a990c8131d1600647484ea79d4e4c829a8c4dd22cd4d3e29e816ea69b34ec69c8f8aa697083c40953499466292a9a3ca5d0a7a296a99acbdd2176332499a533ba6762dba9a2c81709f648da9a1c47f1c0d4d067b58836999f333c41c533f808600348ac533d99b233847a9533b8c5e2db299cc6c310294cde40e88b52665490e4529110a5734ae49218812a66b30bc72b5259945649645145333903a1454245910ea663468c07e5225955a2abc912859710414cbe52e8a5b1b1b14f40b688209b1f363c6c69110a65b3fec88591071c9a40643098812a6570e6c893532986ea3c6a993cc2f1d2630b482d532599c639ba991cb6f0c562db2754c2ad20d147961ba91e4a08f125c8234e15896e12f47ec5047894a411c90c502786d6409a6eac82d10663f541768e05071e43aa88dcf0322353bce67c8ef29e8f3d1c40b925f249e1b649834f9f9f3e19fc416501b905619bc80d90f11baa181470350d7906e20d41df8ed11ada447a7a8c835077e0da47a852278cf619dc884531da25a4c74895520d905a0ba47d852879f3e)) (q (ReplayFast.packedGroup 6 0x49e693c9488a97f0e741538f9a9b13362478754bba8fe38b45bd948917262ddc5d794baa97b32748c34ccd97022e5c5be8b93175e4394a099375173e2e3c666944316ed3afe41482a71d7e3e6a96fd2df0d7a3e6a993ccc920be4c9aa5dcb8f28b552e67f4904922a952dea458ead1d5e29cc92090b0a4e720847f69272a96b504c74653499c5a3a749129445269152ce5cc94aea963204c7488e8b001e005441c54af9c5e2e549bf94ab975e52aaa1cd439102552b651994891496489471654ab9ca64dd2939d09919fe45eaa19c9ad28ae50cc93954a9a6a638daa53d4331c0d529682491c6a947433ca4354a19e8a51648cc549f9e8a516686a947ea477297491d8a5aa09b20a45c3904d28b1515e4d78e51135951665c99458a6fb0bd49be5469948620645328ead29162b1c8668ea11e8a436c86a8e2d28fe5224a3451cda1ba40d48e68e2f27a22e54a2b5317827e4c5aa49ca5d14b605aca49549d9d5a522a9c2d385103d52467a290db21aa38b4a3f9490a93735fc74d537194ba4dc452d5499930e12944c45497872a3e6aa4ace2d2911384621c8e10a927059c41c4fa79f4e21ac8815491a912504a9ccd477149e52147a19481159e3c2c74a8e9d288a28cc5258a6b1e92520c5658f3d218a38cca3e8a651d5a522c56390e1218e4354a3f8b81172e42dc86490612326204c6bf8e9b21824b8c716948916fa2e4c5d78e5326ea2e3c5bb8e2f20164e647a6548fa86626b2a46d0b11fc1463e7d087b29bcf46244198395224e4bdc78390fb21ee1ecc6f38df323bd4cd678387ac9d533aa44194ea790660ab49f352499c5e2e549bf8ba926e62e94a3d90cf1992521c617905f185a416a957c04922a5416e636905aa3c338e48f08ed8a09f413c9575441a09e5102912d22524914dfe827937ea88b51147535423a8464cd285dd42321754b8e91292e2a5f7508c97d51cda09e508c8e652a3a8464a8a8e7d423239d4666912942323314a6e9129445209e4a6a79dd225288a3cea859d44521653a96a228ea4a173511485c5037a88a40da74dd4451d3538a68278e28a15f413c9129445215d38ae8278e2a9d57508c7554e8fa44a51147474e2fa09e38ba8cbd423232d415ea2290569e9b4894a228f4ca0c3413c8305059a88a489482c4fe1a44a3f8285bd0b7244a463a854d225216e42a2a45d225156d52268278b64a90f508c5ec4cc5998a29b2720ce41147152166628a6ea907489455c5481a44a2aeaa3fd04f16cd51f68278b68a8f7508c5ed5479a8462f72a3bce41146d51d66369246a8e7012478f547196de18cc5b6546f97262ddca2bcbaf28ad4c9640f83890716481c7f493251c0951b608a811d1c114a2e991928aa5ef4bdc84a519fa33e09faa19c9af242250ca740d1891d013eb64098ce51f5937ae3d88deb0f5951ae3a388289bd737ac6ff4ebf9a663afa942ceff250951a65c090c32825519e35d86c120d220a2a32cf111aae3f9294fc82d101a4a7a7e2c2e31f89518e7ae88a3221d518628d850d1c15504ea118b8116fa2e645d690e31ca64cd48e78bdb27a2504aa2fc3951cdd51767f48d369f831dd47e04d379a6e39baa2dc82d185249a49ba545996ee515e5c79375a8464dd2a2ac81b00e64222723d1bb1c8d514e920922d103551467209445244a413ca118a37149e29a47a48ab915963cf474a8e9d1d4e28cc5258a651d5a2adc56390e1218e43545b388211602484486d8d7f1c5a3a6c5b290c116fa42c45c98fe1175e437472990351c5e2e3c9bacbab26e94dde81292f3103d4c7e72090b7198a4894827942314da3d0c55d8acf215242fc8308a431472293c5348f4915722b2c86590ad1c662da48c98ea3149629947568ab7158e43347a290d516ce2e045cb88191d42436c7168b6516fa2e4c5d78e53263e2ddc9508b8f26ed3a869128ea0a01b206c791889f22e54ae6445840ca63f390466290b72846413c912918f14da3d0c55d8acf217e41848c88a431472293c5348f4915722b2c86590ad1c662da45bf8b9721ca20647518a4b14ca3ab455b8ac7219a3d1486a8b6716f62e4c5d790e3266a2f6c8688bab171e2ddc5b28e2d21b63a8687090df15ae3f8490f90c12161458e8b18828a0433be43169308a16f331485b902110423a849a38a74a043331485b8ea1248229ca662ce41198a28dc810881f263e487c52050219c82331451b931f2042290a912d2251039413e82788292572403441550b794da42daa27c813086a51363089018a897454c7809292a893411c7aa4f199e3220d2a23c26f04ea20e2720ce41288b27cc77689f0a5db3a5474e8e9f138e48446bf52afa84620749128abf14ca3ac455c8acb1e7a3d1486a8b67239e2d9471690db2162438475792aea01b40349768812a8874a3480580ab1c095106a118b81172e439440e9225157e473c5d68b6521c638b499a90db17b643848688ac717522adc5c98ead16f629945b78a5d14b637d491d543f8f6650f67af9176a87720842c690750bda3caaa1cce8b00363a42a1bd323209a1934703543598363c1460e543389922082a18c391106d50be539924114c94aee5c08b9717322e1c95d8b7aa8033f64a008e06a6ab332482f8c2f26a950b61c98ec6a6534ca441a542b80de061aa14c8150b762072961d2c3106d4d2e309934aa84f206c96d83691c72) (ReplayFast.packedGroup 6 0x3adc72b8c2f217a38f6a518e3d1d69392e410839d07363fb49e98e4b22f9462e7cf830f220146f68de918aa8f338649524f439c0a4a9ca814eb3a3123c1c3ef9126a16b3324a51938ba716465a755ceab2169465e8cb90b49caf3aac72b5487a32e395a75aceb5290d5216a428eb2998b33147a15489a90a3d0a720ce4114a13a8e7208a4ea8ef51dc5275037a06e3a8a74dce9b1d45430681b90c0a1a7434ca444eb99d7251e275bceb728f538c6718947e9d673acca404f439e865202758ceb129053d267a494829d3f3a7ca224d4b9a9652d2682cd05262d47c63c991f09e5f3cbc40b4ebf9d7e20ca9d3d3a7106954fe2da881ca97f52fc4195497a92e20caa69d4d310453f167e28816a5734ae4768542786d6509a9f6c6b727d94ff69fe8834a77f1d1c9df52b5a56a208a9e1c43327854c6e024931a9def3bb477b50a7a5b60de2716cf5d02414c7e77680faa1ab3c943704ea19f3e09eaa3ecf9f04f953a6a74881e9f4f3e9c40b52f7a5ee20ca7d6ccdb1f5950468c49410a78f46249e350539e4a414a719c7fb2411522e52e816514b54a364148b89251a51ba666c6af0d6a381aa60cc1b26de30728e7d1cf29823332756ca4328ee293ca428f4329022b3c5198a4b14d63d24a418acb21962994756948b158e43348628e3328fa20646bf8e9b1d42431c86a947f17022e5c85b90c920c2464c86d931f1c5a4a34a448e0516fa52bc71090a69b97372c81c553daa664ddaa9dcb9725762e22757ceaf291541467749050a19f433c71b9054a14f40d470390a71e75438e8719478a8d338cca3e531da2560dc498e54ab971e52aa853d0a71025490e9218814a76b19dc9da5509a4fa504a976cb0110424bb4a228e41149e52147a1948121523d2c8308b891466292c5358f4929062b4478590ad1c6651f48c98acb1e7a3d1486a947f17022e5c87292111afe20a4416926918523a6ca2890c114ba542452d544b9e02512c9499048a94f52cca53883a9d3b2c0452188212422466c74e94451c82293ca428f4329022b3c6bf8e9b1d46292c5358f4929062b2c86590ad1c6651f479e8f4521aa51fc5c08b97216e42fc830882b176e51a29aad5212a354b3e40f8fe9259e3822723d4d510254dce9b98e4726a954e62528e06aa6f29cc40d922525c64844a4d55359c3a4862a99ce1d2a63261c4c49499092e381aa59c81b088a14e48b754fb94ca53eca5953cda79a4442a53c42f23ae444296cc9ad25b2529a809c99f202554be2e185c5202154b68e994daaa5736d477451d3930e262424d91d2aa5320b437784f51dad4a864e494da9ca7389c7f451f18f3647c47bb5511aa2251f2872d0e51ca64a845d6550390562edca815527a08e4442945d1f9251554967268fbcaa470da441555218cee1d343d6551f9cb620aa93fd1731036393c29d927eaa3b2994a4e551b9eee3eea867ce2f26fe2e545d58ba526e6433c9aad47b290e4d52a8cced9273d541633b9504aa2f206c8b6889722e5475e24e91d6aa2b45cc2e8910eaa271b4436b8e06a893494470d9220a8c351848ef4ed59daa20a2801d003289152ce4108aff2476436ca595511a15a38caa7dd4fb21c1537e6bf94dea12f425c7035433a5b250caa6dcaff28ee293ca428821268e29a47599481159e3c2c8568e3328fa536ca228a3314962994758948315963cf47a290d528fe2e045cb90b71e9641848c9882d24d230a49128e2d29122df4a578b93206a2ebc86e8e5328b63f845c790b116ee53fe860928d29fe3a6aa87d3f31051542ea85882caa1b1abc919550b8d763ff2a84c16702d6402ca5d550790562edc94a9412a0632e845cf927d049a090481854699602464c521881928a251a493e925caa0b1d1c3d74df39d3a511276ac6771daa37cc89b889321f5540e9309412a9b73a54a6d54e1a9c252baa80c82915fe51dc527948510424d1c5348eb329022b3c78590ad1c6651f474a8e9d288a28cc5258a651d62520c5658f3d1e8a4354a3f92bb216e3d2c8308b8723264894716948916fa52bc5c99035175e43747298fe12162430474d8d7f135e26b426384c3209953e6a7c8e08a9ff515c6bf549ba9364302a7ece6f1eee3ecaa7dd49d158d5386a709034a9f30e0441c528ba6ea4a2c703502fa05e206aa7bc8191eb621c478f54f586e60db47f454f390323d6c8a981191fd14f6e97e93daa9e33c1c3db54ef8f3a3f72a5dd05d1d5a522c56390e1218e4b8c86a94baa9db2ebca2d54eb82d23822a74cf5510ea3dcaa11cb9321c62ea48689422a2933c9416e9148a9cf3ba496554e5a54e3864a1a54df9d36537aa71d2db1e3553867f090dca9bf40d4860948d21b95376a2294db9d3a3a7c4e494d9a56235fa806d00d10354346868947aa9af3a6c86054d5809239729d5d3ab1041534e0c89128a85b20dc1e1942ca5c335049708e04a9a3354c99a4d23a24e348c7cd54cf9c9e3ddaa66c81b022e426aa5acbb71056354493e92512969532e8639458a993261c8238988a98f3fd489054c594ba057c52d54c3a16e466c74e94451c82293ca428f4329022b3c85f90611702430c6bf8e9b1d46292c860905d1d5a522c56390e121b638b4a448b7d28262e645d08b9f295e090481a94b121ba42cc7f05349a6925222a59d0b11c5a3f84a4490dd16fa40d4a59500d9df24032a60cd45173d)))) (q (q (q (ReplayFast.packedGroup 6 0x205278ad2cd2961418e17490629a3f207c68f88172b0e208c0f28f15105a03cc8914f15903e3c5468f88172b0e20cc41181e529a6206c1ca9129028a3cdca2f8ce3212a34b440e923d029a052477f835310524244463880d106a4b74974955d21ae0f0c70291d9252620544108d211a06228c2f58f4f0a2a10d46f3910e9a3f347c40d94291046064440f882303ca44a268fc81d103e347ca14882329be44a29f8c19f28bd537e0c8814529bd347e0f288230b762052a6fd4df2852208aa6fcf151066207c1ca909503ca3cdca2f8ce31a5a50a489494df1a3e381478893f1269a20344164d1f9a3e3c42a6fc81f03ca3c544198ff7103a17cc1ca90950292053441a83bf07824a4c70291d91a06348468f8f4f2aaa4b32ad5d5ab10293c5640e85bf1029376640b8e070da64c3a70bce17296140f681e8832a01b40346ec8f14a4f3297452d93470a8a29d493c5215905609c490a534388e64d0a6c6d2e71b193de616d8f78a237446c40b521590560b6c90a528d9d2a37cc7518a691e922b2c79e8f4528b228cc5258a65293a2b1c87090db292a2df46628acf1e1642b4a3490b7217e41845c090c32a76439494694af26b2537a88dd075223537a641485591b3e15549848de31df219a46f487b31b4244da7a8cfbb203e20a41568e5ea7b320d41e193d91e2149d693a89aca03b40747a8538ba1a246ec75a94a3185642f4934938aab6335e499655439c362e4c5d790e510364d1c9588a73295e4dd481a8b8f21ba2ddc7f0933b21623f04a6b901328721144a129542ab5f49bc83a55ada91653149494fd59f3e19dc7ea4ee59dca3eda708c679089a3842ad5c431093e444285acba921a23ae4a2d8ba524b642d2ad4d3e71051408e811881aa84b509440d52bda57a29caad3d2990e9a1eda91ac81708a648d2730c8171b4e36ac239930ea4b34964730881f243e2062786c12b1e1a2062851c45108f63eda6c6cd8d2145483e25b84d71fb2444293cd49d24f2483aad2ccc316d94b9e29e92e6ab47540ca83809f1c0954ee5c0953aab434cec8058828a8bf517c40f559f85a23cfa843c347210d3bc6778882aab3b3ddc3cd928ea087207c70d85931042410c1e481db259d566eac38822a5b34b6470e9456ab3347747748fb0ab2f36fc6e39110ab2b163440f81e51ce5564e2e385d1202d564640c837106d63e9aac7c595228556363ba9520aa0b19dc28585171ebe54147e087b0ab17215c8f793f6a05720640bc817b06d640aaac4cee120714ede72693b69f4f0e6c7d35587903a16ec40a55859032454c7ad8d5b1fd1560616e9580ab070e4c96f55819e4a0b8c7c9914aaaff39347b35231905648c4a005533906a0e2478d549b933e205487090df15b23f84812949b216155ee5d490b121a23f8472b90dd185e40d4abd90bca01f20b4138900ea88b267c40a919b288a3a54a479532a9d73634a75557da04243eaabdd4a326fe2e927d3d2fd238d4436886884f1f4d51466e4937aa57742dc5808f4b104248448cd8d7f1d3e3a8ca448acf1e1642b4714946923263a6c5258a6b1e922b2c79e8f4528b24aeca285535933e20548098e13135e26b44c389892a6202e4a9a4fa7a2263e9c16991c0aaf3204c28a84571ecd352e41b903f29ca352c71d55778f0254126b0cd6122a555d66368e36aae70d4c4145051906e164c2ca9050aae320dc1ca8fa0aadf3c1c7cf87aca387206408b93f2a9c353848eacc1b23aa307288ad1151b72470aab6ce4d02fa38e2ab5d50b105155a66ce910e9ac3358473452bfa0862082717d19b1be628cc52590b9293a2b1c8598fe121be436ca4a90dd206a4dfc7518a6b1e922b2c79e8f4528b22df47178b95175652145678f0b215a51a485b8f4b20c22e048618b9721ca4dc495f4d61828a3582ab3cf09238d357e8b08d5f2129483e41492bb21ca2e1c5be94131726483c5d7904ca8fb20cc41682a51f3634bc7d85397a72e20caa3dc757270e51ea95fd2bf25363ad4746519fa14e467ca3e54019c0e11fca004ebb9c7640fa97dd2fb1d7551d6a3a8ebaa48f491c75d5565a48e3aea81fd03f1d753a167428ebaaaa346ec75b8cc9185e554482d55638d8620a296ed55d25ba3c42ab0ca692909557e5198e40a8df2dfc7a290db172e5164a4a90e516f651baaaec2d707823c4275ad1bb1d69556e52e8a5b265e53aa8c5d1bd2315547e70483692a3d4ba6974877710555566378917ea10f0a9c8435557903617bc22d8de2a9ff51dc5349485159e3c2c85694691d622b2c79e8f4528b22e045cb8bad21c642dc85f906123264654a099487292a30bc86d8cc921c243445638ba91d5e2e4c85894ff16f55536aa6881aaaab4b6c78d55538afa20eaa93d5271ee555466168e3d20bd553e6bf8e9ea0d7206c83594152a9b38e44589170aa974b6c7f25549a4121fec7f54de39bc6206aaa3cd471fc93cd616b8f34aa8b3f946b68ed0aa873be4a8b5541a04244fa9bfce2f26fd378e71c916d1bc63be2810d0210c4a3be2a30d34b203142868508fba9dab206c4148ed5213e518276ac8290e8e3b5298bc435248552d697b91271dbe20a2a22d19b1d2a26bc4d680b925e5520e4158d7306da422297dc83725f651d2a40ca6520ba4cbc92e94d6a8ff43cc78f547b9e0e1d4c8b05007903e20cc1ce90071f353a764e48e9c9d6b) (ReplayFast.packedGroup 6 0x3bfc8389154a62b20549618837072220d41e18ed1262a35346a48cfb19c635946b18b6d070635747638d1318da353cae38c9b24a240fcb05881d1146207caf98a29148651dc40c8ad916022afc85b8f4b1a6233bc7768fc30786322c8938d231f3638ec8c4932525c24a9c9528ff5237a3a3488794d91a7a26b48bd882d18523d7459b91292bf62e7c8cd8f1f20c2065c95e881b21e632f4a4485150a2e4444a498acf102652c48238a691e1601248098f49215a20a45c38e9f159651a433b919114663cf48a68a4b29421b5c5db560b8b7e2072961c8150b7a2072ae3d5c7103220742de8814ab8f20dcae3882103ba38941c88d4f1a92494441a83c325863b446ae8d631aca28a4b0595f31dda2db46368ec71602326c81f8d4d2c12322c8938d231f3638ec55f9607237a349c746881d216e20b461494d3102e27249088fed2132466c40a899f2b0e45ec6f988a3166e44a4afd92bd1466557c40d94890b6a2b3c2de881f15b233ec9928f0b217e290c0cd82fb1a7a4d34856906114964a9c5cf8fe728d229ac5bf8f4921862b2c79e8f4528b254ec5bd90e5175a428446387b3229a508c36b9047299244446bf94d7290252dc56390e12a6e5254af394ab171218f45c35423aa762eb487292a7176e3d0c8719495290e436c61790e119922b1c868949d175229945c9922d0e9a2e22850cd4f1a923fac8508bb71712508ab05ceff0c0644a2b04c81d0b7e2052a69c5f329a5581e40e883703ba0f0c763906305da4c942da8814a9a717c4afd881a9cdb3c447928eed1cda20b440886bd2809571e41b96052b8e206caf794d3103220742de8814ac0b17ac40e560399163a9c71d8829170e3a3499d94aaaaa320b479c8c2b2aa13d469668f51102558061ca85bf10653d3670994d721623f8486e8f4cabff063c0f49128abfb07ac07795f2a62f11ec98b4cfb9eaa33ec7ce55fb9046064489455f1a5fa2062afccd6f25b60d4c7cf86770ce220ac1ba881b2bf24b3440982052be251b2afccff70f3a41f2afbc1170322204c89481ad2451579687995e4abeb57bc891547b8ea651ec41955f3ab1e448a9ebcf2527ad4afe2cb92bea8130f1ca0453ffa7fe38127b1cf63106957c66b38f16aa8b20dc41a83bf2a894ed69da94b4a95b5374a5655ef83ca57aaaf6d1011b9a3b5aaf5c81d103e16d440a4f0d94523c3451555e99bae376c92c55e796fa56eaaf2c52b278146060c89180a7834f0440c509b9036064484d4f9385ba0b8c7c9882cabc7143c28a881910260d4ca6a4de98aae37a2907c4d3241d366623b8d989c23160c708548f9b4a523a9a7c81b269e2082af0c837103e20842fd81f4abbf20a4a0b80509cff207c410819d1cfd39de40e88210b2e39da73cc8131052184c73c4eadab963ab2a53d4a710293ca67718f289bd3154c6f4520f9ba2483a821c58f208552d677f94b49a0b050c68252c1a37a4b02acec7972b3936666d38d98ab5f12f4ad7558bab1620627d3cfa710314b2638192c8a21b443440b502b86e240aa6b0cd611031520ea41881aa63b4c7440d4e1189ee3842831d063106d3de67bc8834aaef2034abb54678d7a519a79acf351069512ea258818abbb46f415955db8b6a2072937c48524dd3bae775882caaf3228cabc53b79dda4edaab6d2db2ad957668c492f0a4ef49dc40e54dd9d2a5372a47cda9291d33f667e8f1ea3eb47d4410527f8bd6143c3a7927eaad3207428595692239575e7ef85f522515086991933b277549de93b94209fe3208425b85991fe245a2abdd32f24fa55eaaead1bd2465523ea47926d102d572e74a8df31d3e572c4e455d39c9238128c6d495295546f68de918d1059573e41695cf1ed5574640c81912385573e35a929eab9b20742de8814ab9749b46bf4fef905a19ac7f755c990522e2497d526f8d6e49ba8fdd1fb106548ae4c3922b13114c9e8dd8eb71c7a4c9a700ce011e554ffe67193feab8f17a440e55c589162072ae1d0f31e0e14b48a955c1a8d2413a772c6f70dea20ea7a6d0351e9a4ac4580525f8daa204c781925f1dc94f8640b845b27c156fe31e863b203149d693a89aeab7b5064a4552c98dd21c24964541988a25062a45ce4d08a244aa997d32f2916206aa84c82b176e5422a7dcaff104248ec6628acf1e1642b4a3490b71e9641845c090c31032290c90f8a4b29ae53eaa06cef9281949b64d7924b135953d609694f51fd23ef4883823f24d955d6a558e8cab5f497cad754d9903a16ec40a52419d2a37cc5198a4b14ca417492094d729b22082a55cb7f16ee2e5ca555187a6fe2eac9c54e35991638d471d9187193a55d482a55bb972a2e4c9e88b76a7674ecc7f25083905a205c36d866d08b6420a9d5d3ab221d368641686d91b414a5e7bb8797252d56de40e881709163e1cadb9118ab73472488755b7a39248faa60cf39298220daadacc9b28e956ce829910ea65720cc949932b1c11368641686b31ff9537e68f8836a8530b541f7558fab1e20726f3cf251f6a3c427a7d41328e9435e6c6917ca83b0dbca0e558f8b7620526ccc8211b32364cac74f299dae20b437488211eea3ca486b4d0386a620a43bb866f2669563e83a958eab2320640c895909a434b7498250d79b32364c25b958eaabb30bc75552dd88b6114c9c9881aa123116c8784d1f903a207c68f903d0b7e)) (q (ReplayFast.packedGroup 6 0x4fcafc8f729a573c6c40d92e910425684b0295eb1e22351c7da8d6f1dfe20746958d251c0a39446738cdb015a33948b38f81269e14cc9668813250220248fb8d591ab63ea28fbcfe923ed4a0677f951b1c463fa42df91f7a3ee4caa692c8212c0a0aa4692882d25022034abb958d24c934ae77f82a51a5620b440693b4a21b413ca3a56159afe206ca6b90c113924c842f992cca8c357cca30882103b6205440f85b510395186af595871032460440d9605224a065c52195f5106e57cc6838fdf03b6078ca309615221a20a415391c125b61ddc7c7882b044a01ac7d7961101c5470641b82ad105a20341538fb510363bfc40e91c10a16145c7bb90110f621ed483d83df275d470640d8eff24ce38e4071911308b6138c26f91c11056462c6a1941ea21b3ed440d96052b0e449477f910d1c2e499c72780e322265864048927724021d3498f4e179f6a206440e92db0eee4ba43ba876f10560e241d783b323ea01ac712957701c651f48e08d43078e3ebc7f4946d295b008c78f510d9036561c8928eff103a142c8868de3aaee3f04b0c510d9036207428b8fb52c0a561c892882d054a443493b85570b42454293bc81b2c0a3bfc9a893a31f3e19bc900882b012249dc0715351903658143a38ef926a2378ab0ad5872bea57cc7ef91251a0e20645219181032e076c0f19461166e2bfc539881b268e3314854921f28ee29a47a48ad1217e4184b0289ad233620dc77f8815193620747888fe51fce51948c4838b157e0eac1d783b30b6a58545658c8b15b2432c79e9475215a3d14a3494591702430cad080e322260244a568829170e385c7ae850b0a2e58644168c2b1d96496ca5891eb08b64e8c3a38de2a963388440c921f1486561c59b882b176e0da49308fe923323c7c525801d14663a2ca9a8e9e9c2f561c40c9181103620547088091166e57cc0ed8aff14e64d1c6628a43243e51dc5348f4915a22b2c86590ad28d242a485f9061103a58142da8ad91e7a3d14a2c8b812186078c8cd9125032e57d441b8d071dfe228c4cf910f1c9e38e498992bf08b6111c297882b06d23fa47b98d2d238258644168c2b24b6540ca4a9225149628cc74f94dd2026385c8e95619901a4d52a56d587166e57cc0ed8aff10324604539881b268e3314521921f28ee29a47a48ad11596432c8569469215242fc8308815103a58142da8ad91e7a3d14a2c8b81218646f4afa8837224a3bfc7ef88a3133e0ab41538049105a30a48e09269101a13eca9195151c724c4c794845b088e1134297866b2a06474ca565523901a20647ae850b0a2e3c7c7bb8fe91fd6548aad0c81b2c0a3bfc40e8e4d24ee55b46cd8f0f1056145c7bb8ef923d61ec43d9880d0e8e4e1c416546190365814ac39125103a204cb0a8fe72b0e2cdc57f881b103a204c28a8815224a5814b0a92db2a7e2b645399347243e51dc5348f4925d22afc5658f3d1e8a516464d83b3191651d44519189221e4afc1d583890eee20acb09876f0eea20dc8f68e851dfe267c7da91f51bba1e04a308e4d00c24474ad0852f0a72173c5bd9619055a403c4069577296237c48088b891bda37dc33e87090e06474c27892a0ac332bfc9a38cc5243e51dc5348f4915a22b2c86590ad28d242a485f90611e7a3d14a2c8b812186204c6368829170e10d4abb8b93203220b4615860f29825324a569602a8c320ac40e88130a2a205445180e322261144b0b8f731fd235e48858faf10ee20a421a9460ac2f20ac6968cd91c0a39546a1809b22163ebc8d388771cf1585640d85151dfe499c9669112ac270b8477a554785ae551a8a4cf932b02229c8a450ff9c0a470400b90feaa2719c4a8956119a864702807c82d05b6403ab07c2d91de9544ea8995cea42b20ac1ba9214ac1b0da41f7542395fe29cc40d8821268e33145678a43103257ac90f947714d23d2456590cb215a51a485b90bf20c2464c79e8f4528b231b440e85170a1648847af8e8d0f661d1c6f184e30cb627245db8df31466292ca7d91991afe49849bb4eb18b6a3f34926542f9e9250bc75850a1a83e204a9a6d46d1e3d4636912918cac0f208caf79128aa73125ca9c5609aaee20a2a58c8370dda37c2851d0a3102d524ea6c8822a57b208c0ee91289f8735fca7d560b9e923ac453a934714c955d66368ddd26764884aba4e0f90520ab41a9922ea66f4cdc40950719ec6070c81152e1905a1b6c416880d09f619c4880559fab3e20d298fcf9f27454cc6aee9331263d3b06410858d0bf63caa782cfe51e0a3c947b552518b7a2052782cec71fca3c14792914ca25f3bfc2c0912eab8f1854ae34d27902e17cc9f055c78f8243ba736d32910553596451881c9abb1ecc3a691dea58f4b1c40e52c3a58620d441b839107863b446ae8d651f36205498ac5bf1039359641b88350786359498a8e6d07223b441c18d5d1d8e344cae38d4d1a4e49447f292db102a35341c888192be62074aca9251060620b48de8cef1dda0e2c8c48d491c4a228c88794d90b6a3d74afd9129103e4c94760920725c241c478f881b032e0bec69e81cb21e632f428a8ed9222220e4409853b208e012478788291c9a19dc707914d003a1b648815251903234e4992953f102939b641b8391106a0f0c7688d5d2be639b440a5315902a4c542da881c9cdb20d441b83c3224e3d94736882aa0e3) (ReplayFast.packedGroup 6 0x4e8c78387510e8e1d348b083890716576c70596191c4e44247d8947d1a1a467c12a94cf103e076c41096051df21f948b393511ca3394488954cf8b6a2072ad0d2db2b0e518440c9181103646b4afa8837224a3bfcaf9881d102a0d4cad0922727461d443a3874d2bb6382cb0c8e272212403c117882b2af257ac40c93e723f606b49a655db9036142caed881f03b62084b0291deab4357cc40a881d2b42076c2da881ea00b4e8c3da8f9f101a4422ad0d2db2b0e518440c91811036290c8d695f5106e449477f95f31fbe207441096052b42538480293a31f3e442440695e3299e1ed2802d5f32b0e57d47ef91ad28c22064521918125b65684a7083892bd620841a9881b106e449477f8815103a47c47ae85150a16204c7bb80491e3e548c0d6882d22123b144049004a3e30e2c8c4881b2c0a0d4c41b8eff1146553493391df221e54548f885bf1bda4044a5f9039101a3e92a70c815103a206c4109605231216d456c8abf071657ac90f8b8906a629ccac38837224a3bfc4518c9b0a2e5534933910f2a2a16fc2ca8c8b27ce52fca3a8ee1036240e44c3959929c237849508fa5905a3ec470782eb22263e947c052a1ab0e2cdc40e88151146267c35a90ef09c61c1495054e1a74644d47cf861d1c8e4422ad0d461103246b440e88150b7e41a2a30c81d0b7a20528d6c815103a16f4af98815103a46b40ed85b5103d46b664d95872bea20648d683b3191651d455f90b7075e0eac1c5946118da4604539881b224a065c521883723da3a14af98d071dfe3f7c59b899f102a20744108aff2bd64d1c90f85b5198a51dc56c8acf14d23d2c7858f4920c242b456594691e7a3d14a2c8b8121865684aa38fe525e63ed4a6e8a3314964894a4a95e729c21ddc3ba876f176e47d48e7882d18563b2cb018ce719be02b48ea81311ee5473e934957710522e241568c29239d538657f8ad914e6206c41093472bd6487ca3b8a691e922b2c79e8f4528b24bcca6e8a3314964894a4a95e7198a2b3c78590ad28d242dc7a590611702430ca70926928863b2c7028c29054e34a45c38b6d2955510e41095eb25e653745198a4b15fe29cc40d9347198a2b3c78590ad28d242dc7a5906128ee29a47a48acb1e7a3d14a2c8b81218654ec8729605103a346c05680b128ae459cb0a85332c3220a45c482ad288652eaa70cad914e6487ca3b8a691e922b2c79e8f4528b22df49798cc5159e3c2c8569469216e3d2c8308b81218654ec40e882d185651f4765945719ce337c05696151ee642c409894e0ab43205440e91ad23122084ac388192302206cb0285b507565184afa8837224a3bfcaf98fdf11464b6cad08cf111962034416903b055a20a4700910f257e50347cf90671cca35048358ce51d95503640d960527461d1c6ae4e01905a0ab441488212c0a3bfc28a850b0a2e38046728ecb1a82419c7cf93a30e8e50347054e01905a0ab441488212c0a4afc6738e011d963b646a08747263e419a678d2db2b0e20648c0881b10425814af591ad075e4624afa8837224a3bfcaf9881d102a228c67892bf034e443c7ae85150a16145c78f88132a364faa678d2db2b0e2cdc57f91ad157e20648c08a73103620849a38cc5159e205440e91892c0a16d456c8f0b215a51a485b8f4b20c2290caf5921f28ee29a47a48acb1e7a3d14a2c8b812186511464d95f50766322ca3a83ab07160e24a3091bd224a3bfc67888130a2a509ca8b92cd2a9a41ac7f4853b1392115c66d8f731be634b49b58a331c0a306c5259225292a540c6148c2b055a3b52678d2db2b0e20648c0881b10425814af591ad075e0e248928eff103a33c428a942720d63fa401480251e3d33c6ac391252bea20dc40c918110424b6cad08815103a46b48c4881b2c0a16d456c95eb243e511464d83b3191651d41d58abf071651845398a43237a3bfc59b8ce519e23d7409f94631c9e55349898f730b9e34b49b589af1c0a306c6a28e8b1f024a149db8e7510560da4a368e2523be485c41491e7040a462c8825217a5b61d34b0c92169d172bfc4109347198a2b3c78590ad28d242dc7a5906128ee29a47a48acb1e7a3d14a2c8b81218654ec87280cb003e27247458df3202628cca6b8a4b216248947f0949521ba579c5be903526fe52bca768c2b055a58644144cf1ab0e449440c9461235a0eac40a881d1042460440d96050b6a57d441b92db2b42339459b8aff157e29cc9a38cc5159e2b6478590ad28d242dc7a59061148657ac90f947714d23d245658f3d1e8a51645c090c3288a326c1d98c8b28ea0ebc1c583892be633c40cb91bd1a0e3bfc4cf9521019627246f98a3314964894a4a92a323d61eb49e787b10f0e1df43c48ed92626477c3a6882917120ab4a6d8deb0a72113c8e952a3903220ac5db83691fd23dcc78f8d2d004601240208e05170e4a546a280b32546511c8825521a5b6206cb02881d1f0239d44158369238a3fa44148f731f764dac3c0877d1bfe3b648ef84e309be54843a692179ffa485c8334e75903647ac22d8dea99cb336c66f8ce51ee6050c09f8e74a35b5184ac388192302206c8de95f5106e57cc8928d071dfe3f7c40a881d25d23c6c7888d6f1f6a071c6a388211cfa5814ad083db235a34ac41482ad054e0aac4168e051ca220346738cdb19be3b047c092cd09f6204c7d68f290092))) (q (q (ReplayFast.packedGroup 6 0x207c56c95fb243e3fa41cd819b103629cc7938e090ede336470d8e0b1f8a1d1c40992ed0a2a54bc2e5910eab9b207440a839d0b6a207aac0d5a30f423c1ca3080f3105a203496d96131dda205440e8f9526da4b7c1ce85b5103d560e416880d2c260f0c7f28f952b064db2ad1d5eb2b0e568cb038eff25b651840798eed2b023f941e183bf10425824ae68818ac13207440a958725b64d94af78de51026581c1ca8eff1e6a0e248c4946101e620b44518fe923fa39cc3b785b52c0a16fc9039325221e34b476c93e72c1137961c49189114616f440c95fb1fd2206c73985152c0a443aac0c82d101a3e4cac087fb0f5d568ea3080f3105a203496d96131dda205440e85bd0b6a16fc40c881f2b463f947928f931f2a4db4a8591bd073a56a2ad1d2db26ca0e2440a881d0b6a207cad18f5d1bca16a42d093fb0b7a2064a3080f3105a2034ac38fb507c2476c40d876f0a16145476c8f7725a6204a8edcde51eba4b6c2b481912bf644c47ef81db23b54fee96d94612b0e3bfc45991292256206c8988fdf03b603449fd55a3903a20542de88190b6a207c90f85bf19164b6c9b28abf07125184079882d101a49a4b098c291dda561c59b88a3133e326cad1882115fe3a7477f88b30f2e1e9c89495d7103629d497a91fd28ea20ac409877320a24ab41a994bf28ae4db47f28fb520fa40447ee92df1b8a4b847b595131392195c36b8e191ece53245c48eac9d3b568c4108815103a16d440f85bd103216fc96d961328c203cc4168eed1146561c74e881b032257ecaeb92f5105619c48fe881320a20d4ca5f91331fca4db679282d726da573a828c8292126480a8fec81b00d23962899c773103220b440683532ba2204c89986af25be12c4a89907d240a104c7bb513390263ed44168671101a48247b586e90cae1944a899133082647f297ac821103a20542de881910360644aeb95872bf616d440f85bf25b64d941c4946101e620b44068eed11460b8c97a909b261a01cc8178fe50226204c6bd92931fd253cc7d3922925be3e6c8888efd20a2089ca6d8fbf0cb23daa828c821105a20a433b8ffd21ee18443078ecf20a24c648b554db844e08ac7de4e9dab46208440e88150b7a20642da881f243e16fc6458ad914864b6c9b28abf07124624a3080f3105a2034b099587166e228c4cf8c9b0eee1dd4b02882b221e0b8c97a85931fca3f047bb8e9d10522e247bf8f8f1026536c0fd819114e651d43d7866b0cfa37c42e385fd223a114422289c92a5937c61a9882b103e405c8288df1258248f43818fe921de35e4a0754db8eee20ac17192db103a20542de88192b46208497a88a326ca4624b02910f0b263f0474e88290eea3ddc7bf835317123f942da881f243e16fc6458ad914862afca3080f3105a2034b099587166e267c64d91292bae41f48288df125be51d43d7870321de081c7de910701a601cc6a189c914e64ddca6d4e9da8c203ccabb882cab47207440a85bd103216d440f921f288a16fc6458ad914864b6c9b28abf07124624a3080f3105a49a4b098c2901e2561c59b88a3133e326c90881db225257ec77f818f103629cca3a87770eea4dc441582e31fca0f2c1e493771afe3a7c5198a4b14ca527456390e12b4620a45c395771f82386c82192cf221e073ca698e9cab472b649b88cc5159e3c2c40f921f28ee29a47a48acb1e7a4314a3490b72192418486394591702430c7f4882b24220d4ca5f8e0503364b3c7938e1b19c202847bb95a31efe52547c792e31d124302969d57725a61ebaa89d51310594d96a3080f3105a20347768815103a3c6c7ca94670b7a2062a30c81d102a561ca30881b26ca16f440c5461abe6518440f81db2b420b7441688152b0e57d441b880d22920b8c4158f93224a3bfc7ef881d0eee341c9b28feb1cb64f3c40c877d0fea1d3c8fa4d07a8c2207cad082e310562b64ac395f5106e0b744168815101a452417082d726ee30a47c99125166e267c53995f303b620849a396050eee078c41b880d24d2341c77f8fdf193620747f58e5b279e37ac3be87f51e0e49fcaab845723ea206452189c90e9a1d2c0cb921f10522e2464594bf28ea515c55f9398a8c320542da881cab43205440e85b52b423f947da8f1b0712561ca3088192302206c8928197148646b4af98d071dfe3f7cafa8b37133e205440e881f15b2076c0f1921f10424d4441483531bba53847d891f11eba1454285881300923c7c0d68fe91d8a389c8f94ddd9bba16fc9f34fb19052206cac38837224a3bfc40e94e1200a1e043be91f49bbb20dc3bb87750ede20ac8fa900f0f02203480b535195fe2afc539947729122b3c78590ad28d242dc7a59061103620849a38a691e922b2c79e8f4528b22e04861953b21ca58147f28fb52c263a1441b8c9b103a489c9a893a30eee1dd43b7882b176e47d46ee9577267647cc4168c2b274e3ec48078b7b19164bcc5c38b931c7651d4a6e8baf1466438c5259225292a2ddcaba8b8f183a496c5d5938b0df61bf417790d11c56515c72b90351afe30bc86e90bd1fc2528c8588ba529ae430494a89c926423834708851508a24f129a8c81b1042581440e8f070ea21d1c3a68f9b23ea3be41ce876f1e1e459c9a88e4d1ca15686ac394611032460440d9125032e46b4afa88371dfe57cc7ef8815103a4b6cad08829244e) (ReplayFast.packedGroup 6 0x3a54af794612b0e2074ac089c901a603540638f1b1fca26b41e183bf1afe2084af58e9f1bca51244098e591bbe2062ac0c99f102a4b6cb0995a3106e3cd49bb8e952b0e581c40e8df32892206c0c885bd1031377e2de881c9a6b4b0c7695449957e568c41b95ef207e4b6ca3080f3185203c40769587166e205440e877725d21dd43b7882b176e0e24a24925905c6557c5198fe507860efc4108aff2bd64d1c1ca85b514d2558456c8acf1e1642b4a348d35247a3fa42de88189a6b2cdc96d82e31fca0f0c57f8abf216e207441096050b6a2b647a5906118da57ac1ca83bf07123cd4af796131146326c88792c7262a15a440c8a43191629ccaff9325240e292c71d8f491a3634b40528d351d1a2b2c95393e7252a2db479e8829170e4644a5055a3a5b651840798c29105a561c59b881d102a228c64d9269101a4d948c48389157e568c3c98ddf2b023f947da958310422bfcaf594450b7a16d42df881914862b64645921f28ee3a0c83e83f52bf651d440d8a730ede58149a38cc514d22b3c7a48f0b159642b479e94691e8a5164ab489c91be628cc5258ded1c163b64821910eaad3560c410881d102a16f440c958725b656047f295a30f265184079882d101a3a0c83e95fb103658143d0936523123bb445195692b9e165425b910f0aca13c2ab4d587166e560c57f8815103a16d456c92db26ca2afc2de88192b023f94ad1879328c203cc416880d1d0641f4afd8a732bd6487c52194771042206c9a38a691e922b2c79e8f4528b233145678f0b215a51a4b028c9b0b7e322c1fa94751f661ba47da87a3231249a4b098c291146267c36c84e32992572cab48a331f82292c6f64e83903a20542de88192b06208496d95811fca3ed4ad187a11e0e4d948c4946101e620b44068eed11464b7c7b58e831bde27242f686db1eea12dc887882b22d23d742ab909a9bdf326cad18815103a16fc6459583104257ac2de881925b61e843c98ddf18da560452185b515b23c1ca3080f3105a4b7c7cd8e831dda3dac6f792472c1251d44068ed70dd257b490f9477288a2bfc7f28fb526ca2afc1c4918924d2584c6149587166e228c4cf8df31466292c535960b290a2b445658f0b1e7a42b47a2946928b237b4a19923b0bda1b6488793bb23b6206aa19caff104257ac40c921f148651dc5258a6b2c162b2c79e8f4528b21ddc36b8a75299250cc7e1523b9042377c91d9587166e2bfc56c95eb1032487c5219477288a37cc5198a4b14d65214b058ad11e1642b4a3490b71e9641845658f3d1e8a51645c090c3193651d47f492db1fca1e4c3d18f0701e620b440692691852207440a88a32b7e3fc47058fc11bf2206c53a8ba103225104aeb90109fe320acac38b3715fe2b64af58819243e290ca3b94451be628cc5258a6b290a2084b058ad11e1642b4a3490b71e9641845658f3d1e8a51645c090c3193651d47f480f3103a20544518e1b1fe23ebca6d92fb29ee525440d8a7324493ebe70d8e091056561c59b8aff15b257ac40c921f148651dca228df31466292c53594851042582c5688f0b215a51a47f480f3185203c47d7927124c239f41ed83dd07b2469c8d78f211cf25774a528d1b1a5a07ec73b920aa4e3206490f8a4328ee51146f98a33149629acac38b37133e2054827927129ae4ddca9a8d472512440c01394ac9f5f3ebc7de8d431a1639f48d08ea09fe33934039881b2c0a55a2adfcf0717122e1c118822d04523c7c7c78fbd1eba3934adf5247a8c203cc4168eed101a3b5c3749587166e2bfc9b28abf216e3d2c83095eb243e51dc64588211fca3ed4783918924d2584c614881d102a228c4cf8c9b1c4e4cbc1df8d79078e491c5349561173e4ddc56794dd1e1628cc8568a4b28d2582c5328acb1e7a3d14a2c8b81218637b470594ff1fe227249388b87297e08b41148e05220e3864a894ff1904217b47ba910f1eba3fc26f7cbb70cb22ed2938d53b175a4394a3b8a6921c6413ca4394d7185e35fc664945721a234a45d48b6d24e153fe9bb882d101a3b5c3749269185220a45c494bf1c0a3864a898f75176e2724a7f4ded966e2bfc85b8f4b20c22e048618ded0e8e37bc8088b8916de3f7c5bd95fb1726206c539918c9d075184079882d1dda2034ad187a11e0e205496f8ed70dd2560caf5881d0b7a206490f85bf191616d456c8a43288a2bfc41092db2b023f946368ddf157e49a4b098c292b0e2cdc4cf85950b26544c7ba882b176e27246f98a3314963a0c713932f1c1629943a3882917125732741d46101e6568c3d08eed1e0e205441692df1ed62034af68ed70dd2560c410881d0b2a381c6da8f750b26168495f859f2a5216f440c85bf0b6a57ac96d95811fca3ed46ef879326ca0e24b0988a31fd2582491e8f731fbe07ec80894a51eb637b48798e0b1d06444480c906f1bf61f5c90c8d8722ce46dc6a384caab9b326c1df83c724fa491c9bb94feab074b6cac08fe52b463c1c9b2881d102a0f241e5958329d30e242de85b50b7e206440f8f9b1fd2076ca748d2d2649560e40a92db2c2656047f283cb26ee0f24a308eed01e6568c78387a12b063ed46ef879326ca2afc1c49189105a203407880ed2b0e2cdc40e88a3133e326c77083ad20fa3ecc80b8c8b0dca1ba4a3a95cd1fda381470c95131c0e573c41586d9139216f42da88191486)) (q (ReplayFast.packedGroup 6 0x2064ac395fb103644a40c78eff102a20742da881f0b7e584ca3080f3105a03c40768eed072a0f0ca1f83891aee3fa4a2f819925263824a4b92df29d24b0c79a82d7016a20348bd95491056388c76b8f9f0cee20a46b1840d21ce34f4110902d198e44126b1c8290806358c8bf906504a238ca711c6f10ff64ae48bf8fbb1ac64194128824f105238ce0228f16aa9355244164d7790420f0c4168eed20f620ac3388d77101a53443d892df1c6535deaa28ed1018a35dc8bd5593ab462064ac395fb103644a477f8815103a16d440f85bf2c265184079882d01e203b477688a32c0a564c1ca943f07120e2c71191892a9a499c88792bf1ce616540a28fe925be401c1df907b1056115c91c95451aea3b4416b95229c47564c71183bf20f651e2711cc9b102a20742df8c8b2b0e44a477f96132b462064afd8e4f28c203cc4168e231052586481f8e3b0cee424c5c38abf1036145c2da881f2b260e54a1f838b07125814a228ad918523bb459b899f1fc63fa468c8d1d0782517ca2b92a71f163b44a3c82fb229a508c9619008a87f537ca5a4fe38b6a207c1ca8389264a481c6968d311fc650faa3cc815103a16d440f9593072a561c8948eff2c26568c40c95fb1c9e5184079882d1c4620a4b0c85ad105651e4aa286771036145c78894651f423e2c7f2838b240e1ecc8538d311fc60df48d195dca8f35184079882d0cee424c40a881d0b6a207c1ca95a310323bb479282e11f2a45349f68d1f07c20f8c7c594791e09388ead188192b0e57ec40d881d0a2a204c28b8f5d102a16d440f9593072a584c8948eff1c9e16fca3080f3105a03c40768353297e4a8497b804907123c7c7f483bf1f4241ec4158feb101a3e2caa28ed105ae0344a91c0cd1a263414702507b85c60da47f25593903a584cad188192b0e57ec8948eff1c9e206c40a85b5103e5184079882d106e2034a6896191052564c28a851710263ddc02487b11fd63e4c83d882b06de548aac9d4611dda03cc07680f12c26568c40c8a432b0e44a40c795932bf6206cb02882d103a20544518e2328ce46248874e23ab462064ac395fb103644a477f96052c26553440a881d0b6a207c2df946101e620b441b880d29a2393cb0c8829297e4a84a2b8b891dda03b40788a43031e564c9348c9b191651d459b921f28ee29cca44934714d23d2456890a915b23c2c86490611852267c7118da71b563864a6495cb1c0a28cc5258a65293a2b3479e90c528d2464c55f8ac721c2431ca2c93991056540ca4a9537244a27249b080cf2312518c87e539988ae116c4e493989c472afc40a94611dda03cc41b9239105a20347ca95a31032561cafd881b22523bfcb02961322e614f4933881d0b6a207c2df94d11c9e586441494bf2542515c5c48c9b191651d459b8a43243e51dc5399489268e29a47a48ad121522b6478590c920c2063ca2280f101da228c4cf8acb1e7a4314a3491931c463fb4805961526ee4d841e5918927620762b0ad47714e6522440d934714d23d245688f0b15963cf486294691056515c41692692c0a30a440e94dd1466292c532949d158e438486394592a0e525497195372c2a27247028f75259a41947cf90a0a01751dc539948910364d1c5348f4915a242a478590c920c22b2c79e90c528d2464cb028cd119a6402c9158b7f29ba35fc5cb8a3321ca292ca5d94d721823c544e44e239dda48e44169269103e487c56c8c29103a388ca0f52a19a2a345c1c592ee9c9f206cb02850b1c9d507e91c882b28ee29cca44881b268e29a47a48ad11e162b2c79e90c528d242a4864906115fe3d14a2c8b81218620b440692692c0a30a4a839495244a292c5198df329ba2724a6493771eea4b346d090651f3e204ca0f88289c472b6440f921f28ee29cca44881b268e29a47a48ad11e162b2c79e90c528d242a4864906115fe3d14a2c8b81218654ec40e8cd119a604c491594dd1466292c91294952bce2df4a579503295640d49758b6d21ba3d546998fe128ae3814b0a90b0a47320b44069238ab27561c8948eff105a20dc40694d124d2326c40a881d0b7e322ca3a8b370b6a207c90f94772bf629cca44881b268e29a47a48ad121522b6478590c920c2581461488a3133e4afc2d185a10b2616548038abf2a9a499ca8a91732c322b2c2e9882917123cf486294692326564c96f8e6f224e348c7ca812702620e249678efb2473544c6d192389df751dc9a38a691e922b2c79e8aff1e8a5164a448ad11e164314a34882b2a0e0da4a4a8fe5244a0f1c525937729ba28caac9d587166e487ca3b8a732912206c9a38a691e922b448548f0b219241845658f3d218a51a48c985d315fe3d14a2c85c7103a16542c9882d106e2034a228c29102a3b841cd95931df63ddc3748ee91c46544c70e86b510563e549508db50c3a081c6f08e472202204c1d5918b1f7e01247b191052a3e350c87f52a1902a1ad470e926914e6206cac38b37103a228c95090ef26ee1b64a8189c92691391e4168db50c3a391c880509994e6206c40f921f15b220a440e882125da42647258fed13920f248be80d3019e17cc96792cd1a01394e76c8e531e3d537e40694deac0f4be40d693e6ab4720742de8814a1ff43fc4095613ac26561cad188372c0e20748c492e9103606449288818ac27267c40a92db2c26568c41b8f3526ee) (q (ReplayFast.packedGroup 6 0x204c87384352ae648a2873c81f103a2054451911124323dcc95f910f2c0a3646a2a9205905648146c89238ab3b57bc41b878b03b6208440c88152b3a0d248738f5b1f3652946948cbf04464de6aee95df23560adaacec82d2bde20dc3748f5d10322074704946d25fa386c409881b1eee581484f8eb110523ba4a89835327ce56744158f5b26f2536a9b2d45728c203cc41695932bde20dc4068815103a16d440f81db03f63f7c2df95a31032584c77688a328ce449c97b93651f2a3c1c6a9933506920d3c4148f110f6e3daca948ed71cce3ed46b7878925263fa470d8cf71eee3d74a368cf525fa513c4098f731036362c22295ab1075515ea3080f3105a564caf78837101a205440e85b5103e076c41081fb1fbe2b642df95a314862064b098eed2b0e2cdc4cf839d073606c40d6898728ae519c9b28f951e223ed46b7907d20f21e1c3be87890f021ba437786e52b223dac67b92d91ab533de4108819103a20544518e6925f2455467b90f310523c1c9498813222243dc70d8db51eee3ba43038d9310565814a664d5ba8da356a67bc81925f245549e188291e0e4a4c87b8e1b0c223dda6adcaff243e51dc41094dd1466292c53594852c162b4478590ad28d242a485f90611936322c41b881d1ab64bf455f932b103629cc5658cf72c0a4d1c9128f3d1d123ca4a4a8f4513923a3ca2c929b17222e04a9d95e7218643945d7945b28e956464108819102a228c33b867d1aa61e644148f5b22aa56440248f5d1036204cb0291f5294e4a3e3e0928ea8af205440e85b5103e564c0d6839b073a5184079882d2bde20dc40681db104207ecad188191dda228c8c4838b07523d6c8aa8f5d1092204ca2b8eef1aa23e4c7f28fb5078e35e483c915f1c0a3e7c33b86710e0e1c0c70c9107105220ac95492329f273e4c9b64d519aa2409ca1396051035457e8af94572b462064a30959303f6205440e85b5103e06b41d48f5b22aa21244098f5d21e60e2c1ce80f3105a57bc41b880d1dda228c7da83c720f235ec70286e90dde3864ae78ee92a261c046da8db9105644448378d87205e360422590ec9ddf564caf7883722be1e043c4878728ae568c40c946103f6205440e85b5103e06b41d48f5b22aa21244098f5d21e60e2c8c4839b073a03cc416880d03b62084b098eed11461e743cd936d1dde3ed41e390791c0a1bbc70c95cf1dd236d46dc959d20de362c84e4eef9aa241ec7f2882b204e3bbc40d8ef92c0a4e0a8afd4571aa2568c40c94612b2607ec40a881d0b6a207c0d683a91eb6455442488131eba0e2c8c4839b073a3b84079882d2bde20dc40681db10423f7c776907d22be41ec374882b0ce2544c9b68eb11fca5814813881aa8af561c59b8815103a16d440f959303b62bfc56c95a31486206490f94771042267c0d8898729ba28cc5258a6b290a582c5688f0b215a51a485490bf20c22afc5658f3d1e8a51645c090c32a7651840fd81ad07523d6c8aa8849073a0e2ca2b8389073603cc41695ef106e49a42df8c8b1852326c7d38e09103629cc67b9347244a3a24a4a90c116fa42c47f090dd206a52bca3a5593902a20742df8c8b0b6a207cad18a431032584ca3080f3105a03c40769587166e267c64d91292bf63bfcac988211aee20dca3a94d1073a0e6cac6882b05c6553c9b0838907162afc9398e091fda19dc0cc83cb26ee42629b0d59310425634415954f102a20742da881f29a20e7464d95872b4620642df8c8b1aee51d441b91291dfe57ec521961328c203cc41680f101da2cdc4cf936526c20dbc9958e1b0332586441492a126ee2afc84c558d902a20742da881f29a2561c8948eff28c203cc41696132b4620646bb8837101a49a464d85bf191651d4ac988212bf629cc40d921f15b2290c61480f101da3bb459b899f0ce24f3c939946726c248e47b595ed1b4e386436d953125de27244148b872b1a514c55f92baa4e7207c1cd839d104220b4776838907162afc9b68fed07920f2c70493771c360664b0c90989fdb20847f68fe522f649cc7c154d1ab0e44a477f946101e620b4b0995a3103235dc41b880d29a249a464d8815103a16fc64594752b2657ec539881b0b6a207c90f8ad9148630a407880ed1dda2cdc451899f287e4b7c6918389157e53a4415867124723fac72d92092a523dac9e795ed1b4e1df43c487f70ff21b6ca648ed913924bb4b0c958d1c363b3477392bb170e18f4888921323ae4ee2a74d4611dda03cc4168d77106e2034ac391291dfe584cad1881929a2205496f8f95103a16d42df943f2b262084aa794e91a220f2c05a92111fca094caac9208aa9f0f2483d4d11871220742df8f9b1a4620842da920729d2382469683cb24e548465db9587166e564c5808815103a16d456c95a31486206440f921f28ee57ec539948928c203cc41696130b7e44a4a1f8abf159e3c2c85694691dda35dc41b880d1dfe534496f8f9507123e6c9348c9b191651d48548f4b20c22084908881b031e511461480f101da267c6a68133240e53a41e580b524c245ec6888b6d21ce2dfc3c590c31f761ec48ca8b890cd619f45cb8bad21c6521c6178cc921a22ea45c98b7b28b23d1479e8acb1e9229a45358a5d149614c42a08a3323a6553a688c82d101a330c832917f0de2344476b926b1f3e19dc8828221105135deac988212b46) (ReplayFast.packedGroup 6 0x205267bc1ad103d4a66a3094192b6f5184af7819109b2522c94895b724994246a30882b0eee4242ab9d58f2251515ea2b9460aa9b518440d877708b65532840d5ef21025182a1acf39286a20b2757d49d1d5e29d49a390b09b135184af7881b088e36247db5563a37a0ef484a83532ac5497e9e190f32896204a87cd4612bde204c4148453272a182433790f924bd3b5e3f09160a0f7204c0248d609a433484a304f958b4e3caa8fed1bd23123b843ec90949a6b20dc0ee8d349eff3ddc7bf5365a8c217c440e54f7903239a4a7b834925f9515e416880d1ee946068c088229ed3518408b88132b8a3da2acdd5ef138d5186af78816a473544c3579238abdf20d4af7883328c2566aaf7c81d0b7e2052a37d477291229a47a48ad1159a432c8569469215242fc8309191158e4334a4d946ea6f3207c7cd8f731a5a029c9bc53e3a4324f8aac9d2bf1ee5568e0248158ac27076caf95461903a2054a308eed01e620b4b0995a3103216d42df881f2b263f7caf781fb03b620dc410880d28ae4d948c483892b5247f47ca8fe520f63dac76b957325323fa48e38f070f6e1fd467b5299905a20344518e2706d60da440d882b2c0a48e42ca910f0a16145428b88132532543aab9d1fd28c23bb4079882d2b2657bc41b880d102a568c40c881d0b7e515cad48f951fca4d948c485b5103e076c41088a31eba55cc1b58369103620acb028fcb247155ce7ae907b26ca4624a3080f3105a564caf78837101a07ec40a881d0b6a207cad188192c2655cc40995851e0e4cd41a992930f6e20a470d9296ab0b204cad18819102a20742da881f26ca0e247f491fd28c23bb4079882d2b2657bc41b880d0b7e515cad48f951fca07ec451958524524444902881d102a228ca308eed01e620b4ad188190b7e515cad491111026564caf78837101a41ec76b86e90dda57b4a948f6b23fa3e547f29365157e0e2c8c485b5103e076c41081e1243e51146458ad91486584c07880ed2b0e2cdc4cf8c9b06ea51d440d96051d62443ca5992bf222a3dcc726844b197a127caa9941ea0f747f4a308eed01e620b4ac995ef106e203440a95a3103220742df94572b523e547f29365071246242da881f03b620840fd9613114619c4335867d1aa620ac1ba907b10363fa48e39585294a58147ae90f31026443c88894b3257e3dcc24f849b261220ec2be9172a3fb2054a3080f3105a568c40c881d0b7e515cad49587166e16d456c881f2b26076c57f9365157e42dc7a5906107160e248c495ef106e49a441081e103f6290c90f9477191630a407880ed1dda267c64d8fb507c20f7c8fe8f9f0cee19c46a98829171220ac7cd8f8f29ba3d7481793472ac22b3c78590ad28d2464c8d483c71af235ec88590e700e651d40988a731df546a67c78813103e206440e881511463fa47ad9229044e44448838d43235140be415881b205e05d46bd94db23dd47f69b283df07c23ed440a946101e620b4ad18819103a16fca2b95a907124624ac995ef106e20342da881f03b607ec7ef96131dda228c7b58ed723fa537441495671e0e1edc3be87812a563c247f48cf6aa573b64a9555679052208440c88151146454c8e3956721e6389cb0291111b263ba46da90f70e9a1d1c8fa54dd905a2064ad481db10420d4c9f393f727824fcc113822b2ace35e440991072c0a14547589238ab5346f435d95a8a3fb3d749b283df1f6a2afc1c583892312326c40a881d0b7e322cac995ef28c203cc4168837101a16d440f81db15fe20840fd8fdf2b46206490f8ad91486584c7769587166e228c4cf8f6b1dae47f40d581411fd2261c713932f078e35e46bd94dd173e28cc5258a6528ea37b4a7f87812a5651548448ff92afe20aaa95c8212c0a47d4887874d0b2a54ac89a4dedab0e2cdc40a881d0b6a207cac981db15fe2b649b28abf1042568c5218819243e51dc9978a692c162b2c79e8f4528b255845678f0b215a51a45328d79173e35ec1e38e270b7e515c7cd83df07c23ed41c5946101e620b4af78837101a49a40fd8fdf1916584c6148eed133e326c63694750f6e53fc6f6874d2b4e47d42c99455176a491a8fed46101e620b4ac995ef106e3bb44068ed70dd24d941ef83e107160e248c4945703f6205440e85b5103e16fcad1961301e247f4ace8d1929e23d6a68cd5a3102a20742da881f28c2564c0fd80f3105a57bc41b8eed101a3b5c37491fd2ae63dac7ae936507be0f847da838b07124624a2b81db104216fc40c88a321e6052c8888f9b2352346468e95471e5258146798d909e53204c416880d1dae1ba4af68f6b103e076c7ef881511463ca48878eb1257e4454a898f731c9a585c8814cf399e6208440f882d102a58142f6881b02ea440c72a809d013246c472295dd1cee536c7b986d7208d46a67ae8821106e207c40e8815114639f4873921907b60f646798f7323523c8495f8e2d1cee443c0ba8ce719ba17b4881557390322124a2551fd9eba4d941ef9587166e205440e85b515b2207cac981db15fe2afc85b8f4b20c20e2c8c4945728c203cc41695ef106e49a441081fb2b46290c40c921f28ee16fc6458c291dda267c64d932f078e35ec534956126ee2b3ca6e8f0b146642b452594692c162b2c79e8f4528b22e0486190e7022e47f45399605244a518ca3a94950b2a544ca8450e7902a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x228c7ae92fd1af216fc88591071d4e393410395f72031564e4158375102a228c9c981912b26204c21a85bd1a923d74ad892fc9a9335248e3559390560dd440a8191022e352487491c6a3eb4ca4ac791812bca03dc7cf8815272657ec6768191069e0d4c6a9882923ca19bc41582db23ea207c0f281e103b6564cb0793cb1ef246241d483af1f6a448469f85bd1a924a4c7f48e7d1cd20f6c8d391ab1cf2343caef806f0082333c0c355dfa8c2207c40995df25d63dcc95f8cff2666408a73ccffb1cf2441a6a4c82b114635e47848ffb2216441c4098e4d269614549e19018ab27207c41583531052228c7ae811725fa05044098435265a35e411f824904860fbc41c918907160ea49759593221d47d62da8814a6535184ac788152bf617b441081db0b6a207aaf2d461102a563cafd95e50bda20840ed85b5103d579640a958f2bf657940ed85b5103d5796af7882d0cee20a4338882b06ea425c41b88c7102a4e4cac795fb1fbe46047768191104257948c490532bb2519c73092330f7a1f0497b9329202e204c3c0877d23ea3f2aaf2d4612b362054451882d118e19dc41488212bca4ac48cd8df315fe19c44158375212e20dc9348b89176e30a47cf899f2726563c8c08eed166e57ec0c88d49103e2b6490f955f1466495408b92fd10262afc2de8eb1265e49f42df90b7148655845348c8b1e96292c56790611e1642b4a3491931f0e3b8c6be86d92a62326c6bf94d7221935f6a30882b211e4b14919908921de35f410391649f0f57bc338882b06ea354c40a958f2bf63f7c8c08eed0e161c1c96f938d1f0e56dc7709038a4ab19dc4148d530ce220547cf93932b1e57ec8c08ced1dda06449f9d5ef105616f42df915322aa4fcc02281ad1026449c7cd92550712089c79294f4abcb57bca30867110560dd440a958f23023bb4afd81911eba4724af291191f6e3c9436c870b1fca41d48888fb51df935262da8814a12f2054ac795fb03ca16d440f4fcda8c23ed440e882d1eba045c97e8813077e0f2441b8821101a17b47e690971ee956f6a3095ef1f6a0dd440e882d1fbe56f46a48ed31af6208470485ed1e8e33e40af8dab0d5a4544a2b9595106d3526a3095ef103a20b481193370be64ccc40f8fb71b2e07947c49457106d4ca6a3095ef1ec64ca41ba848b258a352497e90712b7a4eb26a4d4611af60f2484488210bda4f726a6d1bd26724252736d4611e4a1b6c7365393903a4e4c40a8d4f1a9a352499a881f0b7e4caa99ac5b510294e4eac7881d27262084afd81db103e16d440a52c5a8c257bc2f992c4a727518440e93931026122c1c59189069235346a4958f2bf646046768eed032217b499a8f5d2522443c7e6881f257e07947f481e107363dcc41b88150b7a48a42df94f71f36335465e91bd2222486482384a5273a0dd416a90651ed220a411582ad044e544c8834f699dda3e6c8de911119aa3d747b48231265a0c349bc53359a9a352499a8fe9103e4ea440a5335903a0d248aa85bd10294e4e40e83491a9a35240c881172726207c7f48e971029385670a9460a72716d440a512da8c2393422d912ca66f51840c3913100de17cc99b55b9ab722074ac795fb03b6207c2da8814ab7357bca30881d2b1e46047768191104217b4983915b0baa56e4a0c9393266956e6aec95b8a66b57bca30959b0322563c8c08eed10424c1cade8abf216e20742f6915b0bb22974958919b1be64cd49878e1f15fe2cdcafd837506e20dac636882b24ba116c519955f14ea29a4ab08f49159e2b2c85f90cb20c242b4a348815133e3e34a4c950f1afe207c56c941b29ae079479e8c9b05a20c0418582d9149a3d147028c1b18562994a2c9321293a54ec5c09057158e430c7f090e121ba436c869903516fa52bcab293151915506ea30882d0ce2506c7e8550f9f6a3c42a0dcf8d29bd4cd6af794611f6a4ecc99a941b2a1e368c6d3958f23023bb49788f631e220dc4415939d1de256149ee93e1103a20540c8912d274a3e1474b8f0706a620a4337860521ee43cc21d8d609d2f16f48aa53a590264ecc70e958f23020d249d290ef1d2e4c0441480491c92421a9d2d461274a1ef4184912725c250c2843d46106920644024908702b238147798d6905a234e4970913cab0b5184ac288210bda2072ac2d58f2bf6076c40e881f0b6a2052778d4611056114c30b8ef121de43c4414867106a620b440e82ad27494ecea308da31b4e3c9478193b2a66b57bca30881d2312543cac791811dda57ec87793352b0a204c94c841922b617b441081db2486207aac2d5ef266a20748c4958f23023bb4afd958522b6470c2b3910f116a175492651c3abde563c8c08eed2b0a456c08b93351c9a4624a8790ef0712369c0c88fcb225a20ac74b864f260220a41a991c300924b1c0ac85d51f0a35ac4108f131a6a0ab4a2b5585a8c220742f688212b0a205299ad5ef103a563c8c08eed2bf64c1c41081db103e16d440a5585ab1e57ec0ed881f0b6a20727e5c3752619543eaf7958f2bf646047768daf102a2074a8793071042076c2da881eaa1f5184af78da51b4e563c8c0950f105a20547ec8829237a1ae4834881d07120d4c9f38db31b5e3ed477695fb032248bc7e5915b2532204c2de91c29f97518472685ed1ef22084415939d08a644b44098ed3009235a40ac550f8d6a) (ReplayFast.packedGroup 6 0x3a6a6f9d59b1be55406acd9500a987566ca61543ba8765182a00d40128c14fa6af793e8a7df4fbca30540ba81651828abd5ef22ad3cbeaf78f2ea7bb4f74a30538dabde4e329c8d5ef27214e769ce9460a7774eeca304e93abde3a4a9cad5ef272938fe71f9460a6af4d5ca305333a66651829a2d5ef26894d669ac94609e8f57bc7a35367a6ce5182982d30528c14c3eaf7930ea60f57bc98352b1a5625182966d2cd28c1493eaf7924ea4af57bc92b5237abde48da917d22f28c14a6eacd929a9e77566c79d50b3ab3642ca752d59b1d4942e6acd90b8a15f566c8575059ab364162842d5ef210941b68369460a30b4614a305075a0ea5182847d08f28c13f6e7ed94609fa73f4ca304f759eea51827bdd5ef1ef53dbe7b794609edb3db4a304f1d9e3a51826ded5ef1b793cceaf78f32a65f1134a30542b888e518267cc6dd28c1456eaf7915a9e073c0ca30514fabde453a769c89d28c1537622d94609dc73b8ca3050978db25182adec6d328c1474636d94609f0b114ca3055b988a25182896c4f728c1549e2799460a4bf11fca3052c7891e51829f6c89b28c13f362f69460ab4722aca3053db89f651829c7c4f928c157064509460ab5b11dca304e9789c25182931c5f328c1483e25d9460a78712d4a304fcb89825182afbc4db28c14fe625e9460ac0f12dca30531d915251827dbd5ef1f6d4466af79118a22f57bc88b51f5a72620d2ae2d461022e5714409535ba72620d29b7c5b510294ca69c98834a30357bc6758d2d26614e4e40a8d6528c220549c9958f2bf63f7c8c08eed03224ca49b7935b231220748fa889d0db61b54416931d06a60ab4b038f5d022e044c948910f204e207c2df93f903ca4f9c7da95f72b2d581e40e88150b6a16f42df9607103d4c76a30936f23ea227440a8829263a3d747b3c1171ecd4c76ac791811dda4ca49b7935b103a47d498e8389102a57ec0c88fcb10264f0c87c920f24c53f2ea30959b133e20549b791f50daa1b74a988e951be6563c8c08eed26524d6c40e8829263a290c7518b870db620b41c594c1157e42dc1c495fb03223f2c5da8e97241e43cc8a995ad076255846458acf2b8216d440f55c1a8c257bcacd8e951be63a8c53486db1856326c44e958f166e079490f81db1fd206bca3a8a3310422bfc1b58ad914964ac48ab8f4b27f23c2c6bf932320c235e485694d723222e7cae0520fa8c257bc44e88151fbe16d440f81e503b63fa4410836b22ae4fe47da8dc29d2f57bca308f7b103a20a498e889d102a3a5c7838e6921e616d440f81db1042455c70a9451241d4c762de88149d2f207474b8814a3eb57bca30935b103a0e241c591892b1e4604776932926de3dec8fa8815272657ec7ef8191223248d472692dd1a42116c409836b263a4e3c9ed88212752207c0f295a310523f3470a93ed0baa3a5c96383a924be549aad1c3532b454d6eaf794612b1e4604776932926de3dec8fa8815272657ec7ef819126b6446472692dd1a42116c89695b906e20dac8138f8527b6057c40e882122a21634aca881f1f9a0d4c8e84fcd902a20a470a8e971e0e3f3430290f70876497a7e6d461102a3bb483a8dc30b7a497a9add46126de4ca440a93932b1e4604afd81911e4a379c36e8f111e3635bc97e881d26b6076c2da881ea6b757bca308eed1ef620547ef882120ea16d42de881f03ca497c6e1536f903a57bc4158375265247d440a958f23023bb4afd936f26b63f3440f81e503b620dc4108e612796573a7e6c5b510294d6e7928f1aa6df5184415837523ea20549c9958f2bf63f7c8c08eed032246241c4936f1e4a3f949ad882d0da61b647e68fcb102656f44148353212e16d42de85bf22aa20dc40f81ad29b93f2e1ba8f251fca3ed41c4932923ea20549c9958f2bf63f7c8c08eed032201bc7e581871da635ec4108e09275214f467c881f22a25654a15535ba8c2566c415837526de3c947f28c9b157e42dc1c5932923ea267c40a93932b1e57ec7ef91811dda2cdc0c885b5103e2b640f2921f03b64d6c4108aff1be64ac47a5955f14664184a158f5d022e4bf42de8813265e35e41e385bf1486558453493771916292c5678d7f2482582c78594d7159642b47578f3d28d22b1c7a290e128b2436c5c094952186564c4148435265a0c141899475183630aca84559390560d4c1389592ab2f44546e1cdc32b2e372c888542babde518441088371f6a0e241ba88150b7a50acaf28fb71ba2364c8888daf1b8641d2af2ce4d2bc950ae9e1925f102635eca154dc3ab2e370c81c4d939b263c247038dc71b953c266d78db50b7a12ac78491c727ee485678390f69e133c246bd81871c9a01bc40985151b714dbeaf79461071246244158375265247d440a93932b1e57ec8c08eed032244648ad908f239216d42de910f103e365c0f288372b9e3de4af2811725fa204c6bd92c52111579689581870ad6158c6bd91c71e0e4e8a994d461102a563cafd881d0bda20840ed85b5103d47d640e91f52652579440a8f9f2726563cafd8fdf23023bb40c895930ce219bc414936f06e20dac97e91d18b6a16f48e8536fabde5184156881511463484b0791191e4a1b749fc91211f6a0fe441b936f20723b842df8f9aab2720549c9958f2bf646046768eed032220ac1ba82db1ef254cc2da881f2b2620a490a93f31056)) (q (ReplayFast.packedGroup 6 0x34de41a9365105620847b183890716076c40e8e2105b620547f283691fd2472c2da8d36a397066c0cc8e051d964a4c8e54d379a6e3c9ab09c83526ca20ac82c88211ec60e248c4958f25663bb40ed881d24c6584c16d8fe5102a0da476188a30b6a4ec496792e72065584e41081db103a20b4ade9613114620529f6d0e91029584e410881d24c636946d491172762584a83fd07f20654c4e77f881b26264fb48b85573905a1af49ed9572ac27492c7cb5117a2b64fb488b5573905a202c7715391ac0a428a71bd4d903b644a29b2d365104636a46d68f031c6e53749c8957310422074af78eed2c2555ce9fc9605229d4e4640a88a310394d966d48dad1e064d9471b94dd2722205271bce3729b2208a71bc81d103638dc41081db2ae6206c40a81910b7a206271bd4d91b5236b478193d11c6e44929e8cfcd1b4a36a477693d09c6f064440c85bd10294e469c8881ca2374fe488d53859b4a36a47e6930ea7a32054451930ea327292c5268a41243e535a88dd4dd1b5236b47818da522365814ae0914ea7e3208c0c89124a8af19dca2b52d18b6a20529c7ceed271e4492933d4d922514ce68de933922c1375ea9d94d9166e29cc40d92e3292a2df4af38dd7295e48b47a650f59ede3eda9c0cfb51e213f5e6f395f722cd3e8e33787472745390e5348f489a5f34bc7214f4f906e20244068c8b193630ac7a74e738b7a20626bacdd11f6d4d768dd935ca6fb16f440a4d179dfe16040fe4cdd8e2a33727ead3a9102933763879118a62b0d4c4148f0723ea07941ca82e9287a20ac98a92db1ead4c561ca81e523ea3c1c1a9882905d250f4415931519ba3f5298acf0703ca0e549d19063106950f640d926329ba1ddc3378e391b364e8c3d985172879337617483af19ba347c80f93150f1610341e08834a62b418c41a4cdd8b6a205299ecce9267a0702674cce919ba3d4a8acc829055a4562a82c83529b2208c0f2839520c6065c0c79505102a4ea47cc93151a2e4ccca31937d1eaa338ca2f537d872a3e6468d9063026205140a1903d1ea64c94008937d1ae9345e4518d17072a39cc7d18145027e338490c8fd727024442a82c83505b6460c2df8814a30720d4a6c882303ca0e548318ecb23063bfc7cd8ec521d605141c58e711fea443c8bb850b1ebe54147e38f9f298d44d677f883505b61d3428b8775226a43d493392d0a2df22cc8b753dfa5264f7c9f88ecaa6b716dc2dc881926b620ca861d0c323264f445bf5515a0ea3eda6ebcdd72ae9367640a8435214644446cb8fd89bfb2074a4990e9103247d47a88dfd1f6a367471c95151c1d3676ab885b5103d545640e88a31f6a45cc88795151b3a16d4410951b1ebe4e12ab8ced90a161e04ab85373a6e638daa46cf3d219a2b5c564921f291954c6a988814a5a33ef49a5d34b25a1475e8eb92231ed9456641483531cbd35c66b891051a1e204c8ac8ccb1072003466092931e3d446eb0294dd22353986b028e60ab630b541e5954aa39b16fc40e5059a9b2208a93ccf45218e2c048709107158d3ee65158a291e1a3ee276bd1bd1dad4ffe7ef9010a2bb20dc80888c922b934de69b93fea1732e1c74a8df32abe28cc9588d7f29ae293453594852c162b4485b8f0b219241845658f3d218a51a48c99107158e438486394592a76439485c90db24f2525482c8b7d239935263029074a6bb3adc71e935ca3f3307460d82eb05f620b49348836a86b50d48fc88369f0b3e1441553959e4a0b6c9ca882aa20f417475750cfa6fe433aa63d4c710594fcea3b8e951be628cc5258a6b1e922b2c79e90c728b2522456790a91e16432483090c528d2464c5db882b24fa5424a50949516024b8c95891c6a3332e1c74a8df32abe522456790b7217e418478590ad28d2464c519882924da35fca6b8a4d14d63d245658f3d1e8a5164a609198a38f35fca6b535da17a4d726e3ca4321653c269628812a36716748d9854a9b27173c7db50b39d4a29cc40d905d293a2b1c87090db292a2df4a57903521ba3f8485890b32bd248b2a46d4d729194d7675a935d1d555796adc9605249d478640d8f111ec6447c76d882b25b647826e5cd7f29ae42c47f090dd21ca40d49bf94af17563ad492d93212535433e5d294a3217a30bc7558e8d1c763a14a5e8f39219d4cb616f8ef4ab27322ca3a544d9026147ca26542d906e0bb4a164d27a026535a806d4dd20193d96312862d1edd3ed67da8834aa3b292ca8e959aa9c720d49eb94e31ec93ace41a9189278e379c41594dd223141f67e3907d1d655016a02882ca8c350448024f65a2e615e49e594dd10554f669ec8f65105a4fa4415550d905a4f6c6d5950ca8df16549dd559bab3651ba7a6d59b1e9a5182a69d4d328c14c5e98b94609c1f383ca3055efabde349a851d5ef21453d467a89460a66357bc9985419a8325182a45d48b28c15086a109460a4eb49d4a30508ba1165182964d5ef259153eeacd94faa307460ca30524ba49651829a1d34328c14b7696e94609cc357bc7304e119c22518291ad5ef246936866d09460a7b34f64a305543ab36550ca304d999b32518288dd5ef22354906a30959b24813766af78dd8a51b5184acd928ca4db49b4a3055afab5e5182841d5ef210548c69189460a937566ca4d4e2fab3638baa40d59b2901555eaab9460a9af566ca6b4e9bab36) (ReplayFast.packedGroup 6 0x20d46ba8c2b19362e8490f8a7328ea538c7bb951b2b663ffc96d8aff15b241b4b0792f32331538e93185930a1614cc887918929c556ce41b8f772a363f7496d85650b9656ca771c049103145167058ef922893eae40e8fab0b7e20527d5cfab10523b8c9b2882b1066403c41a4fab902a3eac41991dd170e3b8c9b2882b201e20d28eed49323ba0794af9501d83ca20cc9b2882b1c4243ac81e901d27bd477641b881523ba203c59b881d1dc62afc9f69347291e466c6f990a5243e557cab08acf216e3eac41992b315fe42fc83087e727f2498c7608ad91e1642b4a3490c323ea29cc5348f4915963cf47a2945926ca28cc6458c2b176e498c9fc88370fce38a47608ad91936203c59b8e1128ea3d3ca4a922514964df45214f4f914636b46d294352bce3d3ca558ba1173e373ca1b9527270938a629785fd22cd47767d58833191653648ee93ed1dc620b440e937d10322cdc55f9347291e466c6f98a431d46558456791f514e629a47a48acb2196388415492f3133e35fc90f8a3323262994a6b8eaf291a4314a348ac721623f8486f90c728b254ec85b90c91c52430c41b87e718564fe49318dad1b4a50d49598aff1d82436c56c949521ba2df481a94af193651d28eec8351b5a369441b8ee31f5620cc9b2882b1dd64774a6c8b3727da1f9c645881d105a2afc85b88a318564d1c9fc9263291e466c6f98da905b644247cf8275214a487c8fa955f146629ccab08a69159e3d2456590cb2192418498d87810efa4acc76c8aff1d8242b456c94691e7a430c7a294591cba1d343ba908d2746290c77f912f14964c440f081e3244a459ca4a8551289e56d49b28dad1b4a50d4a8395090082512a72ec78124c63ddc2c993baa6373f1c8008ee11d893eae2df881c9dc74fb49fc881d2b7a34dc40a529f8a163c8a82cc8150b7e20729f6c81527da20cc2df881c9aeb35d488c5417a82e01344144d3791464f6c88b53ed90424fb471b94d910454fb6410881d1b4a36b4ac793ed106a0f0c95988371dda34dc41695bd258a204c82c8389253e203433b8ee3105246f41a68fab2636397282cc81d20b220849f68835078620dcac792b31dda34dc41695bd1b4a36b477492cb105236a440a88a3222e492cab992df0792076c94f880d1dc646f48fd95e31c12066490e917d29d64c4a965c82d101a4b2a96fc82127da20d4ac792b31dda34dc1e1883725be207440c85bd10294b7e6d28dad105a3ba4ade929f101a354c3ca8ee31f664b7c40a4d37a0b2563c41088352566335c77693ed078620dc64d8b37103a498c9b2882b01de205469b9533265a4b6c9e490e91032063c40688091856322ca3a8fd5258a37448515533906a0b6c1b79532a65b416477f8821106a4fb41e4881d102a34dc99683c3193620dc4048c8b28ea2034615926323ea4b34539818f243e2afcac792b301de335c59b8b011faa4cac6a794392ab63a64a47919b1be6557ca448acf14d23d2456590cb215a51a4519901323262994a4e8ac7219a3d14a2c953b216e42fc83090c3133e4d946d68da5286a526c86d949516fa52bca83903519a2334c9158f3a9fab4d944158abf291e466c6f9921f2abe47d45399489159e28cc410899f102a2c045db8dad1b4a50d4710838b21d24bcc5218d7f14965204535942f293a2b2c56390cb219a42b47a2946928b2530c7ea8ad8a65b43a440c4d37903a205469b85bd103134de69b881d20b22afc410883526ca20ac9f683c3106e20549969135279629cca47919b1be60f249e4836f1f72557ca448acf1466498c77f92cd1026563c9598eed114636244cf80ef19ae326c59b8b01176e36b46d29435031e3d448ac87810efa1e1c3c48e111db2474c6bf919314d650bc56590cb215a51a473f8ad920863cf47a2945923663a669be8a42a087386c8218e99265546ce41b8f7726aa1eec6158c8b298651d273fc5b5102934de996881d24c63bfc82c8821106a4d9441593ed078620dc40a913527964f24ac792b31dda228c6c4836f079236b469b88191ea21e043be87891db24c4c8e6910f265616d48218e7f02d246ca89ac8a31dfe498c4159189071243a41ef881923ea3d443c0877d1bfe3b64707910f226a410c7bb532d9042416441a8815157e42dc4cf936510560b6cac792b31dda4fb41e483c319362cdc5808bb7291e466c6f98dad1b4a50d471092db265a54cc9e492f31f7243a46bf955f1466206452191932902535c8fa8a6b285e52dc5398775290a2b445658ac726e242fc86590cd293641848568f4521b651a4a2c9495218653f4ade8dcf18562e84a0991cd2b2553f60ed881521d220643ba83c91fd2462440e88a3078620dc93191172232374c2b293b1221e16d482194fc9f9704747964d37a1d22052b09c1450292053499e8ecaa7db4fb4825881ca7db20d49b2882b20b220847b18abf216e0e241c5958f25663bb464d8b3703b62c0440e948f233637cc7108da51b5a4fb440c8a43243e47d47518a3314e6292ca448a6b285e2b3c56590bf2196418485694692186584c28b937114ca527456390cd1e8a516469b882d2b7a3f2c56c90e121b652546a58f97033606647028e0925260e749618f9b101a57526a5c82d2b7a30a46458c6d26ca36b46d294351a965424406929f246651d46a991bd292d3f2e9d488149f2f3e5c7e593ef222d))) (q (q (ReplayFast.packedGroup 6 0x145c28594d31eba455479b8eff23024864a8283c127ce546aad5d5631ea63bb440a88a3115a2064879911120b216d4825882119c20e54a6c81e52bf6206ca698f07028e3cdc70895ab014602a4a9c8e1d1b42381483193150ac215f42af8e6721e94a8641593c11052412c410956319c20e547a98eed102a228c456881929b20794afd881b0a2a204c28b850b29a63d7470892a11e0e0d3ca258eff028a499caca933d25b615942ab8fc12a96555477a8f571f6e4efc7da83bf231216d4702920f278645449038e1f2b5641d441d8da10bfa5412a25c8ad1eba338440c882b1ea653640f295fb1036145440985171cd2512c71383bf06d255c47e38f9f0cee3fec4168249047e03dc7e7c0ef1f9d499e1ca94d903ca57ec40d94d324ce3fdc0a28e871f76546cab7933d105a3d7c831918322ee3b2c6ea52a1915a3d746708819072a3d4c7768815114653640f295fb1036145ca699153224e3c7c77f83891fd2389c1df957127ce3eea9e0cce1072a3d4c7768815114622b440c94d903ca57ec40d85151026145c28594d31eba01241a98ea727824a8497b8f1f297e20b477f838927d216d47f4882b19d2389c1df83691c0a382c9f38243279e3e7c7fd504b99c20e547a98eed102a228c456881929b20794afd881b0a2a204c28b850b29a63d7471b83c31dfe3e849f38fbb203e1ec48258829224e4a84a5f80491d4e0e2478f882d1fd219c4415820506d23f94ae9c2d527ba574a9f3c5652a963c9488c556399c20e547a98eed102a228c456881929b20794afd881b0a2e142ca6995631c6e0f0c77f8fa10b7e46f440c8f9b2b52407c41693d72a95558e40a83952ac646248de8eed1146145c82c88210b7e56a49f3882d105238547ec8f7b1f6e165441585550abe15946fe916899c320542df88329ea7536495a4ce99f3233a47a98ce11f39416640e90591c1e206ca6c882323ea20642de8814a0b320cc40e85bf1029383e70794d91045383e70790591066322c9f68fab1dda4d1c40e926326ca2edca47919b1be638846d28da91b5a20544518dd9106a4c3c749882d185653646e78b3719362e844cf8abf216e4074874838b2752206452192f315b2487c9c98ea31afe492451994d714e65584534919323da41748588eaf159e3d247f08acd158e3c2c86f90dd291a432486392e3218a4184a2c949528d254ecaf38b7d218643945d68ba921c6434478c8aff206a31b48674f1990660e2c1c4839503ca4d944158e211e320da499291cb28b949267d58eed27da207440a88a3106a4164419901d21d220646d48da524c636b46ec882d2752326c7498e0f072a07946458e21207e38ec924942d2a8a4c9280ecfab1b523bb49f68da5103a498c6d688151146376441690591c1e42942da901ca4932bfc40e8da91f563bb49f68da524c636b44518dd9105a2afc85b899f261e373c5d0883529b22cdc61590591066383c1ca934726ca2edca47919b1be650d471090e907164ea440c8a4325e62b6490f93931d4e3a8c6bf8f4b1466535c5398b872ac229a48c9906120ba42c47579225159e3d247f08acd158e525478590df21ba523485690c7206a51a4a2c937f2186413ca9d95e716fa2eac5d68eb92491383e40a8e0f27da20dc3f3905919164fe440e92631c6e3b0464d8ad928ea3eac77693ed103a228c41a94d9166e2bfc6d48da524c636b46ec8abf216e3d2c830930f1b9e2e84615905910664d1c9b28bb7291e466c6f99435214a487c9c9955f146629ccab08a69159e3d247858acb215a3cf4a348f4521865164a099495244a292c8748a429c1f383c6e6958f166e3eac66b81fb1dfe4fb441b87e71d0a41644198c8b1dda4d1c9fc881d24c64d945db882b291e466c6f98dad1b4a50d4710880d119620b46158835193654cc07793d11c7620544cf940b1b9e2afc9c890a51aea538c85b921f2bf6063ca15955f146629cca3a956114d22b3c7a48acb219643248308d71170e4df45218a4b232a299496d87750aca3f04a4e960f20a654fc99d8ac725e6443c56c9191219a526c6bf92bf218a431c9f994d7259e51a4a2c94391bad465655f9347233637ccaaf9561159e42dc5398a691e922b2c86590c920c228cc5d088151c22267c9318a4b14ca527456390cd29364314863946928b2430ca9d9413232a2eb4a4a90e3290e30bc66490d117522e4c5bd8b6f16da4cec31391450a2e4f94a9f852f15b2474c8e392e29ae33934409882d10560b6c4198271055a01248368205224247ec874836928da35c2707cdcd106e41644198fab1dda2074931880d105a2054a058d751c1e16f440c4dcda7da41644198fab103a373499488a310294ca677692631b4a36a46d68dd91aea20b4707881921d220526e6c81d1f563bb441b94e7157e42dc9f693d11b9e2e8464d95bd1856502c4cf88152b1e2cdc77f9059191620cc9a3926326ca2edca47919b1be636b46d294351b9a145c3a68775214a3844994953f1b124c4c90f8a7315b214bcaaf8a3328ea399c6628a6923a62b3c7a48d7f1e162b2c8c994d721923cf45329061218a5274a348ac72186438486394592826525497185bd1485539e6d28dad105a56f4a734dcdab1e2cdc7d58eff27da20dc3f390591066322c776881d24c64d945db8e211b4a36a49e88815133e3c94a0595bd1b9a373c55f90a52652) (ReplayFast.packedGroup 6 0x542c41485b5103e2b649fe8ebb1ada4764ad68da71b564c3c580926d233637cc8098e9b1c8222dc41991f514e652245258a6b104250bc5688abf1596432c85694691e7a3d14a2c953b24d242dc85f9061218636b4a98899f2166326ca3a4dbdab5a445c40a85bd1032498c6d68dab1b7a53744158da7261e492c41a921b9d76462445b883310424f548fa85ad0b6a207c0ed8e3726263d8ca9983c91b1a486c99551c58afe407a9ffd4d91d763bfc7fb92bd27fd52466b69490a82f581c8ba55a3a4c63cccad19514a7b34f647769416a7f335b48ec91891852446440d95b9265e29cc97b8ee1157e20cc8ad882115fe4ac49a393f92c0e47148cd881f15b237cca7d93fd073a20dc702880d1f123fbc990925320263a6c8c98e4114d6582c9128acb292a3cf47a294591b8e326ca3a4dc79ada579c55f90b71e9641845398cc5159e3c2c856946921862e248c493fd106e49a46e394ab0f8237047034dc79ada29cc6628acf1e1642b4a34953b233637cc8099193216e42fc83090c327fa20dc934899f264a371a8e2c5b510293e4641582db1f21562697b93fd2b1147669ee8c8aaafb206c4148e11103a3f3495b95b90a2a10d484f8eed2a4e12bc8b792272af953e675d81991cd53cae4cf8d7ea97b3aec6b68819106647d45398c8b18da290cab194bd1db13c760cd8ce9028639ba918cc2b24c147368e68814a82f53647b05063a92a49866b68bb7157e466c6f98ea314d23d245658f3d1466292c532949d158e438486394592a76579c5d790e316fa331456790b72196432483090c31b9654f468ed1f92a053df679295d322023e7c7be4f23a84a3c8a94fc81b18ca318c9108785253d375e70994d718da290c6eb8e8c9ca73d7440c8f070e8e394a721d489159e3c2c85690c516023cf49a38e431595517e85690c516022bfc9a3945ea52728ac51481391e1a4974949946d071247a2806c81b29ba498c80685171df134565db882b1a2a347493090b4aa3320743b796052a323f02981c74d0a2e4c0aa2fca651d5550ee41085fb2875464e74d9192a64b16f440a53fd90660e5497b4d6da9b22cda75dd4d9104553ee82c953d102955d65218819243e51dca448acf216e3c2c86490612186579caba94faa0b74a34a3a55bb96fa579c5d790e32b753aae52188191e7a433456b8ac7243e535ca5b55bb9e724dfc5d294a32b762eac868905f185a31b466490cf185e47b4755905b1d7554767e690751ef53c268de870b29aa3c2292cd19b1be649647058a332676547295bc81d10365814adc90a3266614542e7916eabc33cec81a4f899f12515a8d2c815103656e491b90a3086a45bc6db90750b9a370a73dce7b234a57829d0d3a1106936666d58d98a9534314a34516f903645bc88e516ba12e43ba840d26321014ef6415942905aa4ef2855c3fb21554c7698e916aa15720dc81f83f72156318ca5453dd903a16fc40a5253a786483c41b92531edd5456b029514a6e720d482ad04b0b02208c82a81e51fed415640a881d0b6a207aa5ed5e92676535c5bb90b1171e3f845d590dd1d7240d4715935da6ba3a3471d903f297a203482a8c2b26e5412e40a881d209616d440f504b902a2074a6c85b520964f741d583af055a20a440a881d214a4df415291bd10464adcaff81e51dda0c0c18480f71ada4b6c7f393fd077e4c926b6c1e52bfa205440e90a523ea0e248c488a324c64b344098d6d1fd2481c992945f247a0f048319463221e103478f9563282e01043f987ef2222129424b923120ca45fc78e8f2b033202f4a7c4d6d877e10346b68fe4a7bb412c40a881d214a498c9ee93d523b240f41ca91c51a3e524ca6c8d0323ea079498a882b259a584c89451c5902a16d440e51d9903a20542da881ea7bb20742df8814aaeb20a45c39574a09720cc40a85bf10393d4e7e0951aa84b56e43ba94249e4756e47914ce191464e32791cf230a1a3be6b028ef91f8245b27dec82b269636d48478fbca8a351449a14d93ac0a15746c95343a23658149a19156a06342dc7a590612186206490f8a43133e30ac41692b1131244446bf90f329ae3cc4757813120623fa45638d7b21c2061c86d8063292a4754a094f43ac0a56e47a35405a3a250128abd4dd22ad34b67cf86771856531c6968f42a6ab55dc7e09354aac720542df956319c20e547a98eed102a228c456881929b20794afd881b0a2a204ca698f5d20963c949eb93dd2232440441694dd1f3e354c4158f9b05aa542c4148ebf0b6a47648e2504b9916536459b904b15fe22b45218819243e51dc0f295fb14e6522440d8821268e29a47a48ad12562466c6f98a3314962994a4e8acd219642b4a348f531dda2054451899f0a2e142ca6993c110522e1c95094dd21064fa48ab8f391856326ca4c9323157e566c2da8d7f16fe2b64a6b948d172e489485892791c6252547f095e716ee43745d78b8f206a2eac7158eb92376554471e8eb71c7642f482f903f185e30b47b893531c694a869e0882919c20e5495095ab224e3e6c6918389105256ac7a98eed102a228cab188ad103216b487991110b6a53640f295fb1036145440980471056338428b850b1e6e3fa471383bf06d2382cab887471f8e3e7c33b8ffb105a092411f8fce9e6f20a4825882119c23d4c7768815114622b440c94d903ca57ec40d85151026)) (q (ReplayFast.packedGroup 6 0x3d245659489159e432c81b8a4b28be51a4a9d90b721924184861926311820c0c60d95e1160216b46ae55e19ada29cc8cd8df3206e292c752905d293a2b1c8588fe121be436c859949515ae2df4a57921f2bc13b5e8ec8ebb2a1a20b47bb88b7106620d464d903d23123b5c7e393af282251ec15690551032290c40a882928ea38443a38e0b1ea615f48088d1727fe0c2475e50119d7635b477f88b7106647d45398815114620b41568b871052267c6159263157e20843f29011262217ec7768303103e2b64a3b8c1b243e455ca4c95009daf543441688b710663b5ca0888c1270d3b5e8ec8ebb1ada5434615882d1eee22dc4198835193640f49318abf216e3b5c8de937d05520ab415290551032290c40a899f26b220a45c3947523ea38448cd866f14e637cc4158ea329122b3ca8d882115fe4d1c85f8a6920c23d2456590cb215a51a4861921b2a4e489c40f8ad920b2487c79e8a331e8a292ca2c92252a76525487295e724c22ebcadc8515086a4a2c8b78dbb2a81489e2da8814a437543481e94779d7622dc41991f514e62054a3b953f243e207aa8dcebb102a5434416883523124f2496d8f632a363fdc0e481c724353b5e8ec8f9f105a22dc41988351936498c8c49161212a3b8476b8829170e19bc913882b1dda4f2c16d881514e6448445190a507fe0d3ca3a91c5203e15fc5218e3f06d24974a3b8eb327fd51de6b68abf28ee5224567899f102a30ac41690b710422bfc95893472a7e42fc8cd8a69103e2b648308df31e9241647218a33159651a45258f3d218648947a2949528b2579ca9d8baf21ca4a2c70e8db7258a498271fd189279147168c492db27913b5e45b918922c220b475488190afe4f5480f550d9eee22dc419883524c64624406950d102a228c9ed93d71dae3f1c33b870d10524e341568ea920da458440c92db23893b5e75d880d28220c4415688291a2e4d52a86cebb101a22dc419903d2312543441493550cee3bfc45991ff1e0e3b5c71f9456aa1b203481e9263116e20cca868e1d1b66425c963906910fa20549ed938d268a48e4ae7918b102620acae893251b42204c40c8049040a39348c488b7106a4bdc9318f171ace33f484582d51efa4f1c7b1946d07924fe267ec81910260da41b7946d19f9574675d88b710664c94ae8542b9d7635b4a15932f1dfe15fc2be85510ac638dc40c8a4323a629745398aff243e4a32834d189116e41a49928818aa1b203445b903d2312543482c95bd103e36548349040aa1b3ddc4069189116e4bdc81e8ee91f66381ca868f251e215436406950d10293e5693191670aa23e548a74d95a37a48cc9ed8814a07b3ddc81e8d951dda38646d58da724c622dc4199189106a49b43bb8feb105a4014168959f23d620849d1859528224eec156946a9fd720347f55005906646244168ecb212a504480293a305b23e7c6978e04a4db20d47bb903d1b2a3bb470c88b710664624415881527b620b416d926d1e7e3b2caaa9460a4db35b455f8da71b5649b48cd8df31b5a54c44cf8d7f1d3639048c4882b105a4f2c5399489159e205441a88b71066403c41490a5170e0b6c74087c92372386493190b710422bfc9a385952c0e56b485f8a69277616f4a1090611e9257a43a38a4323222b2ca6b8a4b2196441c8568ac7291a51a4a4d8f4521b65164a4a95031d964014913855b0f5e45a43f69174aa0747644158835105a0b6c6158c9b23f2540ca3a9055241956b6ad68dad1b56369c9318f332b46435281ecebb1b2a3bb468b51b583662b5a6cacd95116e20cc8c491b5103240f48b0941120d220a474888b323fa20346a991fea3fb46d445b8d95106640f4a088819231241a44148e910afa3ddc8fe95ad1b5a36ac6d39263185620544cf957524f2306c60e86fb1eda20842ca951523ae450a7b6cebb2aea207c77f8e36a287306c60e86fb0dfa36ac6d388212776581ca8a91431eda36146c19140aaeb16d440a52799d7647646b68ad9157e20cc40c91f514e6369c6d5926d233637cc5218ea3103e487c5198a4b14d63d245658f3d1c8651a48c490eb1d0a504483488291d223bfc8b0834f1b5a54c46bf94d7290249e4a4e9459158e43849719495193638dcaba503d9ada3aec55f8da71b5649b48cd8df3236a290c75188b7106620648fa8a731b5a54c470c9189207a20b46158ea905523b2c40a899f0b6a53046bf881f15b23a6c8c9921f1c8629aca6b94691e924174565949d1e7a2b1c93c90e128b24b8ca4a937323b235b47428abf2312326cacf9575a8ea55d471d503da36a3ddc6ca8f251c3236ac6d39263116e20cc934880d207a4d5433b88b320fa47fc410874728dd40f675d8d6d23b2326c45b8833103247d45398a431b4e36b4a988e19157e462441482ab10fa3aa49778815133e16d46148f3f103e2b644108aff243e40f49a3905aa36b16f440a51fd9eee3b846ca88b7106646249d792f710523a448c48ee1116e4bdc414909510664ebc8fe8f252b5a38646d68dab1b4e498c74087c70f9246d48dc907d104216548ab95e5277643547318df50cee44da83ecebb106a462479f8ecb1fee3c444168677101a41f2748cdad1b4e3a043e491b91d221ddc7e0957721a93a466d68da72746586433790d49b2b4b14ad691171b2a3a4493188b7231220542de8819148636f44168c29101a) (ReplayFast.packedGroup 6 0x41e6a6c8ebb105a0f0c41b880d07960f247da91d11056425c9ee8f61105239b476e92ef25ee206c96d836f1c323b847749079200244a47fb87810efa20749b792631db2207c9668ec32656066c4098169002e47da7b0cebb102a20b49ed93dd1ec23c9484b91d1105651fc1e183c9079620dc7c48e19271239b476e881b06de47d477f8e37103e55d440e51f5901a4d5470d932b103a4dbc40f53899d76205435d93db27ba4624a73913b1c0a20749c4936f103e076c76594d3200551fe75d88150d764f6c9ee8f111fca51948c494e725b60dd41b4881d1036498c9c4936f103e076c7fb9003218a3cec41b8e091c365862801cebb103e3fa40ed8815114648f4a7c900328c63824888946928fd3d86a6c8ebb105a19dc40a86bb27b64f747b5914d106e077495e83c31ec257ec0cb881b23ea539c40e88a324c64b1488c8e4d2742207c8628ec71da233bc9528d1303363e646828e6aa7434ea440a51f5906e47d440e4edf9d76064440d8eff101a4d5476f8e1b25b64e847044fc9a4c656e47e48fb69eab207c8629497028a3d527bac82d101a4f6c7ba95cf2b7a333283fd4eb20fd4d5e8cd8e9526ae54f279dc39b10653b2e1ce8832a4b30e444195037855620caa2cc2a5106551a61a48832a18f0d3c41950c5872a20ca82ec3a910654f661a98832a9cf0e2c419513b871220ca769c3ab106537ce1d788329faf0aa441955d385be574a99bd33710393c263898f089d2f3a5c7eb5003a0b2400a94fcfcd253d3be677c881aa8af515c4164f239e46206aad4c6bd2b515016a02882c9f133e244165425a84a206a830c5b510294a462da881cab8f16f440e52c7a58e571aae2d5c5252143266b690c920c142fe6b690bf20c13d2e6b68f4b20c13a5674a8df2a33b46746f9519ba33637caa54cd6d295154466b69510a99735b4a65549f9ada527a89cc82b22723b4c89d4f899f122034a7351f59036498c8fa93d8a45b16d440a51f591462052a1dcda91b4a4164a1d881ea36b46d456c550da3b235b475d8b8710525434615882d116e20cc41a8c9b24c62afc85b918926fa0aa415290551032290c40a899f26b251d48fa919b14e637cc7519489159e48b46ed95e9267628cc5258a6b1e922b2c86590c920c2464482e934714ca527456390cd29364314863946928b22dec5c9903724b22bfcacf8ecb26ee4f549668fa3264220ac79d8f6321b20724a4a95f329560c0c60d52599ada2afc8cd8df31d4652245678a33149629ac7a48acb21964d1c532949d158e433486294692936431ca2c953b170e2dec5c98baf216e4324830919121ca267c40a88291856496486d91f9292a4ddc5bb8d7f171e535c5d590b11d723ad47f08e2b206a4374a9f8ad8a06f476475d8d6d20ba4d1c9168ddb206e22dc419950d105a4df440c91f514e620a440a8e11193620d482a9475054a0aa49ac8a43237a2e1c76b8c2b207a2afc2be87ab1aba2bfc92c8c1d286a1fac3f88dbb1b6e44dc7b28f94a0bb47646b68ebb157e22dc419950d105a4df440c91f514e6290c15282a926b2466c6f98ea3245a57a45198a4b14d63d245658c9b106a4154a3a899f102a20a48c488211602567c76593771afe535c82e8eab1e8a51648568d171fee4c5c1848a5b03863c42856d1d91ada536475d8b87105248b499d8abf116e20cca86882d26fa20648fa8a7314860a941549359233637cc7519489159e57a45198a4b14d63d2456590cb160242b4a348b7f172e267c40a883523122084acf93771afe535c82e8eab1e8a51645bd8b93175e4f547658ddb193641547428e3b28ea30ac6369263259a3e8c990882b176e54cc87193711c5e496456b8c1b06064aca916d1d929b23aec6b69037157e22dc419950d105a4df440c91f514e6290c15282a926b2466c6f98ea329122b3c64d883520aa51d44cf8815170e20a46158f7724c642dc8c4922d1c163f045348e271e922b2c86590c920c2477c4108b012b3e42b4765937728d235fc8618e9b14962994a4e8eab158e3d14a2c953b262e4b343d98813264219bcaf0882b1836307494983030de6526c95990db15ae418a98bcd6d1d7629cc8cd8df31d4652245678a691e922b2c86590ad28d254ec85b90c920c2430c4cf8815237a30ac4168eff1a2e38dc9c78303103e306c98b93212bc1477e8ec950d105a4df440c8c9b106a4154a3a8a4323be3aec6ae8eff1c161f9445b883323ea20545c38829207a498c9c795d728ee4b54a6e85a51eb1357675d8eff102a38dca9f881ea3bf3aec45b883326fa20648fa8fc124c616b48ef50379d7622dc419937d103247d44148ed71eee498c3d4879f11821d1c81b88210b5a357281bd1d929b23aec6b68abf116e20cca86882d26fa20648fa8a7314860a941549359233637cc7519489159e42dc4148747245a29a47a48acb219643248308e0b1c4e3b5c3cf92630f524b3440988c1193620d482a8e851c7651d44cf8815170e30ac7bb8c6d207a4624acf8ecb26ee4c846bf90371d4a292c82e90b128be52747558fe128d22b1c86f90c3218e5164a9d93af256657cc56b90dd25c65254af38baf23c22c048599035286a4dfc6dd8db71756424475c9533252638ba8f0c835039247829d7cebb1ada4df445b8833133e0a9415493591afe2afc40c91f514e6290c8cd8df31d4620a43a3922d14d2)))) (q (q (q (ReplayFast.packedGroup 6 0x20742da881eab8b536475d935b103a498cad481912bf60dd47bc8e370386207cae29336aaf3536475d93dd2276539c8c495a9233a4d6c40e9263102a228cabc881f03b64acc7fb8eed2ab620a4a7c9015297e204c9178515256e5094851911d27623f4c86b555b9d7653649ee935b233a55e440f92b31dda076c7fb8815103a462489d94e724c6228caad95b90a2a427c95b90a3223a4ec46c690071fa645f2aadcebb27ba207c71b81db176e4d6c40a95a9103a4624874913b29ce467493188132ab63e6ca2c8fc907920f2c91e8e0510923c727e4d1d929b23aec6b693dd103e4accad4919d1f360c446158303183651648de8ea7170e205440e935b24c6462489d90e903b638dc0cb818f01de3f2480c8c9b28ea2afc4cf905926ae487caaf9489159e42dc56c8f0b2192290c5198a4b14d650bc5658f3d2952430c77694e705b63f9c7f283691fd2481c91e90031cd632f4981819b294238145809065039a45fa764d2631d92393c28593aaaab7536475d91d91ada2b64ad48abf102a267c40f905926ae487caaf935b103a46248748a431466292c535942f15963cf49ee913b1e76556c532949d158e4384a6594e71d964d64931919d03b638dc0cb818f256603bc4098fc9203220dc8f69489159e42dc78590c92952430c7fb8c6d05b6326ca3a94031c3650e480994d725c65254a098de31855500ea0e94031c11504e8ec8d6d176e579c5d490d116fa54ec5d690e321ca2afca098d1d219e496ca7d93211e993f2693e9295008248f280cd055292d55e640e85b5102953e64148e5fa02a397a8cec81d102a46742da881ea33b536475d93dd233a41748c493d9105251a48638f0726b620749318815114656a40ed8e3725663fdc0a28eed27ae418473594f92762382428b850b07923f9c7d087b30cde20aca0e8fe4a33b3aec9ee93d9105251a4863935b103a498c40a88a32b524f548ce88132af256e428a8435105656f480c82db2c1a3f246ba860f0b6a38247ec881f0332049c88881db2a723c9a8cec81d102a46742da881eab7b3aec776938f282a064471c519da9b23aec8ec919d2b7a4d6c9ee95a927aa4f645c38829218e51a4aad8f07103a498c40a88a3157e42dc4cf9059243e076c71b92b31fee4df487593572bf6065c0c781451dda4b347878d9b148620dc742955f146629cc71c8fb729d6292c8f69619274629a4ab08f490a2e176c5328c2b0cde2b3c5658b01293a20ac86590611936567c9e490bf2a222b1c56c8e3b29f6507486190cd21c250e40cc949f22f2375c006801323a94676a6c8ebb1ada47649ad93dd2b524f549ec8b87105231b486394692ab6207455f90b7133e3b6cadc94dd10562edcb068e0924ba386ca1c919d2abe28cc5349561159e451c28b850f0ace157c9108a4314e6292c7a48a65159652748658ac721924334a5490c3237e076c71b92b31fd206640cb818f01de43ac41b96191936567c615947529f6384ca6b90b11fc2437ca65953b21ca418456c8f271e9a4b8ca4a95e716fa4dfc5d78bab21c643449c590cf1c56569494a50eba0aa43aa8dfc81d102a16d440f5147903a20548a385b5103d451ea6c8ebb228e0f0c41b83cb27ba51a4863935b2b523b6ca6e882b2c1a382472695bd27aa4f644148f0703b638dc95991bf1fee3fa40cc95fb032e063c9898edf01de4e8c0b48f9f22f2003400b80131c0a20e47eb820b2242343c8825147a6b656a476d8f10ac1b0f24b0655bd9d76207440a81491c6e16d440f53d39dfe15fc8aa535b9d76206c40a81911c6e4d6c40f55a99d762054ad4881b032238dc9ad881eab5320b4ad493d3078620dcade881527b620348a386e9280a20ac1e58f6b07924f747b0881d1f3e20a49ec9081258a3934409804929aa081475f90371e2e3814724946d1ace4bdc1ef83e1211556a69ee882d102a56a4a69880d106e4e84862881ea9a73aec41693dd102a56a47b091bd10524f64a33881d11464f6ca69926327d220acade9237102601248b18d331e12462469b94e72296374c6668e192522365c702881f221e56c40ed90c51fee145c28591e3106d534e75d88151036064471b935b103d4f4ea6c8ebb102a20b49ed93d329a6206c0c892bd106e2034a028f631055534e40a93d31aca20b4a6993db27d23d8c41554d39d764f4c40a882d27b63d8c4159405101a20dc0ee94d310394f4e40a881d0b6a3aeca6c881527ba2074451913b29ce4624ade8f6110524f6441693db103e076ca5f95fb29a6206c91b93e922b643a4409882b1fa60124102923d06d23f9416a95d31c0a518c0cd85d727a548f640f8fe91e3e518ca368f3b247956f675d93dd1ec220a49ec8815105a4f6c4cf8f25212e4744ade9531193620ac9ab90791e223f94a329189157e539c96d837506d2497485b9275103a206c539955f146635fc87492632912535c5218acf149a5204535942f296e2b2c56390cb1d564324a5490c31f664dbc40f81db1fd23fdc96688132006012479d934c9f6747646b690e914864f64614882d237a333470c9291103e2b64a5f949721c23814a3a94cb25c6525468e5079a9b23aec41683c3106e20341e583c9212e3c949ee8f6110524f6440a907929ce44ec1ef881d26de207c0ed8e371fd252fcafd94d31dfe381440d8e1903363dd47748e6b21163ecc3c087951bfd) (ReplayFast.packedGroup 6 0x4b6c40c8a432b52498c8f4882115fe206c53992b127523f3472793472336207c56c92cd198a487c4098acf14663c2c5259511244a52546d8882b06d24acc891923d0092267c4148b871182525c80c883728ea586491854979b4e36944148fd91dda207c70e882d1eea425c41b914d218a525c95c918119f54ace40c95a915fe498c539882110364d1c52192b123363a8c5348f4915963cf4a4f921f1466292c9129495216e3d2c6628acf1e1654448618eff1f9a4b3472791e9285e497c6d38c9b2c1a5714959883728ea4c0c4168f750d6a49ec8b55303903256a457f8a731042206c9a38cc5159e3c2ca888a432562466c7518a691e922b2c79e949f2a76487c5198a4b244a5254af38baf176e438c4158b7d216e3d2c8618fcd259a204c7278f071c3a3694a7c93030e8e586477c8c2b2a0635c4a9e8b87133e372a6d8c81b103250049a1954d10523bb49ed8f5d0092448c4168f1f035a3a9a9f8d1cd103a16f49f886b5105a1adc4148daf1b6246f440e925f1b46369c1f192db103256a49ec882127523f3440f9497106e442441592351026012494395ef10360dac93194f2a50f3bb49c792871dfe4e8a91ac82b07c64b6ca0c923521e23bb49b1510990524f64416881d07c60dd413894f9103644244098eed25894fc640e8c9b157e42dc1ef8d5707c6462496d93f110422bfc95893a91f9a466c40f8ad91e964b1c415837506d2206c5398fb921d24d1c662955f146620645218acf14d23fa45258f0b1e924894a888acb292a430c79e949f1da23fdc9668e4f102658049ec80492479580640f91231dda3fdc6368e1d10524c0c910904b106e40fcb008e3b1cde3d047d08e8d19c634b43d9504b970e20a440f8ad91c3a36946d393a31f1258647cf8c2b133e4984a3a9601209639bc7a08ce3298d3b469d4881f103643a440c8fe914864d1c7dc8a7315b220747e692b124be38746d28da72b8a4d5c959883728ea3b44776960d256e204c99f8829170e3e24981899f24c230ac33b9097271a20349d1855f273e47fa99fc81927b2412497c4ed1a8ea20dc40d934714e63f34958925f1c3a36948ce941523d24e8c9668e4f1f3e49ec8b5882d1856442480a8b871da149ee4099475106e2edc415925f269636d493d882d185219dc9c692692a0e20a4ae48e4d022a4cfa93dc813105638746d2927b10522e1cb0c8c2b1da3267c930527b8c6e397e9ec8e5ea58f46249f888212752207c40e925f1b4a368c6d383df1aae0f8c96d8cf928024b1c877882924f6571441b8ed1233a3bfc9d1867126c640544164ed1a3124ea440f92db1aae0f7c92f881d19f24b1c877927b1b4e36946d1940110523bb4b0695ef260e206c32a836b273a16f49fb527ba252448c77f8eed260e193c9d187b3106e49ecb008ed0a7e32074ad485bd1031461e64d947499c3267c94651d1a3a233829acd0dd20693a5674a8a3314962994a4e8ac721c2436ca4a93591c0a4c8494d8f4d230d56ee7468e3aa3b34764add54d9a9b24fc2ab1d5631d754d768ec935c9adb35b48188ebaa57b536495e4e379c6e3aea830d5631d7542e66b690b89b9735b46e5559b9ada566a7a6cd6d1e9957fe75d94d92bfd57f6afe8ebaabf75364afd5125a9b24492abdcd6d2af557268ec95c8abaf575c75d55439ada550a946cd6d25194bee8ec92faa92b35b4a4a55019ada5402a3ad1d928e9530e6b694c2a09f35b48275565a3b255929ced4d927394ad6a6c92b4a61b4c3475d4fdf9fbe3aea92bd2571d754a6e6b6929a9c77476471d50af9ada42ba81acd6d2069396672c8eba9fef3fdc75d4f419e823aea798cf311d7547a60cb8ebaa85f063c75d511981ee3aea9abc1e11d754ace0f18ebaac1b07ec75d55c583ca3aea894d4d922514676a6c9124a4c7064475d5123a9b2448a9add5a9103243a440a55a9a9b23aec8ec8d6d27ba20544cf95a9157e42dc9ad881d1146498c8ce95c510562ed4a6e960d20b2487c0ed8e3725664df480c93571466557cafd8eff1dda290c41b8a4b14e64fa47bd911914d650bca4487771856326c67c8acb159e3c3c9668e3928ea432c2ed88130a2e43245809511218647a456c8f3d20c201248798829170e3e8c3378ed927464bfc70194a1227250d431c8d8ea0c34764a6c8ebb2b522afc40a899f2c1a41649ab921f2abe4f7471b881d26b64df45218a33149629aca178acb24c646749598eed2b8a20aca6e88a31dfe076cafd87771c723d7480c883723d22b6479e8a7329122b3c85b90cb21923dec78785db160254448618c9b28ea4fa46158bb51e3e049c0999061272e3a9c89d81a920fd41866b685170eee2afc4148b871f4619bc76c93a325fe394ca50913b18360c0c8b051e98b6a2052b06c81d102a16d440f55c5903a2054ae285b5103d571675d94d92b5220748ce93dd2b8a45849be935b20aa20dc40a93971fae46f416d960d224e4f5493188a320b2076c9598ff71e7657ec77692cd102651b48f4932b1fd2418470d81991e3e543487987c12799418675d906103b645849be8fd7237a2054451932b1fd248f40cc8f2721e64444acf9218ab8b536475d93dd2b5246749ad881d24c62054451918929ce44ecae28a732af21ddca6e933703b64acc7fb8eed1e1e38e47bd8f2f0a2e176c6c6917d22f6066c1e58e0528b23b2c7cd5337902a)) (q (ReplayFast.packedGroup 6 0x3ce4a1a94c1106e36ac16c8fd726864aac9435451a55a20646d294c91d5220a4415866f29ba56a4410960525b6514487588371ade3bb49c7941524c645b494e93a29adf4ab440c95a910424d1c52192b12336487c5198a4b14ca53246d290eb2c0a3aa45c388291aca2afc57f93d727d24d0c615932319363c44a3a8d6f26560dc4539949d2b35514640e941d8b6a207a941c82b19f24a0a6afc36906de4caa75cc99f255a2064ad48aff29922afc52188212562466c7518a7329122b3c40d934714d23d2456590cb2a22487c5198a4b14ca527456390cd293e54ec5d78bab1d7242dc85f90c321ca204c6d28ea9170e35946af91611e0e5074780943921e64444a288bb71a2a4e2ca7d929aa9934ab440c91cd1b4a20b4a3393db299220dc406940510560da41b78d6526de207c9958e1b1fd256a44108375103658144419381103a353c6d38dab2c0e16547a1951522d2204c2a8811526aa20a49ec94729a9f36949568819239a20b4a3393db299220dc406940510560da41b78d6526de207c995881d2b52208444193811a9e386c1ba881b2c0a515c7ba88291f3e4f6497b8ee12ada400438192c9260e204c7268cfcaadb3e7c41488192b5220841ba881b2c0a4b6c3ce8f77259a145c409956d19fb012467e536fa6de207285dd0b121763f849ac937e9ca7145cae290c51ca6463aa64d2ad103247346d2882d25b620742da94b499fb081467e54b5903e537cae290c5296a44a2956c5bd103956ee64d95ba9b4b36942de881c9aaf20b43388f749b4b369464d83df1aae2afc8c492db1032290cad48c6d10422bfc958919b1d464ab44158bb706ea0da440d8a7324ba58149a391cd291228cc53494e7159e292c7a4881d27522b2c451881f15b2432c79e94c91fd24894a88949f292a5064795882d1852418441b903f2bfe571495a90c51ce2539471d91291fee3b2466b9207221e33ac28b899f29864912830c82d27b630a440c95a915fe290c41093a915b2207c7f494c9103a497493490610b2a39c47c49475133e4a32830c82d101a49a461488192b522bfc41093a915b2290c958919b1d4629a47a48acb1e7a527c5be9489159e432ca88953b216e42fc861881f103a228c92e910f20c251d4a57903521ba3f8485894d7133e35fa795c81310362064ad48a7314862084958919b24ba28cc52593a915b24894a4a881f1fd2532440e88a3239a4d1cb028bb710562bfca608f2b29ae42c47f090dd206a4dfc6649463221e145c28595631856397c33b8e1f1eee2034b0c8fc71e0e4f4a70fc8372b8a4ad486283071d8d397e72f8828999353045db8a432562466c7519489159e4d1c5348f491596432ca888f3d293e54ecaf38baf21c62eac8688cc9216e42fc86190e520b220748e685951ce2381c41b94751c3e34548cb8e05133e30c49908e9520be2e24a519323215d50668c492ad10560dd440d881d103256a4410960525b6506495b85152b793caead4882125623caa738d5c5218a39c2ab1c8192b522bfc85b8a4310424ac48cd8ea329122b3c85f934714d23d2456590cb2a22430c56c8f3d293e54ec872925d1466292c912949516fa579c40f85170a163cac91094d721623f8486e9035295e558ca3a8b6d2bfe571495a90c52bfa47648948cd7240e330c94a52ad94862064ad488212562466c7518aff18da369464d8abf216e4b6c9569605268e4734a6e956114d2539c567881d275242fc8e8881f15b220b4615921f1e16530451995111496430cb058acb1e7a527ca9d90e51d5e3bfc9318e4f2a9a3c3c9668a73201a3d7428b85390a5e204c912929f292a579c5be8baf26ba3bb4a93912d22464ad474294752c06413482e81ad28e54d7640c95a915fe208495691cd27522b6455f8a432562466c751934714d2207c90f8a331496582c5658f3d293e3abc9318a73244a52545be95e7103a3bfca6e954d0a2e4a7c96d96051c9e4034ab08acf1e165444a9d90b7217e430ca738da523a220b4a608c2b223654c464d934328e2558c81a90dd1fc242c479594d6aac72ebc8728c6d10324dfca578e2b175651d475c956320324d749ec8b869d5f2064ad48aff157e290c41092b123363a8c95693472ac22b3c8e693a915b23c2ca888a69103e487c5198a4b2c162b2c79e949f2a76299485b90bf2186539c6d2960529ba20748e8882d298230ac451911b2a62326c6ab9129271e57149a1899f28ea35fca6b8eaf21622b1c87090db292a2df4a57903521ba3f84539836b205605ec7f48f072b163cc46d490f321f14ab652188192b522084958919b1d46462457f8da519362afc85b8d57103629d41b593dd24c657eca44925d271e2b3c519881d275242fc52588a31f9a547440f8ad914d6582c7bd8dab29323fa4ae28f0b159650d4a3a95111e7a430ca4f953b1b52204ca0c91d11856267c9208d7f293a535c56390e121b652545be94af206a43747f090b114ba4ab42e7851f221d36a66d48dab1032498c1b5933f022e20a48aa8f3123ca3f6478390f321f637248884da5a312369c6d18da524be387487488192b5220849c793f1105633e4a009343260e20a4726941925ba41ea9f8ce1d21d220648c495a910424e3c9f88f071aae0dd41b493a9256e207ca5c88129c3b20742de93f1239a207477f8f071c3a36946d18da719360f7c6ab8abf2312) (ReplayFast.packedGroup 6 0x487c5198a4b2c162b2c79e949f2ac22b3c785951114ca44a49ab9059239a44eca738ced2992204c9308a73022e01bc0c38d6d1af612ac7f493d31e0e37cc82e930b22423dcc69f93e2a4c32bfc8cd8ea32ac22b3c78595111466292c930534b95fe4ac48cd8ea32ac22b3c78595111466292cb029237260e158c8368c9b14e62e1ca3a9261a44a5254930516b90563bb41898ccd212e45ac983934b2a49420641b882d18523dd47c4880d24d219ac3ce8c9b1fba51d437487032102267ca155045a75215fc40c8d652b523bfc8e691291fbe4e3cb0294c9103e571441b92f125ae41149eb8f1aa08b207c4168f751f12537c3ce882927b24112a64d1cd29922afc85b92ad14862064ad488212562466c7518aff18da36947548d651052555c40d8a7506d60dd41b892632bf65224415925d271e267c7ef8acf146642fc5258a6b2c162b2c865951121863d9ca8e8f392b8a207c56b90251e7a35fc920949f29ae5274a9d8ac721ca438486d94952bce2ebcae18ee124b210041fe9027207e318ca62902921623cc47f090f321ba490c81a86bb26fe30ac9ba95baab87555c40d8375176a4ab440c95a915fe532455f8a4310424ac48cd8ea314ea5224567836b06e249745198a4b14d6582c56590cb2a2257eca8e95c515ae3cf4a4f953b133e207c8129241293a2b1c87090db292a579c5d790e316fa3ce46d28d651d5220a4931919d271e20ac7b395c3216e42fc86191e5170e31b484a91271a9a3f5c184831128d2480c6159027287253147a6929b1b964dfc8dd8e3d17563adc82f90bd19363c449938c31185a42aaa8ecda5255a20646b294c91d5220a4aab881b24c657ec8ce938f06ea20ac7b395c32b522bfc55f90b714862084958919b1d4629d4a448acf217e0dac1b8925d1466292c535960b1596432ca8890c3133e2ed48f28b872a3a42548938d4d1fae0c44a3492031856409ca1c94c520262994a4e8ac7291a526ca4f90db2a765254af38b7d175e438c780881f15ae40946e58c9b28e93c0695688191b4a532475488292aae206c8f283751056359493195fb271e3d9cae18d4d2406204c8939469204e0dc41b595a9104220747f48f011f9a36a48798f7b25ca41d2a8ecda5255a20646b294c91d5220a4aab881b24c657ec9c7837510563d9cae191e506e20dacad488212a3a20747f48fcd1e623dec8798e1521f243dc6d48d48aa3b4ab440c95a92aae206c6d292632bf63594a648ea910520dd44158f6710420dac1b88ee11fbe4e3c40f90291e6243cc92186b10d6e547440e5029903e40a47f9858d10394d7e9af9155035a34246b48e7aab87206478395c3224e4ce48aa924319ed3d9e7ae92dd1ecd555e40e9557176e4ab440c95a915fe532455f8a4310424ac48cd8ea3268e55845678a6922360dd45398f491596432ca88836906de49745198a4b14ca527456390cd293e54eca4d90db292a579c5d790e3133e50546d2888321d620dc9c08ea9105258145c392db1c9e4b34a1d953f103e2b646af94392026535c8588fe121ba40d49bf8bab2a8620dcb0c8c2b2a7e2b6485b8a432562466c75193472ac22b3c85f8a691e922b2c8659511218628cc5258a65293a2b1c866949f2a7643948fc953d25363ad464d9474aa8720dc41488211c9e586461596052a7e2b6457f8abf14864ac48cd8ea3268e29a45398f49159628cc5258a65293a2b1c866949f2936436ca4a8b7d2ac22b3c86595112a7642dc85f90c3170e550c64d9474a82b4ab440c95a91042369488d888321d620dc9c0955715fe532455f8a432562466c751934714d20dd45398f4915960da41b7925d1466292c532949d158e4334a4f90b72ac22b3c85f90cb2a22430c75494150afa267ca4d90db292a46d41818311183630ac40e943b1c2254f468e8c9b28e93846a9f8ad91052384455f8a432a02326ca3a51b5903a4ab48758c9b28ea20647fb8da5212a46d4ad48aff29922afc52188212562466c751934714d2446c1ba8a731e922b2c1b4836f24ba28cc5258a65293a2b1c866949f1dfe526c86d94952bce267c41b95d7271e220c9c096051d5220a46b28d99287654fc7ec881f0362261c6bf94d721623f8486e903526fe3ae428a91a5256d43aea648da521d6207c916881caaaf446c4418375255a2064ad488212c0a3694a648ea91052359496d94dd0cde095caab905522c2425478391370f5a337489083f11ec544de7fb83f31ec5555e414866f29ba3844b0288372702555c9d18eff0afa4e3c9a18f7b260e1ac47ed8653226d555e41b8f070e8e449caab8eff0f521e6caeb9016a2374ab440c95a915fe532455f90b714862084958919b1d464d1cab08acf217e29a46d28ea910523844b028b871aca4b6c4158bb529ba446c33792832a6236aca288e1b1e1a28cc525960b1596432ca8890c325564fa49a18f7b260e30ac9918c9b2786379ca0e947521723c1c3a68747224e382c4cf92ff1afe535c8838ac72b36433453994912bf646d487050b9906e20a43588f0d0cde2afc52188192746480c77f88132872575c4cf8dc3217243cc7808ad6a83b3694a6490eb283a2072955d2db255a20646d294c91d5220a4415866f29ba56a441096051dda4e3ca0a926322da4a749d1883721d6507440e4daba5b64ab440c8da529923aa4414882b0cde537494195a91042))) (q (q (ReplayFast.packedGroup 6 0x56e428a911ca877228c864960522523f7c9c790452562466c52e94c92876462455f913b275242dc874881f15b2206452190592b8a38dc90f8ea3106e2bfc519956114d257647a58a4b159e46f498e916714ca582c78585931596544479e90c3293e48dc79295f71e0e14542bc87771f8220ac3c08db922d620b47a387d122b945ae41491292b8a416440c8fdf1cbe45ac87995969b731ddc79288372c0a44a47ef938f086a3f647c487471b72370c83995e50c1e44fc87b87a526d13c1e2c991292b8a20dc8748819114658147ef938f2562204c08b92af10522e1c7c48f0722a6455487981331b864d0c88c4f079026206408b92af170e20a489495c5106e3c1ca3491190eee19bc9d151199032204c08b91292b8a20dc52e882b176e01bc0c391191f824674abb8c2aa23316842bc519da33a446440c8813022e290c8cd921f1466292c7518a6922524d5cae28ced2a96326c6bd94751fd23824734943902ba010480991d5252a535c8275237a9924e3c45191292b8a20dcaec8e3715fe43a49ab9059103258148ce8ced1fbe48dc9839305102639342b58c9b10562edc08b9475030e4abc4148fd91f12586488c8edb1ef235ec6b68fe9095645546e18f0720ea4e8c8778f9f1f794abe40c93d9255d50eea1d85bd103150ee2de94c9208a4e3c8948fdf2192228ca1d88372bb254fc40f8e372b1258146cc919d19da3a5c91b8813022e3c6c9eb8f8910524bdc9ec935e9d2f3c9474b95550af156262b393071e4a3c6aa1dd1292b8a54fc40f50c9a2524324ae2953f103d432640e85bd1f9a4324a64881b271e461441b95d922523f7c40c95a9263a50ec6cc91670b1a164c40f958910523854a2b8ff91b863c0c2d195aeab1344a47ef8fcd2992206c9c79185106e576440c95a91b32467467692f71d524f64ac48ee1105a4b749af8ee922ba3d7408b8f770f2a1e649478812a193532440d938f230a20dcaec8a5d14ea3314854919d225233b47ef92b123362afc89d91bd27522b3c40f8ad91c6e4d5c7858aff219254448618d2110524be44168c291aae20ac5db95c71032290c90f93d91d4628cc5348a4b1e922994565949d1e7a2b1ca4f90e121b65254a8391530226326cae45507906e49a402780452a0e326ca3a52f9ab8e348441493a9103e40548fd881b233a4e3c8c2881d1f9a3bdc8948fdf2992576471b916720b220647fc916b1d4e370c02481ad20ea4be49ce8f5d25fa423c78193052905348640e8fcd22523f7ca64881b271e461441b95d92752207c71b916720b246f48c48e151f1216f440c8ff91e06370cad7d3072b5e393472c8812a08b3bfc8229129271e3f7c8c28d2119c220a48e492bd106e46f47c452bd9dfe4114894938f230a47247ef95c5257a207c98e858d10394c7698e9150a393206ca6495d899c3411440d91851dfe4e3ca648ce12bb357647da8f25103a4c1c7e691c9247e456a670cd21105a41149ee8eff14ba338441b92dd0cee20dc4168eff22523f7c919880d29de4b72670ceff225257149d4881ea46730a4416881b230a3bfc8948fdf271e29d4a648837101a49a496e8f9f0ce21e7438187071056405c98392f71c9a462455f94e7237a42249d4881d2466071440f8ad919363f348778aff28ea571c7de881914860b5490f937719c14b768948fdf1eea46f69d4881d103e3f3471b8d989a43411440d93dd230a3bfc8948fdf271e4674a648d21237a20747e693a9103e4164ae28e371dee3ed48a88d9922ce3f6441491fb25ba40e46df9075210a36bc726930522564224ae38d732be14b767708ea72b8e2062982d307260a4b749cd4ef79036532477b9395102616f472c8818a7973c6c9e58f251f0934869ee8eff22523f7c9c790451036532440e8fcd0b7a16d440c881f2b524164ae28ff91e064c1c8ad8e4d1a423964415881305b63ed48a88dc30b4641d4ad790ef105209c47de4f039f9a3c947da8d9922a2459c6e185a12bee3c0c88a930d10553ed67da8fe49b733edc2ea9596a11f204c40e8fcd1c9a423c7db8db9249e414c91f8dc29ff320648ce9129103643cc8b58829086a204c7fc8e59022e3bdc8a98f311e363f946aa8d7b1fd13e167c29306a08b3bfc82291251dda4624a6491cd1f6a581440e88a31fca3c94983915b0abe48fa8e6ceff22523f7c82291251dda2afc85b96052562466c52e881d21d24ea445188191486473440f8ad92b52487c75194e72b8a2bfc8b3915125ae28ccab08a690afa160c41b8f4b2786483c5258acf2c163c2c56595111e7a430ca4f953b21ca42044cf95ef1b4652646e194351afe43cca6b9107158e438486d94952bce2df45d7916b105210c477290ed1fba203464d8c2b209a51d28b5c8191d4e4f640d68f5aabdf3bfc8c48abf224a3bb48948fdf103a43a440c91cd2752207c56c94e72b8a42044cf960511464f5c82c921f2b52290ca6495ef20ea45ac615934b2bee36d475393d9035a3d6c2d090f3009236e26dad18921d23bfc89493a9103e571464d94752c0a207445191251dda4f5ca648fe52bee36bc6da882b257e160c2be9059239a44ec40c8829170e448428a92b7086a10946ce8db9022e01bc0c38d811af63dbc7f48669242a4f4a890cc2b176e20ac77f899f2c0a228c8928eed27ae446440c95a915fe2b6455f92b12336290c7518a69103e) (ReplayFast.packedGroup 6 0x4ad489490451fee3bb429d8f49105a3a9c82a901927ae20a47628f55028a39c4737910f19c63b647fa943d1bb53d268c495c5103257ec95a8eed256e206c822853b1fee44a453992b12336290c751934714d23d2455f9489159e4ea456c90b72b522bfc7a5881d1f9a228ca7394c927d220ac7ab910f1db215549c68ddb280d4116822960522da431c41594dd0eee15e2863d605103a45b4a9f881f20b22b6464d88a321924114958919b14ba532486392f123122afca7390e9221e206452195a924c6487c53991bd22e63b8c5199519176e292c91294951eae20dca3a91671c4a04fc68d4e2599365324a7388191eae51d441b95a915fe2b6455f92b12336290c7519561159e3c2ca88926314e629a47a48acb1e7a527ca9d95e7175e438c85b8f4b218643947128813103e487c95f8df31e3e51b472f927d281255dc9bb8c2b216a55ec9908d26a2cf204c024899f10522e1cabb9167105937ce9318a73103e487c56c8df320ba4f647b98e6f10522e1cb0695771dd64e9c6989377133e3a5268dd5a915fe2b648cd8ea32ac22b3c785951124c629cc5348f4915963cf4a4f953b103e487c5198a4b244a5254af38baf21c642dc7a590c321ca53240938fe924fa50249bb90b51a364c8497d90132aee535c615957aa16b2b648cd8ea32ac22b3c785951114d23d245658f3d293e54ecaf38baf216e3d2c86190e5216a4dfc81a90dd1fc242c4a6b899f1afd3d5e95f881f1eae4314ae28e71027e05140a1900719d2381272fce5f022a04fc73895c8a5e3581440e916d2a7e207c82c88a321924114a648f1b25e24f2479282df05aa20b49a293db1a6e204c7308ccd1f9656a4931917329be3ff488088290f2a01249ec8205297e4bdc9fe93f9202e574c2e494629f9716f440c50c7a99244ec78d93c91e4a20b49a28813218e16f440c50c7a18e3f2a8b6c81d2c0a432482294c91eba143c28a88191026498c771882b22da431c89d8f2ca2db432440e916d0aca4114287881924c629cc52e92b12336290c7518a691e92558456895a915fe42a485f96051dc620aca0391e9285e488476d882d1e4a19dc9ed86bb229a0b7c2da850b105a586441b86770a2a204c28788190a2e207ca5a92b5218a57141f08fa11d8e394c3d98cef05fa01249988ec4a443159453992b12336143c5218ea314d23d24ab08ad1103256a457f90a9217e20aca038bb70a16145c9108c6d1936532478d8fe5157e539c89d93a91596207c56c90cb20b2487c79e95111466527c8618a4b2a764894a4a95e71bb63b647138fe920da586441b903f256a0f048628f411c7654f44cf8ceb25d63a346bf929529ae42ea836ced91c4e143c40c95a914e62b6452192b1103e487c82c8bb710561454a64882d185641b45c38f392aca267c9304f39985620b440f90590a1e0f0479c953d2ac5376e78d913b29ce2afc6ed95e8a2db411440e90c90a1e20649318a7314ba4ac48cd8a431d4629a47a4956115a256a457f90a9217e5814771882b280e142c28b88a3299245b477c876f271a3c6c55f94e722764ea4af4538d9e4a0b6c9c6882cabd32edc28788192b522bfc8cd8a431d4655845348f4915a257a45198a4b14ca527456690cb2a222b1c866949f2a762b6491294952bce2ebc87190a9217e430c872933b16ee207c3a38e2510561454409850b0a2e48846368f5d19363f947bf8b87171e2eac86894a31fd23824a1c901329ae42c47f090dd206a38ac9c595c5297a4a9c862819f1cdd4e2e41b938b2ac9528e636927d077e2e9441b9565294655dc85e8c2b2ab93dfe415881900924f6478f8fe9077e35e441b8f7f1ff5501e539850f103256a457f85151026290c28585171eba228cb0292b1233653244148b8900924f6478f8e5f040a20b49ed94071c32346c99095b92ba6404c9838ef91e363a6c84b8abf22764ea45258dd91596207c56c922528e2432c79e81271fd252548c89511293e4beaa03d4c9280e3c6c88f8d3b25dd501e409820527b20124a6494e722764ea440f94bf1fd2574ca038e049dc753743bb916ca5f7204c41480491712326ca648e5f040a20b49ed93e92ba62edc7f283bf25f556e6adc88131c9a3d742878ee31c91432640e90c925a2207a864d04521925814a1d91bd102629745398cc522524ac4a64911d1c9a53744158bb72a7e2b6491b882917123e44ae28837105a49a46148e3715fe42a47a5919b157e2b3cae38f0b1032290c9579511243e4f640248ea318da326c82490c314663d6c534956524fa292c0d5904f130e267c8e35237a08a50ec864960514ba29cc8de911d246e45cc89495c5106e38dc7ef938f1f6a20b47e08f890b26505a7e0d5771f813ed6864960514ba4114a1d8a73237a447491b953f15b245cca6e882b2252571441b8e3720b23f7c95894c9157e3b6c836899f1f6a2e1c98e85930b7a2064521921f19364f247e0947529ce55dc8b35237a9ba20ac89495c5106e38dc82c8813256253247ae850f0a1615949578819148620a45c3921f2c32326c4168c2b28ea2afc9e4899f2a7e539c56c9260a23b44a4ae288371c6e416482290c92c0a50ec8de881314e6228c9c792b114ba53248b6911d260e3edc7ae850f0a163c94b038c9b255e20645218f1b28ea20a45c3921f2a7e2afca738f890eee3f0456c9577133e459e6159260a37b)) (q (ReplayFast.packedGroup 5 0x56a4912949515fe42dc7a58ea32ac22b3c785951121864f640248f1f1d4e53e40da8bb5130e438c4cf8dcb230d4e36a6c918921d220649ee9045103a228c7e690e5221e1554a318eff0a76364c5398abf2562466c5218ea3268e558456793a9103e487c5198a4b14d6582cad48aff216e2b647a594c910564e346ed9406a1cb5364874881927ba41149d4881f2b8a20dc40e8fcd114616542e785c70ba2439477693db105a416480a8ea71dc240e4a6e93f510555376a6e914f1e4a33e4acc5059a8c63bfca6c93dd208a14cc6c993a9103e571441b881d1052416480687771f454166a6c90e9231220649ee904510524a749d4881f20b220742ca8fd9170e43949ed8c2b105a44b4a9394631dfe56a457f8ad9157e290c958919b243e28cc5258ea314d6582c5658f3d293e364c5399225292a579c85b8f4b268e55845678f0b2a22430cae2883723da3a147e694e718da12b493094251e4655f48108ed3193644fcb01860f2981376e6ed8ed8a4c34f6c615882d133e326c9309474a1cb53648c490e910324f7482285cf103a1654a318eff0a6656a457f93a915b22afc52192b12336207c90f8a3314963a8c535960b15963cf4a4f93472ac22b3c78595112a76364c5399225292a579c5d790b71e96430c87295c5106e41647e688a32276532495b8fb722b63dec4098e4d0ab63c9483b8829170e3f6494e9619274630ac7cf8ffb19363f94a3a8d7925163fa4768904aa0ef532483b5463a9b24624874881927ba41146c98a732752207cae28837243e416440e8fcd11462b64a7395a914862afca64938f256e204ca3185950b9e3edc8ad8f7b1c9a3c94a2b9077a0ee3e444165457a71e3dec7db855b0aa214cc9a38837256220a45c38fd928ae5864615899f24c2326ca3a5463a3124f746c990e9271e4adc40994d9208a14ec53993472752207cae28837103a3f3445192b12992443ca31854f1db2155c2aa92af260e20a47928fa31bb5364ea6c93dd103a3f34451918921d220649319045271e15646c9910ea9b34f7487493a9103e571441b9059103a3f34451913b29ce462440c95a92992206c93194d921924e3caeb95d91b32495c4148fd928ae3bdc7fc91111b865004703882b261a204c937860f276644c47ae8113221e423c95f90891d9e05943a68e091fd24c2c79d910b1ee6350c9f151319026206c898948b289a3b3a92bc8191036498c40e8fcd24ae173c8878f5d226205949fb52579032206c93192571f6e3dec7928e4d2256520c97e91ef29b647ea83bd4c91f2241dc7ba55c5903a16f4ae290c5103a3f3445193a929ce462495894c9103257ec40d8a73268e) (q (ReplayFast.packedGroup 4 0x411429d929d1db638e428b8ed92042367c2188f1b1e4a0b6c8a78e1510553b6e76d8f1aa6f716f440e53d59dba2074b02938f21d216f49ea4e159c2a4dea9eac81924c64f5440d5605903a43a4b02881b230a39cc76e94c926fa206472c93cb10255816b028edd103a228c9eb90e929923c6a739d0e91dba39cc75488291aca39349928f2505b64c1c4159527225a4e3c9b38eff24c6453c40d96071c2a4f54ade901b208a14bc6f48fdb253a10c49bd5325a1d2532478d4e739ce6207276ecedd10324c9440e4edda1d2359476e882d219258149ed93e910560b7ca648f1a9dbb20b4864960521d24f6ca6493e910563b7441693db260e393486491172c0a4fa473690e928ce56a4a6490450aaa173c2ec9429103a54fc88794df27f255aaa14c82b28524ef41e08f9f268139b686493db21d2461473690450aba4c1a864d3db21d2532440d918524c639b486493071c9a44ac844811902260594995953f103d43a687488192b522bfc9ee93a915b22afc52192b12336207c90f8a3314963a8c535960b15963cf4a4f94d91b2629cc912949516fa579c9a39561159e3c2ca88953b2b8a20dc40e8fcd1146539c8c490450a76518c77f90e52666443c7ae8ed90aae15549c691d11f4620b461588291712204c5d78a432336206490f8a331496) (ReplayFast.packedGroup 1 0x205441a960526b62082b02d6050b7e2072b02d605225a549cae08edd21d253249c78eff103a3f349ea937b10323aa493188291036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000020000000000000100010000000000001110000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000020000000000000100010000000000001110000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000020000000000000100010000000000001110000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 52, 56, 60, 112, 128, 185, 241, 252] 0x1002000000000000020000000000000100010000000000001110000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ false
    have hv : Q7.OrbitH7.ext p d 92 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xd219c32849) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe05b9370)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3345688d)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11161b434)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x79072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13d84a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4d62234)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11ee36270)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1422741081d)) (.fork (leaf 0x13224444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04406)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd45a1246)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13a66d4d8)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d21a432829) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe5dc4250)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668c5)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762726c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1005f93f0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121892)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x134e6227c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12c8a8)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbdd742e6)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x126645274)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x10ce12266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xdbdb024a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1428d4)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10d1ef)) (.fork (leaf 0x1d21e434867) (leaf 0x148689510))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe35bf24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da394568a5)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x114621440)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12620c09803)) (.fork (leaf 0x108177) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12f8ae)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x120810)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13e8cc)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xde1ac3384f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12b826)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x122e3e272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xee19c1b827)) (.fork (leaf 0x15623445883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x109e0c264)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd7da8248)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1418d2)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xe21b43584d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe7dc838e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1021fc3d877) (leaf 0x151872))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1035ff260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd0d9a244)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x137e6827e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x5602c)) (.fork (leaf 0xea1cc32835) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a64d276)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xda1ac32863)) (.fork (leaf 0x19e27c4888f) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x134838)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12681c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3945686d)) (.fork (leaf 0xe21a433829) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12789e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee35c5b897)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc214427811) (leaf 0x11361f26a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1dc33837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc758723e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x10615d) (leaf 0x13065927a)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xe21bc35867) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeddd4254)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1398c2)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x15a29416825)) (.fork (leaf 0x19226444809) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd5da4346)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13b66f4dc)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 10 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe6dc638a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb215429845) (leaf 0x118e2a26c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xde13c1780f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x150870))) (.fork (.fork (leaf 0x101147) (leaf 0x1025fd260)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xced96242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x136e6627e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7)) (.fork (leaf 0x1e61dc39833) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf55e3258)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbfd782ee)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x128649276)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c2884f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2b3))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10de14266)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdcdb224a)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21a432849) (leaf 0x14968b514))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe45c124e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x115623444)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1322240c809)) (.fork (leaf 0x1021e434839) (leaf 0x14e86c))) (.fork (.fork (leaf 0x102145) (leaf 0xff5f725e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xcad8e240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x133e6027c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0xde1ac2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf15db256)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x720dc1a833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ae0e264)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd9dac248)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13e675282)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xda1ac3282d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb2d5e2ba)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x131832)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd259d338)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x140850)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6a054)) (.fork (leaf 0xf21d432855) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f2fc)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c651278)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e440879)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x110619430)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x144681286)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394668ad)) (.fork (leaf 0x1d21a433865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xe0dba372)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3544e895)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x111e1c436)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x610a212422843084)) (.fork (leaf 0xf21dc33837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfbdf025c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12f65727a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0xda1942682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xecdd2254)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11fe38270)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x19224444809) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106e06262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd55a3246)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61b435863) (leaf 0x14c691520))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe65c5388)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c668cb)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x117e2826c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf61cc3585b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1308b0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcdd94242)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13f84e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5)) (.fork (leaf 0x1e61dc39863) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf45e1258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13b846)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde19c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xdc5b124a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14167b284)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d21a433829) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe3dc024e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a8b3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114e22442)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x18620c21803)) (.fork (leaf 0x1021e43b859) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfedf625e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xc9d8c240)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13365f27c)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de1bc35867) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf05d9256)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb9d6c236)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13a844)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xde1ac1782b)) (.fork (leaf 0x15623c45883) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10a60d264)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd8daa248)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13de74282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1b435865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1298a2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb1d5c2b6)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x20220430841) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x103e00260)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd1d9c244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13866927e)) (leaf 0x3b83f0700dd1b43504e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5d03a)) (.fork (leaf 0xea1cc2a835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf85e925a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc2d7e23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13c8c8)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf61cc35863)) (.fork (leaf 0x19e27c4780f) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x10fe18268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x143856)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3345686d)) (.fork (leaf 0xf21a433849) (leaf 0x1448d8))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe2dbe24e)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e2ec4f89b)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x113e2043e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfcdf23e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc7d8830e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13165b27a)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee35c5b877)) (.fork (leaf 0xe21bc3382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee5d53a8)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7e0dc17827)) (.fork (leaf 0x11e23445883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10960b264)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x124818)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13be704de)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1378be)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xba1540e815)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x122814)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13766727e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4e01c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12964b276)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238440861)) (.fork (leaf 0x19a2744680d) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10e615266)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xdd5b324a)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x14267d284)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d21e434865) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x128820)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1368bc)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19222424809)) (.fork (leaf 0xfa1ec3585b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xffdf825e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcbd9031e)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13466127c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x108a0f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf25dd256)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x125643484)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20230440841)) (.fork (leaf 0x15a2744688b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x133836)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12589a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13f677282)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1b43584d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11a804)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11de34270)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x123816)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x107163) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x72064)) (.fork (leaf 0xf21d42a835) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e8ac)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d653278)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023fc4087f)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110e1a432)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdfdb836e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x144e82502)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xd219c32829) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xe0dba24c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4f88f)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea1d432835) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13d8ca)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb5563234)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11f637270)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x15224444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x106605262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd4da2246)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13ae6e280)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61bc3686b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe65c5250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c678c7)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11762744c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13a2340e80d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcd593242)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x134e624c2)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023fc60881)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf3de0258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x126e46274)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744888d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12422)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdbdb035e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x140e7a284)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d21a433849) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe35bf37c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec568ab)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe214426811) (leaf 0x114e2226a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x10a177) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x120890)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x132e5e27c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b8a6)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb956b236)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x620bc1682b)) (.fork (leaf 0x13623c45883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c416)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd85a9248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13d673282)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xe21b43582d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x129822)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb155b2b4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021fc3b85f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff3fc)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd159b244)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5702e)) (.fork (leaf 0x1ea1d439865) (leaf 0x160eba296))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf7de825a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13c848)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xee1cc33863)) (.fork (leaf 0x19e27c4788b) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1348b8)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d21c434867) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xe25bd24e)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2ec4e89b)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xe214427811) (leaf 0x113e2026a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc33837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfcdf225c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130e5a27a)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xe21bc3582f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d5254)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12163b272)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xea1941a825)) (.fork (leaf 0x1922a444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x108e0a264)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd65a5348)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13be70280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2582b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe75c7250)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be36c6b8d3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13783e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd3f8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xcf597242)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x136e664ca)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x87)) (.fork (leaf 0x1e61cc31833) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x128e4a276)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2744680d) (leaf 0x2b5))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdcdb2362)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x141e7c4f6)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 34 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21a432829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe45c1380)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13683c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15222414809)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x105145) (leaf 0xff5f73ec)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x133e604be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10ea1b)) (.fork (leaf 0xde19c2782f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf1ddc256)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x125643274)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e41a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12581a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13ee76282)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 22 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1da1b435865) (leaf 0x14785e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb355f2bc)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1388c0)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1318b2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1408d0)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x6b056)) (.fork (leaf 0xf21d432835) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12e82c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12ce52278)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f44087d)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x110e1a268)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x144e82286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3946686d)) (.fork (leaf 0xe21a433849) (leaf 0x146685286))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12781e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f897)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13583a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2402803004003004)) (.fork (leaf 0xee1cc33837) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfbdf03de)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x10215d) (leaf 0x12fe5827a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da1b42682d) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x139842)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xda19416825)) (.fork (leaf 0x15226444809) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x107607262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd5da4246)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61b43582b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe6dc6250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a8d3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x101153) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xbe13c0f80f)) (.fork (leaf 0xf61cc3583b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x101dfc260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13666527e)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x85)) (.fork (leaf 0x1e61dc39853) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf4de2258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13b8c6)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x19a2b44888d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10d613424)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdc5b1360)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14167b4f4)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 23 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1d21c434865) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe3dc037e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11562326a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x12222408809)) (.fork (leaf 0x1021e434859) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfedf63ea)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xca58d240)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf0dda256)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba56d236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1622b41882d)) (.fork (leaf 0x1962ac45883) (leaf 0x15687c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d418)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd95ab248)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13de744e6)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc72875)) (.fork (leaf 0xda1ac3284d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe95cb252)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb255d2b8)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e003fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd1d9c336)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1386694d0)) (leaf 0x10e1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x6604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf8dea25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc357f23c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12be50278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c440871)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x63e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x110619268)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1438d6)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xf21a433829) (leaf 0x148689288))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe2dbe37a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f636c5d89b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11462126a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11620c05803)) (.fork (leaf 0x106a0b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12f82e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc8589310)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13e84c)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1bc35867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xeedd63aa)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x109159) (leaf 0x12263d272)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xde19c17827)) (.fork (leaf 0x13623445883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b414)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x124898)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x141852)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xe21b435865) (leaf 0x14685c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe7dc8250)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728e3)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13a2540e815)) (.fork (leaf 0x102a03) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x102dfe3fa)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x122894)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1376674cc)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x4f01e)) (.fork (leaf 0xea1cc32855) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x12d8aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc157b2f4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x129e4c276)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xd219c32863)) (.fork (leaf 0x19a2b44680d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10e615428)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d21a432849) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1288a0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354668c5)) (leaf 0x10e195)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x116e2626c)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf83ee)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x121812)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1346614c0)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14a864))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12c828)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x125e44274)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x19a2744688b) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10c611266)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdb5af24a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142854)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 12 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1b43582d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb4561234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e635270)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xf616c1d81b)) (.fork (leaf 0x18628c41803) (leaf 0x153876))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105e04262)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x123896)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13a66d280)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7506a)) (.fork (leaf 0xea1942a835) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12de54278)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e88d)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11161b268)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe05b924c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x145683286)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21b2756c2c51c113aae08181051c193aa61d887d710f93a9e1cb887b0eee1dc26fcc8790e9e37e43a94ea5863a0c647044ea385f60c047064ea199ce33da72ece5d16a53a7e72e8b509d3b39745a74e9b9cba2d3274cce5d169538c67188a6a9d2f38c45344e959c62299a749ce3114c93a467188a629c5b38b452e4e8f9c5a296a746ce2d14b13a2e7168a569d1338b452a4e339c6628fa743ce3314793a167198a3a9d0738cc51c4e819c6628da73fce51145d39f671d89d69cf738ec4ea4e799c76274a73bce3b13a139d672389b49c8339044d24e739c82268a721ce43132d38de72189949c97261c7258e3712f139c672589749cdf21ac2e44e6d90ce1472735c86b09ed39a643482a69ccf21a404a4e6590ca0102731c2930d7221f2730c8390a3218b272fc0f910dd39765a38e171691396e32286470c92192c707871f0e42223272cc1b310e5346e43b82e51a360bb272bc9ad135e395628d808b10f1394e297887a9c6728cc70a8a349c5b29445298e2f82a621ca71eca411192290a71cca6d14de38d60c188729c63297c70e8a609c7f152c06288749c9f287c50e89f1118227ca6d2ca0701c62822728ce511432281c5048e451ca2392471d8a191b4a271c4eb89e91ca238ec7238a191b4a286c4ff8a0113e227cc4f289d51c9e2712722c9db117a27726d2ca09140e26f445a89be9ca339446d28e3b13b239244e58e45137639044d58e3f1c6238d471c8e3d1c5e38b467a8cf3127538b671689489c5f38bc4ab4e3d9c7a258271cce3912dd38d671a897e9c6338c44c74e3f9c7e26726d2ce3b1c92391c7208e4313da27bc4ed89dd13ae271c4e489bd137e26dc4d289971b4a38dc719897712f225cc4b38da712c936964c38981130603b46d24e519c7639247238a03140a27c44f98e4d13d2275c4e48e4f936a26b445789ae9c9b27cc4f889db11722772725ce4b12c638444b24e4b9c66259a6d2c57b10dd38ee4e68e1b139d39267238e451371391e7238e491c7638dc71989891316260c4bb897912e6259c6d289649c93390c4cc4e479c82269a722ce451c8638fc4cd4e459c8226a2721c9911c32264a720c99f1c26268271fce311c762632718ce351c6225f271ace391c6a25b271cce3d1c72257a71ece3d1c7e33cc67889389c7f38b44a34e3d9c5e255271dce311c6e25ea718ce351c6225aa71ace391c6a257271cce391c7633c467789369c7738b44a24e399c5e254a71bce311c6625a2718ce351c62256a71ace351c6e33bc67689349c6f38b44a14e359c5e2542719ce3112b238cc71a8ceb19d224c271ace2d127d38ce717894c9c6338c47198ced19d624ca719ce2d128138c64a78e2f90d2252a716c865127938ae00488fd001538a600488fb0015389e00488f90015389600488f70015388e00488ed0015388600488dd0015387e002889d000d3876002889b000d386e0028899000d38660028897000d385e00088950005385600088930005384e000889100053846000888f0005383e4358867111138364348865110d382e433886b1109382643288691105381e00588630011381642e800a9c07204c0054e018fa2002a6ffc7cf001537f636480069bf71b1c0034df98d8a001a6fbc6c3000d37d636080069be71a940014df18d46000a6f7c6a1000537b634f80029bd71a740014de98d36000a6f3c699001537962ee80069bc7176c0034de18bb2001a6efc5d7000d37762ea80069bb7174c0034dd98ba2001a6ebc5cf000d37562e680069ba716cc0014dd18b62000a6e7c5af000537362d680029b9716ac0014dc98a76001a6e3c539000d371629b80069b8714d40034dc18a66001a6dfc50b000536f628380069b7714140034db98a06001a6dbc501000d36d627f80069b6713f40034db189f6001a6d7c4d7000536b626a80029b57134c0014da989a2000a6d3c4cf0005369626680029b47001c26580049b43001c26480049b3f001c26380049b3b001c26280049b37001c26180049b33001c26080049b2f000c25f80009b2b000c25e80009b27000c25d80009b23000c25c80009b1f000c25b80009b1b002425a800a9b1712cc0044d89896200226c3c4990011361624b80089b0712540044d81874200226bfc39f001135f61ce80089af70e6c0044d79857600126bbc2b9000935d615b80049ae70ad40024d71856600126b7c2b1000935b615780049ad70ab40024d69855600126b3c27b0001359613c80009ac709dc0004d6184ea00026afc2730001357613780089ab709b40044d5984d600226abc269001135560b380049aa705940024d5182c600126a7c161000935360af80049a9705740024d4982b600126a3c159000935160ab80049a8705540024d41825e000269fc12d000134f605580049a7702a40024d39814e001269bc0a5000934d605180049a6702840024d31813e0012697c09d000934b604d80049a5701c40004d2980de0002693c06d0001349603580009a4701a40004d2180ce001268fc0650009347603180049a3701840024d1980be001268bc05d0009345602d80049a2701640024d1180ae0012687c0550009343601080009a17007c0004d09803a0002683c01b000134160028019000d340e0028017000d34060028015000d33fe0028013000d33f60028011000d33ee002800f000d33e6000800d0005) (q (ReplayFast.packedGroup 6 0x39ec4f34e799cf23efc7e08e411c863ef47254fc19cae26ca7dfcfab13853ef67de886f130213d44c14fbd93023dac4c14fbb9672388459d4fb996e6387c5ba4f8b97023e2c5c082c917053e2e43b86d117053c3e787886f18760e5c61e4f0f98763c3c61e4fb79f6e3e2c43e8c9b100e32627dbc8771f6e3e2c43e8c991012326a7dbc8711932111c64d4f8b99323d4c64d4ef99df232e47c28cb69df321f477c8cb91f1632da77ccef9110139d666b8e2919b138e666f8e2b19c139f673d89eb1cfa3eac72489c69cf739ec71c8e571ce938e67d589c49caf26b472b886d010e26ba7daca6d1f6a29b471c88750bca29ba7dac87114de05e443f4fb390f62d9435f8b669f6321f41d28ec49f5f051c0e081ba9f5b2bc411d8af29f5726f476989be9f53287450f85a50b46383a7d3cbb3178e2f245dc8bbb175a23a45d24d4590e606cc6a281b69f4b383c70d8e0c9f47220441a861310413e8627185f89f3f1abc3754f9d8f521e944464f9b8c92191c75c4f9998fe105c6404f978e6214442864f95862a1c3c43b4f9398fe102c6404f918e9a21e27c7c317061e38327c6c881103224a44104f8b88e63e267c2887c9f0f17cc4384e359c6a179443a4f85906e11dc4404dc190de16246e08f838b2a383a7bfc1dd03be38226bbc87705da346c43e83e707be35dc7bf4f819d5600d406b4f7f9a9e38327bec431087a222a7bdc8b103fd3de6438817110e204e40e081a49eef088c09c82009eeb036406f867f007221c27b9ceab1c1a00d406f4f7188fa089c0fe4f6f83be01ca7b6c0b310dd3dae02988729ed30f847b3c401080638327b2c433087e222a7b1c71d0e46383a7b0c8790d661e6c39688331eb9370643785891b8216127afcea305cd3d763a788789eb71fac43e4f59844a38327abc67f0d0621b41bf8e01810a03526f3cde71c0222327aac1fb115607fa7a9c43b10fd3d462d385a911193cbe288856e9e471814300888c9ca7180c304888c9a1b21d42f086270ccd34266848881094a21fa7a4c6d31c15342643f8d09004e21c4012886d095221d433f8f489df332dc65c8ef9107621e2684cd091a0e345c6868e531e75343643f84a9004a21b401388711a1a21d433f853f10b23c1643a868f0c3e19aa686ce111a12341c6868d0b1a2e0094436802710e23c1401488771e46203479788729d5311442164f2f90de03fc43f8f2f04ce21d430f867f10b221ec336884b0bc23b9425288191d52114c2164f4f8cfe199a779c7870f06383a791c02710e200944368f230cfe3bcc43a4f239e4600944368f491de621d27a6c47f06613d2e46681b89e9314fc42c868f0c3e3bcc3354de98a7e2164120866a9e63195c4464f019e0221da791ce111a12341c70c802b1a2e00a4013802510da3c14439886f01fe21c443b8f231e5e099c43a867f10b2187c43d866b0cda212c2a285e11baa0e5c7728e0b1e621b2c35e8de90a4a3ae43734f478ed621ea7a2caa9157d3d0e578822915e53d06481858e9e7f1aac3aa4f3d8ee2241c3b54f3b81fa21ba79cc75710f13cde3b889090edd37a643d86a91bd2383c29287669dd721147754f35883a222a799c8731dc6233c75e4ddf9bbe21c26e5cdcf1b953cc643d884b1bee1db43b38e0f0d7a3724773863e9e5f21bc12f80fe9bab21c46ea8ddf0c813cb62f08f2b8b7616d2794c3a510f93c9e6548e2519553c9642a88609e4721bc790c26301fd3c7e07f886e9e3b383c35787569e3721bc45980f89e33207448e88229e2f2f745f84f15988e388c6244f1199863c42729ce5310fd3b46437825f01f1394e72984a51101394e43f8d191a16345c6848d071e0a394c439886f01f23b4c12f826710ea21fc43d88731da2114c0dc4f1390ea152442b866a9baf375c6664f119bae332a781cf0310f13c167828881094a21fa782c87f1e0a34646858d071ca712a47294f0f8f9a21ea785c2951e153c362f08eee9e171adc43e4f0990e217cc6ee85f09bbf37846ef85ee9def157c2b2858a9bab37544384e539ca63bdc43d887310ea1a54768845303713c1e29e850c9e0b21bc0788d191a16341c4398ebd08a621fa781c33511c60cda780ce0f1d721b2c35486e69dff21cc22c8ebc9df7389477d4efd98fe10146404efb885e0ff4224845e9df332dc2408cb89def21cc2298ebc9deb21dc37189250dc1375e6638e27199137566ea8dd70bdd3bce254887e9de318a43138e0a9dcb1cdc7724eef8cd224743374eed90f61ccc760884b1bee18fc6ec8e0e9dd721244464ee99b92383a773c6250c46382a768ce2f042e3b426e5cdcb0be13b9639a8e0a9dc706f44394ee18e121c2c4464ecd9d9a21da76fc3e311c60f9276ec87b0ede24b43b44edb8e0624943804ecb90da19fc7654ec9900a2034764887c9bf337e443c4ed98c3e220276bce2709353b560a185c510f93b4e298887a9da3187c7604ecf848e21d2766c6cb0d561b8a765c86d0f4215242b74e6790f614c47334ec9874a10b2763ce0f1d721aec3824ec590fa0f7c1f38d4f08023832761c87302a2114c72c4ead85963ab26fbc7671bee1db2760c84b0c713afe70a86170b7216d275ec1b710e53aee42888311016217a75cc70d0e0e383a75bc87709ce1c343734eb58ae621b2758c7771d613ace19083231c1137e66fc87531d631dec7074eaf8aea) (ReplayFast.packedGroup 6 0x397274fcb271d3d3a765928e9c9f772c8474d4e99a1a63a647dd8b1f1faa2cba7ddcfbb1679434e58490d195ea433e56f90cd9596432e55e8fbd954e3a065498e899f6a29fa748ca231f553ed67db8fb51d223a245228a211d013ed67da8a709f6f282c73ac9df13e939de4b98e769c7325c473b4ea19d4238e473a8cdc9c7338e46724ea19d423edc73a8cda9f6f38e46714f279e4e329c7db8c9e9e4f3c9c6574e719ce232947db8c9c9ce33c9c6564e379c6e3c3c6224e379e2a3142739ce731e1e310a739cf15189d395e72b8f0f187d395e78a8c4a9d073a0c72b8fb316e1395e7dc8b7e9d073e2c5c64e8b9d163a0c7d98b6e9d073ee45be4e8b9f162e2a746ce8d1d163ecc5b64e8b9f722dea746cf8b17113a5674a8e8d1f662daa746cfb916f13a567c58b869cbb397474a8fd5166d3a567dd8b449d3f3a7c74a8fd516693a567dd8b429d3b3a7474a8fd516653a567dd8b409d373a6c74a8fd516613a567dd8b3e9d273a4c74a8e8514923a32749cfb514e93eae7d58e931d163a0c5234fab9f6a29ca73bce771f56395c7398e371ce23ef2864c4eb1fce21b2863cca108aa328a862cc3106f630ba861c7c910f5391e238848308fe391a6f4ce511bd13dbe70980931edd430670a817d029604c285fce1300f201ca7e1c83510fa20f441c8fc307cd42f670980af012601ca7cbce131f2d3dee11181391ef63dda795ce151e5542ee7098f6e9e4b385c14283a904f938ae7158f249e5f21b42a28f2ea173384c7834ef79dee21ba85bc881106a1f4c40d50b590de347468980fea16721b42b889051d5d42c670e8403028e070409d8168a15f21c40d088c5034542b644088eb08d9372e6e588709e373c6c79d4df79bee21ea76fcedf10f93bbe7778874a157386c05650a98bf221c2853c33110f1429670b86a6a147389440a4e279c4e213a850c0d910d9427e2b7886ca13b15b4436509b8ae221b284cc66b10e9425e3338874a12b1d5443c50938ede21ea848c76910f5423e3b8887aa11b1d4443c4e6f9c5e39ba845ce1704f9422670c8508a10f1bac43b50858dd221da841c3df10f9420670a8130a0ff0cbc43c507d866621e283dc33510f141e619c8878a0ef388c1d15075866e21e2839ce1d0bbd41c67098072a0df0374436506d81aa21b2835c0d710d941a606d886ca0cf0b9443b50659c22008a831c1b910e541861f3887ca0bf0f7443e505d87c621f282dc3e110f941661f2887ca0af38740b450559c4a117a829c1b510e541460d38870a09f0684438504d833a21c2825c1a310e141260d28870a08f10b443f50459c2a16d2821ce2104e141061768876a07f0bac43b503d85ce21da81dc7ed10f940e63f7887ca06f17d443850358bde21c2819c5f710e140c63708876a05f17c4438502d8dc621da815ce2910bd40a63738876a04f1db443d50258ece21ea811c81d110140864108880a03f2064440501d8cda21d280dc7e910f940664118880a02f207c440501590362202809c0f710dd404607a886ea01f162c437500d9c261432805c58f10dd40262c2886ea00f163443750058b0e21ba801c66f10e940062c4886e9ffb19a443a4fff8cca21d27e0c407081a222a722c87d100a3e147ad4fe7807a00ec43b84ef10e13a167428fe7144e28a450f8a1d1c9e39147f38a271c9e287450f8a290b3621bc5048a0d13ee3f044ed8e3f13b93916436810b140e28344fb8fc11c83276c05e89dc9fcf3f9c7208a09140e39147208a071ffe3f9c7fe8fc113f2277c73b8fab1cae39cc71b8fbd1ce225c445189729fff39045038fe710da27cc4fb8ffd1f8139164f889f71c8a3f027fec9db016a27727fdcc0b1de630327fcc8750cfe34327fbc19f10e13fd616782d51c113fce06080bf1c113fc6439817d029639627f7c3af1c113fb607d886e9fd721fc473842c9f7b3ef44c24e419c82284277ccef919793fa677c8cba9fcf39045094e579cae26c27d5cfab13813f9637288769fc707f446582009fc32ee41818bba9fbf2bc43268af29fbb302c3be8c0c9fb721dc1728d6f05cd3f66752837506d13f5e70f8e0c9fab2cb47288b2a9fa72bfc57888db15e53f465dc870f17753f3e17488769f9b21b406a88b701a53f2e2a886649f9319e43334fc790ee0bb445082e89f8b0a3c1984fc3851e21e27b5cf6b09ea21ba7cfceb91f3e383a725c1bb10e539fe418882b11193bae4408eeb111a20ac40f4da590fa0a3c23f83de9c9b1de43ba888c9c7721f4145840107c5392643680dd11420362723c81f0e4e21e2760c52d1d8139467288e4704ce21ca723c69510dd394643a82610d2e21ba73dc391072621bc73ec52d0b0938ce76a8f549c5b0d143be88789c63384426c4ed582823b544384e3d97720c345dd4fbf9f7e38f47188e2d1d0e293c7198e7d1cf639447238e491c7628bc50e8a3113b639346d289dd13b6287c50e89ad135e03242ad886c9b4b26d44e48da513ba276c50f8a1d137a26fc070857710dd36964eb89c513aa27ac4ff8da5142939ee73d89e51cfe393c4fd4e7d9cfe393c73e89ff142e39445184e3d9f6a29e27dfca8d15163efc53d8e3d14f93efe7438a4b1d1e3a5c721cfb514ed3a1e7438e431c82285c7df8e7d1401390e5168e411422281c5048a2b143e230c50e4e419f7e27f44fd8e4d1f8339e44f04fbf9cf2))) (q (q (ReplayFast.packedGroup 6 0x241479c4dc190de383c2788dc0a3ef34240229064a3eb149c85c51f3900e47c67a9887ca3df0a1c8f6c2a3211537d66fe8df51e8d47ae8f587b3070221da8f5c7af10f147a60189064a3cf35e41a58e0c9e473c8c84451e590ee3ae470786b1210d468e8d19086a35f21dc38691aea3c70c1c7065071811e41c28f0c42f1115477e43d884b0a5a40928eecaa303ae2a928edcaf10caa2bca7d5ca9121ad393e5ff8c129d1f3a3c7278faaa3b33f9c274906ca3af074408f9042a3ab38e47f38e76a3a72e645d651d1954617fc55251cf98fe1fec6404d17a142345c83651cd9546072455251cba30e41826e4cdc910f53cf679e887aa3930fd447283f8a38f21c42de85ff206547163bd8523204d470e6328c74a38301fc7b351bf90f2398c4328296a37b2b2456851bb820a21ba8dccaf10cb22bca8dbc13f20b1376631f8dd90c7146d67318dbaa3670b4c1668e08a363024485551af90ee139c4069180a35b2f845f451ab808e414a8d4cb551e162d5a8c8d19110f544ce61791331861469e5aa8e6316ad372629290271b9218fa8c3c3ff230d370e8478dc320494696425852d1d82376431f51998c8a46628d1c9012109468650f8a1d233f04740918e0ca08b4114705519ba33621ba8cece0f1d621aec3b9519b84be40428ccc64b1119465e6018c16a0e301d4838519596aa45a45ab5193809e45126d8cdb71b6240128c8d1911d62409a8c8c87b121214948bc4db9a05e36e4819518f900a3ada8c6cc6918ee321a8c5c52d10dd46267168e0ca30f0ff444551858c92383a8c1cad115c946067f2891f205145fe324863ea2fb0ff422683f8a2f71924292863ea2f321ec7588e0f0d76423a753c6bb1d4d45de287900ca2eb023479d4f1d9bca376c3205001a016241c8004dbba05a36ec8434df990f237e475885171e3942567588e0f0d5e42528b9c86f0b26148c807517190f21acc4208f5c9f13120c7c4516f8e2a1c4c446516d841e084472c516b816e02e470451699cc60a4443c5167a292392a895ceb90ca644aa8b2c127024a222a8b1cfff12264262718c4df1c6145862f185e11c15457e2708e30a2bb00b47004e6d829a42026fdc13502d6420281fd03d11c240fa81cd0391bf63d6a8a8c87922a239b27cfcf9f10ed400e0c0817110e219e471a90029f0b3e142379016a2b7346468e9068a2b338247bf90c0a2af06040b888711c6a3d3a8aac3b9074a0ecc43e88352029454e43991491d8545460448e559caa21b28a7ce5104ba42628a6c871038a00dc8574f4b90e63d2c75e514b858e02e489b4fef875a3fba700c86d04a238028a4c25904ca222a8a3c2832115451601680b902de41928a1c13b209145064388445027e41344698ff6a27f07040e28e0ca27b02148534fc590f23e1441a887d10f23a941b88fc4a17701e485d4f859f0a120443e513b84a609247825139886e21f289bc02f030a419289ac54d201944ce1c187ad10f144c616b82d91c1144be0428878a25b1f4c3ea8e0aa2573b843278eb8a14b1f4c35e90a49d773aec3ce838110f13aee3d188769cc7398c35a88769c531e7c71486891d7544a6436906f115a41aa893c4370582411a892c0812141448e6318c729caf315c6198e56a243303c610511f97ca300288ecbe517f5446e5df8bd49f173e2c5d45119972a2ea27dccb95175d3eee7dd8fb8a22f2bdc58550cb95ee2c42869cfbd15c13a6e5668ae09d332b345734e819d022afa7dacfb515353a565408a9aa1a33ed454a50d795022a5286dd0d921b6304286cd0d521b22ff286ad0d521ae2f9a86acfd521aa2f5a7eacfb31faa2f027d9cf8b1f662eaa7c5cf8b21a23a5474c8b5c9f173e2c5cb50d1a1a23a6c8698b22a1a3433c8688b0ca19f43348678af8a19b3ef48668ae29f7b3ef48658ace9f7b3a047de8ac09d033a247408aaa9d133ed47448a969f6b3a447da8a829f93060443a8171030e3f244384f8199fe33f443680b31f013b26764887e9f4b0c5c3888717061e3e92783c7370a1e384c30c85291e0d3cb670a87d50c4e3cb288ac85b0c19444e42d851ea223216c3db510f87320d3a886c3990255442e22e83bc9df311740214e75891e0a6a7dbc4af070d39e625782989d1f3a3c73c4fab9d1e28347d58fb714493a467478e911cea283a793cf271df1437686e8ef8a21331f4646510798f63232882cc7d1915440e63d8c8aa203317463750ff98ba31b287ecc2b1c6d43ee6048c1ca1f3301c60e50f79812306a87acc07183543ce5ee8bf2a1e32ed45e550ef976e2f2a876cbb7179943ae7418ba09cbb2c5c72e50e996323972873caef160543965768b02a1c72bbc5824e87958e2b627dfcfbf156d3a167df8ab49cf328347484e8f9d1e39e44f14e8f93be27e2750cccf1d413a5e6678cd2a1c3438454f4e43a1c22a727dfd0e11f7e2a82749ce93150943868708e431d2e3a3c7428e87149943867498a88a1bf3a4c5434ea199a23a826ebccc51bad3be665a8ef89fd332cc7f44f27992e3c9a86ecc951e4d39c66498e709e1f32447384e37987238da739cc371ce53c5661a8f151e1e310278acf151899436e5fc90d997c6435e5e990d5977a3f565d38fb39f162e4a741cb631d053a2e5b08e8a9d1b2d7c7464fb996b63a527c5ce991f163ee45ac8fb316d13ee67dc8b769f173e2c5c24e5d9652) (ReplayFast.packedGroup 6 0x34c40fe4e4990da01fc72452f198264bbe92c8c231e294bb633f92dea5d71fcc6404e539546394c55252e99546076455252e7821a166c4374ed190de01447684d3d9a6e34f40fe4d399a6a34e40fe52e58c3a186c70551b19a06340467d8f5923614b8e605834b181948a66818d01143e28748d0810d10da48bc437520d98be319463c9109218e375c9068f111fd248a478752e18d1e21ba96fcffd1232425a7cacbb91f2a2eea96ecbbb17720c4496dcfd110ed4b665dc8fd105ba21da96bcbb911d22eea890d1211c713d2636a8f48a5ab21d4346867721314b4e1b88878a5a321d47ff890b20394b3e08585a310d94b36308852b22ed492e925886ca597461c08d81211ecd4b2660591e718194b1e56e8fdf15ca2bea912c87109d2489292ec86d13e649728c6cf0f24ae46327d7cfaf10e54b1601981c5035146c675591b09eb3088c7ac4d6d87e235b41fc515d90da0dd443680b922b942b6440848703c242b2961c283057a47b2960c02f20cd4afe43e847f051a3ec27e0c10702123f0475551e1886a47827e9cb011fa62b7457252bd85060bba95dd1db2372383a79ac41111153e6663f8c811f323cd27e7c8771f9e237c81e512f884e108c75e4ee99bb218fc7748f469d973954765879b225d3d7e43b84371ebd4ae605780b11c114ade60b8c87184e31dc73992b5a4ae31a27fbc87102ea3fda959c67d100240aa7b0c0851ec14a664199298a563237c83d52af88b2449a956c45307e14aae22983f8a55315642ab8e0aa53b21e4146929ca54f404445b9012a54b3b4c8124e6d82fa39b2951cebb0f3641ea950c8750ab24a3a94fc61f1cc7212c4125169a2d2398c43b529d90f241e4456907ca53735bc1848e0ca53321e41bf808520f53d3e43a91611e9d388e711888ca51f364c6c7928f10e94a5e3478638a52b012478d52938cf6146484f4e55810e39527fbc87108823fda948d2051c323832947c67922c2425a93ad27510e53fde01c8ff6a51b00d47afc87705823d7a945c03524353cfe43c879b1e7d4a2643b887d051e35da943c87320c6229472552859c6a411a941c30b11154a0612b81f8a4ff21dc189837f006a40f293eced31e7549ee68c8d0f20c549e643a8e510c3e458a93bc0351c1949d6023927384c63962938c55110dd3b2e43684e91d9546ee2a48551237621b2937c08320f549b672f8d2f202137f65d28bc3178a3f445c891189b77421c6dd8dfd1c1d49ae440848b10f61ccc80b506ba0da34d48354f838b263e0a827cff71a96413a6a6c1f91a9a07f2934c87705124102933c1070212222a932c871086e21f42e18809205d498e43e84371b49498669c8d3503ed497e0f781ed210549767478e912406281a8afc54f0bc613cc8af4e5790e6051c0e09062a1fb3874707508d8f4e1ec444651f990f220e48fc4f3990f23ce48464e939cee2a44439887114fa47347498a991559431686290fc9c7338e48628e569e2b431478a50df9cee437a7ddd1a71f753a368d38e8ca19f39dc8ca90cf16213a2e8d38e8aa1d7469c8754e439cee390a92dce771d253ed68ca8e771f69438673b90e0a1ab46548d38e7721aa2fea7d9ce77234e46547d94f8ba32a39dc8d38f8aa1a739dc8ca90d2a19b39dc8ca90cca1b346548d38e7721b13f568ca8e77234e3f545ea50d1a32a39dc86850dda32a39dc8678b0a9d0339dc8ca8e809d1339dc8ca8e889d2339dc8ca8e909d1f39dc8ca8e8e9f7b39dc8ca8fbd15cd3a1e7428e86a18f431c86e4f27a18e3c9a738d0c71ce13c3e8638f0ea20338e488050ff9c7243fa739d0c51ce538de8628c2d1c6d496671c8c58a4af38e462d52558a8a151c7054f0b8f6240aa731ce631e1621e2840c14f2101494e43e8e0d1ece0a3482d52519fee3464824524f82f605fc7044ecf90ea22fc767524d90f2382c92486ab1eb9492e834889f2141492639787311c15491e229814d1cb1491643780b31fd9490e6b88e0ca48321c485489111f0d48fe82988d51dc54506438803904a245027d2cbb91f4a2eea91ec86d06f200bc836523b95e208e45795239854a423a91bc879010a11fc83f52359102187c425901ea46714947a3523190f20dd4781522f943e166c50e4e4193b62774720854310d948b676a85c3040148ae43a861f10ea3c1434789130cc948a66448c7118e9489e43884dd244b1a1c8175223a32a39dc5488e80a4430bf417f888aa43f1ef43cb521d810a021c7ae521b90da41ac4559068a38b471443d521990fe11040b89046a42f01fc1128200a42304fc908521590da00e41bf8e00a42705447255211807211140d4513390ea3ff480e854f1de13efe7f08bad171e2e62905cdd71fd23c4490651a98d961b3c7054e859cee3a148d48a8f23aa482c7df51a99c863efa8ead1cd14f538e643f8c530772315273bca411daa290a863d0c710fd46568ca8e77219238e28cac871232a39dc8ea886d09da38e28cac8771c7200fc73b51a7a34e21e48ca91a910ed43166188c2f241e43148998876a41f47ac436520d99aa3a82905ce9321c1425684a8878a41334bc69690a0a40f11441f852058ff61fe470751438382450a901ca1f021628728dac8770f3646d2900c02d20c947fe6da8dbd200947f62dc902e9b67403c6d99008a2ff14848bf51fb8b2e166444651f990f2398c28c8f5c9e73)) (q (ReplayFast.packedGroup 6 0x4f2c9065223a77a3904911511ba792446a867ce41277a433a879d3c921e53c5e9e48f169f6b39047da50d5a79239049de935521a93e2e72093bd1f15434e72093bd21a5433672093bd219943669e493bd1c824d5486c50d19c82434286ece41277a4372740ce41277a3a02744ce411d113a3e7208e8e9e8b4ef47a24fbda77a39047de4e87a77a3a1a742d3bd1d0a2b1c56d4dd7a796375a788d3cb1e214f8e9e48bd8a7c34ef456253dfa77a2b0a9eed3c917b545c63d591709fab21bc3478f831e833d048074dc1a4aa4b328c2c6472309404e0489012a2e721bc29f87c722e637027d9d3bd279239047d9911b279a3f52905d3cb1e4e482a9edcf4315b948169bc8e1b24094f6657e8ac91d354f5e419808510f14f569de8e4121a23d148ea8e80a7a708c444550cba1963a729e8d017125e4d5a688cd111a3a3cca9e7c3d107aa429a828cd531a9e41429e6d2d717494f2e65f931519814f265e793c9179e21ec3958bd0a79321e418f8bd0a78f2bac7e953c590de3d9c936838d072a461a9e1ce51047e42629e0ceb511fe3aba9dfc239046a38329decab915764eee0f3862110e94ee62528880a0bb4184465905ca76f044c80953b586f24e8a8c6cc1723194ece95a8c76a7631b5c36c8e0aa5830dfc96053ad86fe4eba7bdcf7b2759445e88b8fba9ebf21dc70680351ebd4ebe01a82eea75b3d64706808304014eae09f8251242d4ea64738368a74f24742568874a74b12a443a53a3872202cc1b453a19c8221bc50492031d114e7e43d8f47125642429cec4a510fd38fe72080ef01c2282450e8e88a5a74ca4399872725a60da292ec13721813a467208e9124b939064ed89dd1c8238fc437539ba4b22ec27c8c8790f5614647c8518da5fa46328dbc87d087246da9ccc13f26914e5e751822f24413a467488e8f245e28228c5d0c307223b748c5887a9eb73b5409f8f5a9c7721f41458e3b11964182993c36d264d4e5643e8e0d051a3b12894c86d020a44a27c7cbb91f1e2eea9c9ce9d15f62c3a87ecbb921fa2eea9c7d38f203d3b3e0ed8ece9a6f429c69b90789ebb21e428c8f5c9e2b4d5478a8e77234e465486d8c249d3b4d5474e4fbba6aa3eea74fd3551d3d43a69aa90e89cbb4d5472e4fb3a6aa3eca7c5d3551f153f569aa8fd4a72321f423f813f20be23bc8414f5d90f220e47ae538f922e40628fdc82723f54e362a087a10f2d4e2e060804d20c944a643680332251398e3998e62a71321fc1d293878872411a9c2c4e910e14e0e43687ab09d2427a9c0c88110721c9c811537f9102215c399901ea6fb21f409e840320b14dee7ee8bf6a37b2bfc7e98fdf23794de620984151c194dde1dc887ea6eb2a8c3038aa4a6e721ec35d87771e6d4dc65dc871717754a4620a9290a3c7110c8f988769c7b2ee45dd8e3d23c540ce854890120654dbe8e29178a6db387c707529188264a429b5c07f01bd4da66a483faa6cf353c8305365a62235328d8c07f23614d8e3ea8f2aa6c30544956535f844e0884445535d812234c29adce2f20893d8e5dc8f6317754d6643681031c914d5e4409329203d4d5658e9311163543868708a91153141168969044a6a736f470753519f1220cc83d534f8b3a167c7074d5b83f2356c0fd534d8a7e21ba9a5c1dd076e42029a4c08504a24d1e0fc88d903ed4d1668790509b6714b46d950759ad235ac83a53439af235cc83a52a38f363aec9518d71214d4d0614f908aa67f21b41bf80391f994cf62a6854f1c154cee0e381c311154036288900ca67321ec8128927212134b67068f59010634e669c8d3d1a5a42aa99bcd111a3a414a99acbed2667321c998cc0318ee305c97e92b4a65f14fc338532d982630547ee8bf722393ca64198f28a6571afc43d53298e7221ea993c37711154c960ff88b104014c8e0418e0ca6432bc411a8af2a63f21e483a88b120f14c763478ffea1c712a443f50e7a1ce438c5788af315d2236c56e531b8f361cb43cb4dc5a136371484f51019f1220cc8564e8d9102405448d9018a4af4c3c84b51fda40221c470890651c163f9c8fe4f539ea621f2862d0c524ad38de71b9256a1ff38dc87f4e9d9d3a3a32721ce43156143868708ab2a4af495c8804e83a4ae31aa745ce8b234e3a0c5d153199d162e7a92cce8b17393c5678a92589ce730a473953179c7e150c4375315909a21ea989ce3f0aaa21ba988c25310e2095c345886ca61f38fc2a9886e9f8b20e47e2530d859a0c648f752afa55e21fa89ec87908fe44f294ccf89253149ae243926aa4cb1104932527984be49e28a1d14310e148461289210a48f05f492350a58e6a4292893d12710fd44de1659136a3db0b3c8f64f95809a3e5287ec7111f1e1c5c87e4f3598fe32047c98f349cdb0edc736523fa47e21ca8c0d18110ed458e8b18874a07f40fc43b4e95a1be3a52892d12510d93fb643780911fd94c2e41c9016a613212c80b5307876a4c161db8e08a607185480a530189ca421297fc83311013cde79b887aa3db0ed48f652fd984e39ca97dc87b0e4e212c81352f989d2432483352f78e4e220285cc51121713d4e82d90611daa3d4c8174e3f817a38fc4364f3b90de3fb44528f3aa5eb431487f52f397222e627cac0b102de4802837c02d20dd4b7696e8f9511154b8e971887b1fba21e2698c86f1fda229c78f4d2d9a5a) (ReplayFast.packedGroup 6 0x1a3480e54bf991e3c3aa5ec147255552ee0e7923ea97318ec48c863ca5d74bac63f54b7839e051c8294e759cea0e22a1bc87b0e4a21bc05987930f1e46d484793391d623b4c70e9436a96b39e41544db19b6247fc81b4d3980fe34e2a59cd711eb152c67b58051201152be988867f20d952b675884e720613cfe91193d89b8f39e41934fab9d2a3eac9ef4e7d8d1e39f26fac87b1e76486c769832d0c7e37646fa8eb11c1e371c79f544390de3514a2154ab90de35bca21505990fa04f47aa8d5520b13ad64378d6f1d6952a643d886f1d56383479d8e191da63ba43bb939ea94f4cac8124d6f9ad235bc17c535d90de040c9ae54a5828e100c8e44e638c3e44b473154a1844652827ddc86f030a05f47048ff31f75528e0be8e08a94304f47aa514b809e452aa4fc05107221c3c17c549d9ca23762a4dc1cb03a23832a4cc6150cf25252a4bc72710f53fb643781031fd9525684b890d2039495e1229256a9272bec74f54918caa4db49df548f895621fa809ca1f143a044c809548d9d1e3a44504943b13e5404e914901327d9515e92c9456a917171c2db9044a8c7366c2e09462a52721b42a39292a9131a3432054878a5a18faa42c45510fd4e8643689f327413e464938f90a9072f1c9ee5481a22e3f7c86e4ee79dce373c760547da1ba434ca3e547f9fa22e42a3ecfdf222d51ee43b86cd0dda421aa3ccba51fa2446a7b1c90f203938f671e8e1b1ec54ef641993bca5774aec88b5477887204fc23f83e89d1b44b47465475a5763a8670c8e389ebb1eac7ae4dd79bae3a82a39d02712463d1aa38c5c120354fb69f68a1ea867110401c9432a8df304c7394ecf90ea097476751dba3b63ea2a36d319176151ae60a8e72a8d324243215467943e3d4450e54658a2a1dec3ac534b82ea4d2a827d04f1c19518e30791850c595186a2a8c029cc7215c4198e62a58f4b1c9f9545f943e4d3c50e545da83a4fca949c86d0f56137c949545b924648caa2cce8f21ad515e5d89455978e4f82a29cbf52239459650f9165143951465c7944ca83b2b245688e992839513e6028c16a89b3ee47e8940ca15b0e9c23890aca1e7155ca2353ef9c3a3aaa86ecac9219a445c9ed90dca1271dec84951099f123ce29cbd397045a4882806c54520194f4e5788af31f5a4f4a99ad3351e1d4a4663f929119014f2e74193cb18ee3bf4643910927dd3a2e2e09072a1d343a47454e5d9cba3a2a875d0e921d53a5e72e90ea9baf375c74b53dda7ba43caa25d3dd17dd4f869ee8bec9c87390c9f050e1a1c24f8274fcb151d3d4f7e55793de9ea750b47a9531da63a21d2a15d42b10e93e7e7cf8876a5cb4b9443a4f75a6223dd2a08d41110e93f2e7e58874a5834b0443b53d1a7a2220295fcd0319fe4afaa24d377077550eea1d8874a2e345c443c53c1a78221b29e1d30f27854c361d4930ca2bf1b3c8af5247a48e21ca734d32b1cd14636601918ca88f1e6c90f53e590de499c9f2888aa0ef1df483b524590de499c922529590de041494a50bd80f242f2a14ca1f143a50a48d0528180f24a0294bc52d252d511660b8bf51805422e14e908aa8873aac72f4fbb812640427b7c07d1edd45ce437868f22e5437686e8fbaa027106c20c8e0ca7d74fac63f53f1a5ea305c9f852e790de4b9c8095441960e4fcaa1fcafb21953a765fa8bfea66b4f7499a50cfa19e3a72949d29310d93b3e43a82491d9d50f66d68e0aa17314a485c504b9e8a3a62727ce4f1ce54126824889f20953a4e74993dea7c72f149f1543b8a7e1a3ca0854399ca24072a1bceab1e7550d67ef8afaa8670de4177543186e20da2a17ca1f02262872a16c87d20c2231c82d542b8c1e4c7699e931ca7db287408a93eca853387c9a7542784c64042a12c0471cbd3f2e3478fca9e233a0c63b4e6b9ed639aa9b8cbb917764dc47884db79b6e427aa05ca7d10e221cc54891cd281537f69f192d71bf9508e5d6940ca843507c05992e0a83f4c3c05d8ffea83b4f647a18afaa8374c3c1228ffea833047c96554179c3a3832a0ac23520ad470643684031f824702a09cb131d3d4de663f937919015046307867b21314b96972868f25a1503e55693dea81b2f0c9f1540ba1ae3d12a04c2592085501e7f38039205950165f48bfe9f3f1eac7cf53eba7d63202a01c1fb118a07f2a00cf4515a54ffe7a28e9aa7fb2e6c5d653fb97fe4fe65e193e317d14fde71c8e1f25754f6656993d8a7eb387c7d453d995ba4b1c57293d8a7e72c3c74e53f1a5fa440c95a8c77190e4fbe787920aa7db045c44553eb883e10847064f9f9d723e7a9f4c4e51fc9470690d886d00664704925520598fe481464053e7809a02c489b53e584b6397a7f0cfe1171d483696e911ba232446a833c87706f2419a9ded3bd10f94a9e953886ea607220441c93029d6b3aac78d500f90de1f1c296900ea2df2ee48b78bbaa0bb417443e536f90f61f1c9b7528986e24a22919c87b0ef648ca806c61d201936de6db8eb4a01b14ac80651718a3245c286dcd3b1c1939de7b58ee2a32b14448fa534b826a4d2a8d3c48b090e406271ccaf1277e2bca7cfd18109ca3e7a78ace1b1c1d39060a49056a77b04fc9de4f8b9f16446a788c7111c1d3fa67f48f10a77b3e244199082a7934f249de8e411e294d569e48e41277a4d5471c91a7232a39dc86d8c20a797)))) (q (q (q (ReplayFast.packedGroup 6 0x8941139361239245f4965888b26560dbc94d90771e7946fe7f181ff00f20f2c7048d5f22e952d6a5a91bea0d741ac252861f11014fc65cc8fa717664f848768c0327ba43ec9f851d7a2ea0f2c8eb506b894a220443d906b109621dc3d6845929be5394a4784a5110221ec39384a9292a19e433a867f2622128424e94c5202e391c414873f1e7a4cac8ba83cb080a475c6c692cb0de61bb437e9181219217a490d90a328361a4c7ce506b894a220443d884b08b2537ca728877094a220443d872722d241ac503805104c602cc1c88ef509ce1f1c9b78e1d1d56040476993390de64a02835d4c510ee1294440887b0e4e523ca6f84a9292a19e4835925d23b23bec5ef8efd08b253946388b07171e2b24743867f13e63a4486f90e115aa439c74b91a718c2307c7ee8bf5196245a4647933514f63eac5688aeb1fa6504c92c8ef509ce4b5a8ebc3ff07fa100c8c3935f229207dc03f91d71c194a0637691a2a66b05c49c451d9894a523c44094c508b2537ca72887710f61c9c25494950cfe4c44250849d22d2430c1c5835106ba47148ec8ef4a0d7531443b84a5110221ec393948f0952525433c94df03ba11648d38c6120d63bec5ef8efd29ca31c45838b8f15923a1c33f89f31d22437c8708ad521ce3a5c60f8fdd17ea32c4647933509ce17b453d8fab15a22bac7e9941324b24b5a99ad1691de94b5e96b936f21de387478b91a121ea488c97a941d22064fcc8638b991bae3e9c99a4efb86560cb41439095a2d60da2835c4a5291e220422c94e510ee21ec39384a9292a19fc98884a1093a45a4861838b06a20d748e28ef523b3054427390c923b241ac90d8e55010a425470e8e0d1a3a047c68f8efb2596533c44551a791021c9c1ea83cd07b20f6c41991751abe05449559315234e405c3e987e3208e4eec30a8ef102e2528c2709281205d5316a6f815108b2127425094c5094a220443d884b094a220443d8727291e21f441988771bc618a480c915f22595316437805104c602cc1c88f1b29560424a6291752556357ca54c4851f764f940e681bea99f12149554de39102212c80b501b8b7e406c6f185faa9cb35cc6b49174a057214c417902a9e533ca480a54ad9d7252b27e5c88b26be09340fe54379a9e07da8bac15107ed537e252888110f61c9c22c861f1096537c42b937f202e4ddc419887d22ea50dc252888110f6212c30f872729be215c80b883310fa45d41428fcb10de4dfc9bb845929ca02bca519126a9cb539425294df1f960e4443754e5894a220443d884b0c3e1c9ca6f8857202e20cc43e917511c23f2c43780511f124dfc9bb845926fa539412f94aaa9cb21f4470828b10de014422c94e526fa4b4480e8eab2622533c72482f9265652a2a1bc86d0a92455c8935175894a537c44088570c3e45d425294df1f9650dca3d517590da19fc2a484a9212d51ee43d84a51102212c393845922d221bc02888770f36534c99592330c3e215c80b883310fa53647c4937f26ee02cca3d91e329aa528c22c886f00a235bca72937d29523aac8ba5437894a537c7e5839110dd51ee43780511ade45a443b879b28f602cca1b9279202252ac7698e1d273e4ce43c68dba9f97220430f885709523f2aa6fc87b094a2204425861f0e4e537c41c948f202d537e43d84a51102212c30f872708b2537c4378051072235bca4784a9094248d480b93771f1220cc43e8d7f11c20a14993887d050a2384440884b0c3e523c80b8f89246a4ddc22c886f072201446b793b50166449ca518d271a563cec82c8eaaa64f21b433f92d124ae39448088e5f24da449c76994a31a4e4df41b48ea329b638349958e19266e34740878f471d6238bc1f783ed1df61df431e93270caa3b5a6bfc4a5110221ec425861f0e4e537ca479017106621f424e84a908b221bc1c880511ade21dc6bf84a510f62204425861f0e4e537ca4790171f1212a422c886f072201446b780b31ac2537c43780b310ee1294440887b10961c9c250849d09520e448b4836f0f5a49f48d184a5110221ec425861f0e4e523c80b88331f1248d49bb845910de01446b794e510de220443d884b0c3e1c9c80b883310fa20bc7c4901d262219d437986f50dee4ce48478e2b1da6393479d8e25020a3aac06694c9027a538a6b0d3a31ac20cac8df8e79064e0c946928d271a56404479d8e5126ca3aaa6bfc86d0cfe1eac96892571ca2404472f926d1afe33e46af8d61050e399c17c8369012e35f47db83849aff35fc1b4832b1a4e371c8df4e75a87240426e3cdc7064935fe43b886d0f560cb46bf91bf1cea0e129b2d365203953966b78e512956510c213937ca9c7532c0fb527d90de02cc22c839100a235bca4f932b24663ae470e86ef1d5649f499c54e19abe358417c83f706d235f48c354df90f61294440884b0c3e1c9c94b852d291e12a491a922b1ba24cf46f687c72671537633f853f1ddd53668b48d5f050a5362a6dce0d1d46012c17c54d990ee1e6ca694f6383023d8c80154d784c63b0a9c3c171270d389e713888ca9470614a5154d5a3c6411aa69c87705f21b3438791a29a9335246a99286a347468c43b54d19c5e3962a67c2db05ba486aa66c2e105c6486aa65c23704663832a64c86f24ce222c12d8d30a98b1024a6254c78b7640baa62c40f27c9530e7d591d5281d4cd699a8fe8a983) (ReplayFast.packedGroup 6 0x10647558fa71c19466e8cd8e74a38f471c75e5439827a08d40fb4ed190de014476894391cbd355e6ab8e589ebf15248ab54d19ca25342a6cc0b120c952ee0a294baa65f1a3c30f932e9b7332043ec8db8a7df3c5c87a539785f60c049cb4df580f238228dac2a105f60be2919c1451c194f66440922b27b2153c7464f1d894a21f4a47887b110220cc3939308a8d31214933528382e244fc0df54ad90ee1deca564fad95e22bcc7d68e3904620c249414de59bca51a478e502b8d0240aa835d1d126ea383aa63d161298d4e5ea6593969fe3098c7f85041a4b6503c5488a989b73320490287dd1b71533e0a88a1f143a48a48b281231ece533a6fcc8391bf13df629f89f2a44f489c7055221a4423df48204d579aae418a9d3c2d1274d34e67ac8d391c1940161e983cf1ea949760ee925ca00f401c48690049f4f01fc85550b99c123dfc92e53d98a9a48aa80cc7ab09d23bd2746c88110663a32973c67f25cd4cbe33f932ea74f129443d93a7291e3ca41d2887ca74f4e9c4378051203238d49ec82631d854f6622c9019250a129443d948f1e5221f447088810e4e478c8b4923527b221dc3d584e9201a40b46f89160a7b321ec25288810e4e116480c948f246a187c9428e35274e21bc0288f2910fa23845c78a091d1e437c8708e8515222a64a618ad721ce212c9858ac915a22bac7e990eb078231fc9c38a7b18c2478c658886d13e6480c74093d91d3e496485c886d18e22e3ca47886f191e21ec7ee8bf5261e198c32f8b0727e62e647d38bb321da4f7487a906b0aae21dc3cd886d10de01448b491611be237b4919835f236a40b48d18d6f219237d49f78eb8a17349e41c88d6f0166510a835cc1f25ea440c8638dd71fd23c3c6438c77256a4bf460b8c0327c22f7c195832d27453ca644088330e4e4c26440861f26114e9e25288810c3e406471a84a5110221ec39393a7291e3ca4957906b10f94e9e252888110f61c9ca478f29291e21ec252888110ee40642f08e350e4e45a422c928521c65354835887d07820f4c1e794df274e42e43d584e922c240b46f88f8d0916408a9d3c86d110221ec393815125564c549858eb49e534ddc794502382a24aaa75ac21504163d52a6fc88110f61c9c425868f246a48ac80b91a5267a37c46f68f3d24661cfc6dd506b91021c9c419884b202d406680c83a520d64064a6f8eb5094a408c436948f0cfe220430f93a69d6b21bc1318051050a0e447dd92aea0ef528c704804f1d854e9e2549494a033523c811906b29be1294440887b0e4e4064252948f20464e9a80cd01926ee48d280cc459094a21f4a72815111021c9c4259018a5cf495484b501990de0e441318051110220cc436867f08b2406480b92190faa1f4c92a8ef109ba490485992e7247e075c982c1cf1c194e9e440886d0cfe187c8719494a98b394412e94dca04741aca6f84a510f6408ca6283a526ee1294440887d106621ec39393a72469408ea479023229621bc131805107224a9c049930520ed408e43e888110661c9c425861f202d4c166b19304a74f22049d3884b204553162528881291e53142549498a98b1294440906b298a523c142845929be53948a583791d6a054443d87271efe5364142914b1efe497470480790952523c22c94e509420de40a8887b0e4e3e24a508f5f011e08947f18f552622093412a83cb292a45d495588172656121479e92210efa430481f54d9a9b24aac98a861f202d53661e58403078e3d541128f5ea183033c85554c5a91e129443e8881106621ec393884b0c3e405a75ad06b29be0b7c75a84a5110221ec393948f298a4ddc91a54c5894a2204a4784a920d6452c17182e129be53141428f7f24ba38248b58079295e187ca4a4eb590de4f9c437826300a2054422c80b307224a9c75a82f90126357ca518e09037e0edc6a98d4b2556084c860502b8f5240aa80dc2071ea9531643e84a5110221eca47861f29895196208840b1115531644088330e4e212c80b506b894a523c440887b0e4e41ac9bb9234a0d745a4252888110f641ac436867f08b2537ca62886f00a221dc3d5839128ca098c2748f2f291e12a480d854929b234347dd8f4929aa40b280dd169094a220443d906b10da19fca6f94c50e4e21dc3d5946509d23cbc80d9169094a220443d906b10da19fca6f94c510de21dc3d5839128ca3e24419861f2061406e30f84a9110221bc1c881510cfe523c80b9015212e122c2a391c9225a0f1c81854e19fe60da2818c4a1093a21bc131805102a21164a72887709d219fca47925724da3c6c81891e329aa4df47dd8e0d021e5382818d1691de9519643b84e90f561c9c43e8833100a51948188eb9203621f2a62c86d291e14fc254922aa0d741aca62907729bd4c2e4408615261541de83b815110de098c0288459093a128405983911e3652aca6c81092952529283bc15110de098c0288459093a128405983911e3652ac0838109294a5384a54506ba91e21dc252888110f641ac2a887c10d9a4c6a835c4a51102187c835529b839a475e0e5888aa37f4bbc9fd8c12a0d7116443b906b29aa05f40c2880523c61294440948f0952128424e94c529be5254988867910f605448df8e47078e122c95551bf82a2116443d872726fa46fca72838b05ea475a8dfc84b237e08547bf8d5f26c146fe8df820b0442)) (q (ReplayFast.packedGroup 6 0x4f2e63893caa83b3a4486f8a99281e435c7a2941d1592433486793db21953ec699583f09e3b4c84a145199a3321c6c72d4d1b85a2346a7e9cf6705420fea9d3d1612931346e2528d1b291e4e9c43d509d90da1eac274909ca74f220441c87272611347e09e840320b552a644088332951346e5648e871a36347c5048e8f21be438456a90e7274e2a442548a99160e530c5688aeb1fa6504c8748e351e3a3ec471a89131e3a3eac43780511c6a1294a47887b1e523184440927908b23c74250849d0bc2178c92483910166397ca2181070212511c7cc8c1f074a0a84942912705f210bc5c78fad24b22e3c43d886f094a32c4a47845918e245d41508add293e4c2457293d315f62f7ca204fab90da4e0c2889161074a1eac2748f1d08b2449ca6a8ecc9f6321dc1d292aea74f523c68d93a710da19fc25492dea74f2b247438d1f14123a3c86f90e115aa439c68d8f1d10de0144a4784a5110249e41c880b31cbe041493693eb020e480c24e887b0e4e28247478cb1274e116463883a5278a45d456e861f2612212c5748e4710663ec482d8c61285a10dc09e8a7b10ee2e3c7068fab054246f4a4f90eb27a62f7ca238c1f21c62c1c84b94130cfe49644f98f3f2883323c87194412955511e3669446a92f457c7054d1f9a361294440948f21c648aa68dcf1d074a346a791c13d03ed346e9878d1b1e4645d6437839100a2098c808809324da3c6c78e925d08b245d41519076a2eb45d417c8d1f1ecd3c8e5648d1b14123a3c86f90e115aa2b7457484a51102187c74390e710de0e44028930f1e3a523c9d38459270e438c53d8b071f562b448de8ae5282643a4791930f094a220430f949710de0e440288f1d291e4e9c22c887b26123e244199209094a2204987861f292e523c43d9309106631847c4884b21c62c1c6478f1d1dfa31c4437839100a232c49d3845923c610dc2178435171e496421384a12202178432f93f126560a849538ed329594fc65c7887710f63f745fa839100a20be4a4f8fad27a62bec5ef93f327e2307c3c594d30d564aa2880c4a1094a2204a47887b261220cc7c4884b0c3e21bc1c88051261e3c749d3910126560a846c392a71da23b4c32d94aca20312845c78877094a2204a47887b261220cc6308fdd17ea3c7477e861f10de0e44028930f19624e9c22c82f9293e3eb457d93f327a62f7c9f88c1f0aae15643c9878b29a60d8c1ac910123021aac8f68ed32192382c8cd90651c2a37d2904d2851fd641749be83fd08020ffc24e84a11d564a9c9f28ed106de4c4433f90a1241201e476294a3061247b46b282f89e4721b433f85450a8e3c8c942919b1da212742508d2f10f6220439393091d1a3e2482e8ec5021e04448c34f23894a220430f8f1d291e478c21b94cf1f1a212c43d54cf90ee1eac27494cf0d563c8aa67c5450cfe458492a8dcd205d3c8e6f8902ca95b3d1c6ec87410e7e52b26facdf5295d4f4e3a187470e8a468c37986f51e6d3eb67d693d2a20321ec4258877293e468c3a08f470df64beaa4bc4a5292e220268dc4a51102187c68d854d0a9e1294440948f10f61c9c8808c61094a220443d872709423c7477e8c710a7e21b42548b071e462b2474389f31d22437c8708ad521ce154460f8cb1291e1164984884b1f12323c9c39047255e29ec24e842f171e3eaca678e9715a22bac7e9941324b23f1c99591df1e7a15fc3a18a0717be51727e3d17526c20f0c75a4d1b9e463c7422c8d1b1e3a1294a478f2308b253547e394de9a37449c43b4fad860a3eb27e3c4a5292e2202a6fc90d110221ec76092351ba2438c957933d0d56537a791c4a51102187c7918877274e14fc4368f1d086e3f1c17e83791c6a06042a6854f261e1294440948f292a4c4468d887b0e4e1284880905d07fe4ebc7248119093a488268dd48f030238d478e8f2310ee10dc9d3853f10da0de468d8fc705f638e45838ac913e63a4486f90e115aa05c453d8fab15a22bac7e994131722496474390e721d205f40c28551183e243498784a51962220456e8ae518e2525c57d8efd20624f649f98fd918c22f7c64794aa9e471294440861f094a22049d3853f10da3c8c43d8727291e060471a9495262205f40c28551183e4c3c6588f1d08b24c24425852d27b23e240a890bf2186477c9959361042a082c7f1807929460d6c8f650bf9fb22f7c85f94db1efe08546b283f0a9b75284a6d8a0700a215fc8ef902726561df439f874105f2527c8d886f31d46468aa6dc86d2942323c2508efd18c231c456489f31d22437c8708ad502e229ec7d58ad115d63f4c74390e703022c1ca0990e908b2109c24e835320ba0ff420094cf1a72488c67d8d17283a01e49f994a326323594a5594db171d42fe0c291ed29463dfc03c90bf04123f8a9d7c4031d464ebc7b3510191024404a54d12d20295176911945d29553c8ea4781811c6a525433a8681121a1294440949710f648d498491a51d82212c4148dd1263a37b479e91df0eea3ac43e5857d0af2223427387211e4552ae43d8bf51fba4fc2818c881218621ec8ef92351d8237b481fcdd126394306392887a9ceb04dc7044d3190de3aac706808d1a614d9e9b390829b0f041c0848eab027a420c82d841b23c14a9e43792a71e76096c08481051d5604f4841905b1b0e47827d3c3430675361e20d8d871b0a) (ReplayFast.packedGroup 6 0x406680c88769cef041c0928d5d1cee401a771c8731c9622a47714f15a3a23c548ee5473a8e621eaa9bcffb1c324622a99d533110154d691d932128ed52a64408727295142363ff908caa6744b441a9514aa630dd485f552f9f1211bc9844f9585b23e52904d1f3241154b62258457111554ae1c6836b275154a67c48463204138b61468e2d20fd549ea888fa4aa434eeca90552597d24ed2a91d2ef28a7514c60a552188d6407aa8fc287217139a63f187d30fbe3712a5acd5f296a39a2a2dc87b0a4a1dec425872728b64bea9a7cd0119fa3874437934f025150b643e8e0d1ece50b29a9ce2f02a218e26e2c87122c240ba859d0b31b8a4d4a82fcd711af2417a72dc7c31cb5421e1318051037d542e243950aa17f21b475590bf1c19484e4398453242539e643b8e79210d54768fb8e08a6cb11fc9b2551b90fa4df44708d1eaa33425c84c88731ca2014472c8e3502e621c2718c6cf1c61391e2388e471101390e7218aa321c2496c53e8a7b11ae2a92982c86d10f20dd43da543590f62204425848c9ccb21b443b84ed1cc94d169a288709b8f371c436550baa162202919d23310e541de83b8872a1e71ca48795269a4d221da9c5d4a327153a067409434a99f533c43852e7a5ce21d2a31cda328c53db63de8f6c9c0f381c98254dfa9be21faa6bd4d710e54dbe9b7886ea7b34f64439551785a221fa980d30110ed37966ed8de4a66b114c99a5387a70e21faa4cd49910e9347e68f887ca97752ec43954478e4a511a73ece7d10dd5376a6e8874a8670b1ca194f5d9eba21e2a42d485101d54564409021125a40527fecffd10e93c6678c8880a287450c43851759ca245d2815c80b205549761d7925ca00f401c43752dfa5be21d28c9c2d32325495ea479256a9231964a485495a92a21d285ec1df217942b68568880a01b1ca48065189a312302aa89ccff19f64772a88cd051a024772a87cfe720d934a631a9162a4e3098c938914e9a47348c6949402a8a3514443b4e739ce6304c60a8fdd17c24472a0cd41910f13eb67d68880aa1b38747fd51fb905a47eaa85c48b24d624bc80f550990f20a3c7a6550787f623441fb5505895221d2a81c2d1274550f61a38f02a1131c348444dcf9b9e50f2a80c6071f0d53fe1b9836b26753db686187c71eda4ea2a16c28d285953f686d90a0a9f7088c8585477874a38347b3828d28ed462660692e323113d164f9886d140e21bc7a2922315462a948e88e8d285153e60b88870a9ef185441a9020a4d321e414492691aea4c7aa7ac879051e44f2a79c0e701bd53c643e80811ece4172a0cc283214d3af60258ebca5974b2ca0c81191ecd53be43885b9244953b6437839100a249b2a75c87302e238249c5804d031e3ccaa74c87d074a461c76f54e79c120ed46924dc790f20dd403d8d7d249641ec69d9242a24b040c8924fb7a68641d41fb4d7d90f20dd403d90a6a6cb020c0fd4d2584fe4d0273cc8ff20514d1689f8e0d268a3af2937c87908fa0d1c93753f18b7638bc9f894e383924a1a924c1c5249153262208fcea9c30e44a7052339e96392c02592329a27392c6898e589ffb3ff448a8ffe9c4b534493ec8d320a53586987854906d14e8e1ba93a29a5734ac4404ed7a012042c2c84e45a45a11fc72250599102215c3998d2ba61224bc91a4d27a25a2202927ce09249e013c0df53979d464e5c0419402a76b301487d92f52206431c6eb8fe91e1e321c63b92b525fa4c9e74e8c189aff3e2423a9020a3e320248f84eafa1663abc84d8e55241e429a9cfce5104be21d430f92d0a6d34da41f8547b8892113c9334de39f3a07dc6a88d47247d4b5e3c087851119476ea3e91db222d435686a912126aa469e7ee8be09fa73f4c7064efb90fa38341458ec49c77100471d5435a86a4fcaa5ece0d1ece52f2952d2a51e3d476660a92eea5030a24177536f84c64d727cecd431a9648faa0dcf4f10d9428e4398e0d227e351c9434d8d90e644fc7068147250d536e0a88263043d42fe040924aa28705c48a153d9838205147255031906a44b44124d779a6e35da910d1f3208d4ebe43a86730d1a4262794c87302e2116479454df88a64862a2ec2511eb234e409c8f549cb71b3498d4ff190e611640288ff0a333466438c8e5aa56321e4958907ca987437c4398a911532530a7e3cad115d646f2746c1cf10e541264388439027e44fc0b89048a28710e48a14d2f851e0cea6b2cf671c8338347ac8e40a9173644a454d579ed6355a6fac72710f5432655191dd035a49b29b1d36325cd50d674890df1532503c5698fbd286a50728c0c3b7076a45aa6c3c47b236d52b6643920b9e1e482a953c4ab094a3e329f8c4e9100a17ea6b6c8731c9635b489f51018d1e4692904c87f08a60ecc7f553018e1a4c02a13c86f0126509a824d04910e152ae1ca838d26754e2e704913127153cfe4378a0924064342a20c87d074a3d9c8db53d388a63b22a4fc54d22c542e67f790b8a60b19448955479971e51e2905d48f241541561859054a41f0df490751dd95462a9443991dd260945d6769858120213eb630f901e9da3187c7684f9990de014493c83911cbd49260eb8f869e5307140258f4a9f570c6c9ab4e279cfe389a865c86f1ece461c023825b021e397a9edc72710f54cfe436808504a24cfa867c9f310da21bc504920321b9))) (q (q (ReplayFast.packedGroup 6 0x1cc48ca558dab1a21ca6fdc1dd1bf554869bb9520a96b35a4a5a5335a66a21fa686cd0d1102129443f54c3960e3a4486f90e12986571472e9413291a572a90fc6cd243d343668695db160e46f443f82c710e6523ca058f452bb6523cae0940b1a1a2c1c8de861510fe2a4472188732af62e4490193e727aa576ca47940b1a1a46f430a887f10e6526471a85e12a7e526471a861510e614fc8b1858122ee4e9c25290b710fa10dcaa0553f93e63a44a9f933d094a42dc43e84372a814f565048e8f2986571472e94132b964f544f984e9273a499489c85451a5245da7a2c86f140e3a3ca9f930f0a7e3d1453d95d3242a21e49ce9302a4cb151c94751398cf21854163845322aa44e480e92650c6e411c985903102fa572289cd161250a42dc89c4f7d9efa28227a2ca911c8621bc503853f1d1e3d14a6195d49a1b523c8de95db26522c1c30a8a911c86502cae086791a1a36fc43d87270e6a4e9c8b08a09203a3a3ca6195c51cba504cae58633291a53d44f9887d0a8e170c8224d0da81634349478ee510f5576e254887ea37b21fc2548874aa8b21c433c9544aa7f2a4472194c32b8a2c1ca9f95d0a91b2a44439886f1412480c9ea55c1960e2a447218add2b82523472e94c323793d164f98e911e89502e5488e431d2657145838e5d2826502cae555d99dca21ea966c7372599575e92e95ccaaff439cabf55d5ab965714ae855d3a6ee537aae8d4131cb955feabf8e5ca37b46f4a0955c9ab9a21f2abdd57b1522390aabdce852af65724254887eaaf72b548738e972af62c1aae7ce8f21bd573643c8ea529e9572e56b8ad3278d57265648b071d2e5714a61948f2919571e56e8fdf2ae957167428ad721cd570e7729234a37b2b5c57491bcab832b7474290e521ce3f7c5648ad4a06b40d443855bf874a43ba9c3d161270e21c2a7ccd1b29f156f6393887aa83721d4059930f283543368669480a8f351e443b55bb974a2eb46fe55b9863a3dbaadbc4a9291e4b42819d03310e1509e4378391284d56d68618f3a9c4b21cc7288e2f1c494a9672f90c3254956ce0d794eca84f21bc02894269faf48a4a178fd71f5156c66aa8f54a70b21dc8f18439270a3bd2996d11f265935ce6b99082ab5f394412e9162a35721cc0eb91aaa4fb21cc22d81512b26098c028927ca35721cc13191aaab5b2204393884b1e31396e2a888571cb556ae7c38ed523c6420a827c8710512110482755a98a5a1f0481255a7887205c47f5545397c2447ca2955a5874a0b5c1409340ab472204ad0c8750a7e48aaacfce351d85567663f8c810ff2104c78a88712b3747344394dfd9bfa5032aa0c4532a815666439933b02e24a1a88cd32911014f8ea0693e3279a4462acbd1172b2b544c9ba93f6a9eb21e41bf94f4ab2721cc028845b24e547e643c872723f1564644087371a55465631291949a1f14b48484f4d90f201f47a65035a06a40daa44d07b20fa483c8b490849c0f381ca448ee09a333464687923eab1f014477f558d82e234146808cfd08a63632976c8750a924bb2ac5c2511eed56260428f70a1fb21c46c98d8f100a13846e252cf943e287491492cf21f94eb643e828f086e0e949b38ec51d464eb2ac3c8810e4e4c2a72cd27d1cb156161458e0ca95b4ad4a565583820a00cc06f54879096521aac0c4a910e944d63149134a6d7040c9b54fdb90ee00e42208379058e3f6aabfcfc7282555267708e789dc73b8c439512ba6ee4c542328f18aa1b54348c45559aab2302a839c43710fd43be15084012a0d50560e08139282943b687690ef279a2ec2ab9c6470b8255cc83950d79d22435a798c52d0f8e1642703c70b0e12381c798912aa7d34fa443b51e590fe110482353e99d724fa48f2527390e605449395301a6021c342729548aafb2a64a0754a188fe5282960c87705964b02a8fc8792a3e44f2935c83524d54f4698a932908ce4f4276bc86d1dae42827b0ce551ec155ee254887eaaf312ac2548ffeaaef38a4770557595d22bfaab9c7f10fea2232ab8d42f27ed508e5d28fd1284555be8b0932e9e2b4dd478a4f45a1ae3d12ab6c68510a63c2aa0eca9110e621c453e941caacb3e0cab2556b8c3e4082ab4cf8927ae429a771c14503823b8aab3c1891c95559633d93c0aa9b553443855638d1e14b46ec55619d4a50626fdc14b1bf5422e13f908aaabf07242ff8870aabb29ec0c98a7caab7170c2fd5001a00221baaacd2d7181950768e6941ca783144c9e0555790e2458440285c324494ede4378047276d555691491d127ea4772aa9c1d1111555467c4846f2a29553e43c8479068e41faa92ccb12a493af643981c51d794a5e30f9296a9df21c42f094eeaa9b13a48175081826e42029e5d2fd25de38dc9e54fc19f8210242079266aa5b3e248db4de184c6054491f4ddd9bba3784316554ba996552ca65822d2a59552ea96822f1c193d7e0c08f5f10e955264908fe4aa8f46647f255458b863712aa1c14907f1502ea46940aa74f4e9c43a5541874a3faa756cead03c221d49dd887b10964dfaa56cc77220a52b2a9fca911c86530c56b93c715a648aca055035922640d2756c87310ee07740ef8ead10ea154442b937729be48ac4384ea9a6ee3aa2a9ec873030a0134a6b553b94fa29ec0c8819720ad54e622483fd2a0d401e43787c71cf947a60bb82cb23d1) (ReplayFast.packedGroup 6 0x13a4425958717c221e4348868d18c258a4437925709421274afe8c1f19623f445fa8aa3225e48fc79994011c5e051c0c292c71d4a4c6478b8e071b2e3734a7790a91b6a1ffc405961f1cd643d427c92f5222a440c305920b0c8e321c31e8c7722ea4ad41c892fd174a305cb1294609c0f5164ae78a99227250049638d5f2b8e504c56e887d074a2204425958717c221e463085450a8e21bcafe8c1f196246a4772925526123e1470b86bd105620c4a5192a51c0e4ac477e942f020a043c08889f1230e434ca408fc317362e3c9da52b1a72a01dc95853b5ab964ed269ad55110fe39447b5887b291e58ecb0e84a90cf6425c2a3854510e2491c27488811096561c43c95db10fa58a4437925709421274761953d084e3a9469a8de0aaa321fcb1d888110f65874a4784a90cf6425c2a385452bb621f443883a508a613a4425958710f21a44346962924ae12747288f6b2a2a57c4aa895c329de3afc2dc91f30ffe38bc2e38631215236d473f923f039e074c0eb87b9272a4f1470d83f71c1e4cacb1a4de182a2114c43e886f1ca23dac6f08dcd215211fcb1e4de190de378443e83a51d86151c4408ee524aa385c7dd94a3071a024c78f90b51aba586ca748f9d272958f643e83a5297646ac9ca4d3590de02449368f1f06a234d2b1dc4a510fd53fe041926f29fd34d669d8d34ac734e2c437563797c25152b1ac77f1db958ce8b4828f1cf158c6a06944aac5f19ec42988311e153f963d387091fc957f62a495fc9bf321e43938df8abfb215cafe5625a73651b45c79625258d58b695c8d30ac574c3c1229096ac5312a4a4a4fd3a94a3f4ab13c2c3228d5896aaa94f513e1587eb0f8ffa9f7f51b47df562398160d246065227a3a23ea2af5cb992bd55556a0095551d29587643d887f2c3a523c913937711ea588ca7b5227a91e587443f887710f6489c252887ea44f220441a95150faa1f4c92a84531f920b1c8f29047109621c48f890170b861cdc913562390962202aa9cc0b181a54341a483412aa53d7e42b8f5eac435004825522790e24584913561f8bfa5562b0ec87f10ee21ec43e8437291e5874215842902fa06149ce961f06e20a3c7529621110220e43939308ac4311fc6bb561fa73a220443c88390e4e4c22b0ec87f10ee21f421b9540ac373e2498456199412160c50350cb90de3d9c08890caac2f0b4443f55ebab9657aa69acd351e053e8643f930729bd36d66da887122c23e82b0ac8710b86578a852c6cb21494af6220837125795326a6488769f2f3e5c28887630eb157f639995fca9f321cca7c9592aa4f3a6c88b8b9110ee446ca938fb29a5f11fc69750738fa621f443f90732bea5502b09c87d1ece5782aded5bd104958469818c649f7f51547df93e0a56f300c95b920aac1f3d0c9c954ad980643dc60b92f525fa52b2977cac92b914cb699692eeab7f1144adf560d9fba2fdc5ff560ba6fa4e526fccdf910f1582691491dcac0f571c5648fc6a91b2e64a465605a52e4ee2b01c251027e10e4b00c17125894ac669d92b0aba7574c43c55ff90f61f1c8ef5565aaca21b2afec7a1243d57ee5cd8fb8abf31a44a08532da65a514aafbc3f311e60fda6d9c86f0f8215443478db2a86f3554a1b51b588b601441c891b4a68338247529340a14b1ab485255f5830e21ca8a6c87102e211048a655f398fe1fdc64052db91023b946954f8f9f1e4b6aaf8c8810e6a48d2af7d4832bd24f72af6c53f22ae21caa7fc879267653fc19f907aa76b3ee4a2693e117d231c49da55eba8aa4f84af4d3cd1759579e437839125293c86437809300a23aac0578f20abcb127444554b98c7e5344a5c55e390e22014aa652739c6a49ca700c86d06ea3802af0c87d074a4172aefc9f315ca3a4456855dd895221fa748ce9127be2a4486b533990f614b499c4dbf83e607d48364e599cb221ca83aca9128b14d0e9a1907507e53d06437906d01be14fc2cd8f40aa03139ca8055d5a22e47749ff55c9a0964e4c9f990319e8655ea981d2ef2a6e304aae9c375227934a64378a07245e434289cd40f23aa3a3a8bbd3ff23aa3a6a767c16d1d9d3ff623f9348a40f0ed41519206a12721ec2919092a7ab21c440293d4a5c354649709098a01340246d68ffca67321ec3e39338aa7f435c9ff53d589c25512abdcadd27fd3d1643a85511e0946f65729492abb71854252948f2a653a3e74793df15225162abfca7b28b13e467c88878a2e33a54a00959bab3629ea7c8c6b310823e448b84e879d0e55faae8ce992912439cae395d09f6b573c7da53e197924f82a25cbc928954f765e493dca1db2f1ca255319a63243b2ae5d3191765496692c90eca91b49645d94e9f95fa3a7a9f9cafd27e557165758afe9c87390c56a4d5f9c862b5a742ce431d0943868708ad4a913438456b4e99a1c23a12911d2231d313a6e9118e9a9d2b488c5694e919d223a5286fce9121bd3a3e7478e94a68b4d1443953ad85824eb2958d2b1291139de6ac8e769ec7061c7b1541b8186506a687d0c31a1d38b67168878a917188ca4550f38d9a43ca932d26510e94e1621b9384ab5356a443d55a7ab4e21fa6b3cd671abe0fac830558fab1e21caaa0d54110fd37866f08872a9ef53dc4405569906655a2840c1dd21014496892886ca56720fc95955b9817e56e27a0cf4110dd4e3e9c78880a32b)) (q (ReplayFast.packedGroup 6 0x63c0c680deaa8b551443d84a5095621c433c85c321fa4212aa2c87b094a220430a84ab106a54543e987d526ee12a4473887729be21c4aa2933d24555516aa288e710f612944408615095620d4a8a937710ee537c438901510de4f9c6c98263016621e404285c30cf20dd40a884530fa61f5425491e31a924a140be92e71fb23a947db90bd294650646df81f31fce4d648508f732152039ca5d5545894a2204473887b0c2a12ac41a951526ee21dca6f87d30952564443886152bb655146d3928ea02b364c4378263016621e42528881010a0dd443d8615095620d4a8a815108a64ddc1b1835f202a49ac7db8fed24ea408aa85c73310ae542a686c17d1d494f563e38704a76b05c42298feb087e10cc25094692769529e98a94a72a0d4056440887b0e664052801ce2f29c5364e43d860f0956129447384a9110241648429591287a212c6c88d9329ee114c9bb9003094a12ac43d8881109653dc9bb943d10f20dd42298be11a564ca48428d9318e2416460f84a92b2232c4473860f240602cc9d1836917ea430c9ea93771b26323c583860f1fbe21ec68694df10e229ec33c85c3274e4a3c93285e324b628246d389f3203a53047478e95248240bc7348691291257148de92c71c06200c3ec8c5f2ab23204a5653d590ee4f547e891cd02e24e247f592212c6a473443d84a5210a416460f8c8f09522c1ca1e8cb10c1e36ac2798dad251e2a44abc8a7d2c76434ab1ad63524ca3f32b1ad6351c3619242928d5d0c7a011c6c68e2f010a3edab1aca7d18be21dc3678fd11b264f545f0932918e2323c41a884b160e183cb1a91690fb6320495b870b0e123e6c75c86df22024acc54890d30a8e4b54afc92d7263d4ade43b8fd1174a2e3c5838fdf15ba29f492d8e9921ca3a5c8788f170e0a1d747498c0d291243d4ae392b6ac6b21dc367963528e2191c3078de50fea1fc46ed86910d1a18f43b28edb0e0a521477088110cfa3c2c889915128c5400e437852d0d1e50ec8808ec10a9e400ca1593a72c3218fc73790091fd636bc6d488710cfa172c3dd87cb23c6537c8888877260a551a96bd2d71c4d58d643b86cf1d8e3ae4b1a543d9102212cac34fcd810a066c0cc8fcca48b3b4c922528185f64a026f0cde108124682a29cb9928462fa2b19cd371ecd3a162a8868f22c5434e4f990df1532503ca4495c721ae50048de8be115ba2b947ef8a0921a650fc6af8ba51d0a439487490f11e2e21e4b19945313e651f4a1e52eba5d657cc7118f34a9b301440c282d529b14c9ea3e8db4a8a72fa4a298c05264e43ec9e54d49a3e2411a93ad2751a92383278fd12f2a19549e8e895269f77523ca8a5431857e50c2b1ec4f10b2a3cc28decadd1fbe46f2960c877051e4b02b1ac4db2051489621b91e30872489443b520b894a32c4647920a9cff45a482d4ebf9e6a04649484de1a342103c8b253b5894205c422990231fd610fc7e052b7a5ea504c88192b728af2e3c43b8ba51fa2515aa40c9f31e7d4ac6437920314123cfc8bb54619732508ab12cf6b1d8544563488ee09cd710dcaa05565a0263a02afcc8552bf14db68e8937526d9367e436853f1b3e5592af4d0ed2bd2512aa98cd031a0233ec43680b32a6156ee50f85a51439547697595f3111952b698c8d5f1e2e52b2833c2c320cd357e5d2946d1abd419e01c8445050a419a8b3d33b22cd46ce8d9951cac6727cc74890d728024b1c4368add10de2824901963328fa56eab0fd1171b69501e8b494069b6b2e6c5d68dfc9f1751fc7c554c18ce65302703caf30caa2bc27c7cd051a063e3a897cd991b364dc2ae0cda11b464dc285bccfb19fa3e3a801c68f267a400a80ac87f110220d430a88571f92405485b87d5255134d644087372a65357ea2a947f2bd556b689695aca10b220430a95912a65423643f8453074a569ab19cb99267e2e3a9b6d36d23b93d4e8b59070aab719e4402955a9abb183c29286492971579693392a4a87b4cfca3c4d6790721c9c3ac5619894a5864b0e53c58456410a7c2d04b2c1d5856afa81712c293bae9f18be8a2732a6489c55659b425592b0cc61511015876a4784a921314b3e967940cac77183cb1d5629894a2202a13c86f1fe6509c704563b90f658ec440887f11ce58a432f8dad2c3a4b34aed933510f95546adc90b8ac3b21fc43d963b110258a4afa884b1b5a197cb0e948f11ce12a44388ff91dca407c80b882b10621a3434892cd1dc245848d484531d9241cc6f58e78ac5321eca47887f11ce12a4b1d88810cf6425c2a385452bb621f499a86910d1a58ec440887b2c3a523c43f84a90cf6425c2a385452bb621f4b1488e71ca23dac43884e92aa25864775888110f6523c254867b212e151c2a295db10fa21c41d2924708a613a4425958710f2495c24e8185084e06ac7528f851b9a42a40e781d903a6075c9e292ab07ee11fc213887d074a21e443784a1272a359c93694a306a20e3403b943d2bc93e162a3854509d22204425958710f221f433d91a91dca49549848f850d7a37ac4158831254a3b8499b8d5d278a3d4c7e19633211a4212775d3d32a8253bc7c3962f086e46a477286091fca3baab0cc87b2c3a523c43f84a9160e2a44b0c95cf153244e46af8d352b8e504cae0963b110219ec84b9551191e151c2a295db10fa21c477e8e511ed6491c6388a7b28b2) (ReplayFast.packedGroup 6 0x52ee88194ba9ee7431c7b95163a792375a6bcc87f2336441443d86151af2215c8b1901510fa21bc3999309105621e4a9786cd016619e40c2817d2bea10ac2138f63298239443489577220a405443e919b074a21bc43c878b06be128424e92311f86468c8b48d7d26824d9c7628eab28493f0e437887d051e3f0c76290cb2849458e882919b10f618546bc8be11412573c43792032bfa27cc7da94892b8e2c1ca098a911e7e45c49638d5f174a3f4442b94c321e23c5c39993091056405443e8add10fe38a46308fc9243e458c3cc86911ca6508e548886f240628245f08c711dfa39ac8468b8f14f62e64a3e942328f22fa488f90fd17ea43e488e90ff28d6482e88193b3190e482a94ed10510f6466c3998879202a21f442b952f10962a8ca89936d23ba3d9c6ae929d1ad606c41fb4d79894a21faa6ccff510f221f495c8e0929b247dc7f38e0d051a4a746bc8343067a416c8f08ed503a640d2a34d4691e6d58b60be8d031a0233ec437962d2945475e7ce8d05272955f68ea957caaa7554c70c91d6a3df0b3c8f74f9d90fa3d9c7068d451f3a109c76f4fb59d1e47547da519ba77221faa34c87901020d2c78151fda2c247f29acd3b326b13c6e2a292cca7cb302c606834106924f929b7d1971b4d46368c68fe8a55f3bf495a53d198ca4f42882c87f10f6441443c948f094a50f2686c1811c6a52529dacba521e251fc92c5105a02a21f484688710cf221fc43d860f2bba4414a4794950bc2178c9da8ee51a19441680a887d220a4c3443f8453074a21bc059839100a2540c250831d093a528caa0842f255e579c877936f1e3651a4a5e52af90fe405443e908d10e2441468d8be12bba2c1c53d925b14123a3ca4490e7074a4c344379503063a528c9578b8f1d2e571ca0992591e2e523c3078a9128b21294440831f10f64c24415883110962fd40288efd08a631c460f8c6123361f143dc8e5328024b1caf590f925ea440c9058c8727664bf4315919729721d84606519b90f621fc80a887d220a4c344379503063a528c028845301661294440884b1aba423443895dd291e183caa091f1085e0e94957887717ea0c7c2509203072229ec77e8c71183e31848cd92e11c3233fc08294431e7639447698dd91bed4b8668d8be1160e496c5048e8f2912439c5c78e972b8e504c92c8f17291e183c548945910f621bc02884531096357424e92e1028e462487a92f52206482c64393b325fa465caf592c728022a8cad9936ca5c3178468d8be1160e496c747948921ce2e3c74b95c72826496478b8a9128b221ec028884b1aba47c433c92e1250e475c87a92f52206482c64393b325fa465caf592c728023a54552937523a227cc2f38f0124a937de6fb8e0ea33721ec43780511096357443886791da240748cd80e522ea563c8e38df72a02383a882d105291e21fc43d84a52879441643f84a910fe405443e93b510f644148468871291e3e1443b915f293217847728d0ca3af302c606918906920d048eb4d0d8f8e3434ae8c6bd23bd3e16846887110fe39ac2548e352931441643f901510fa441443783752a7a4974752951ea6672e3c43b8fc715a2504ca2b90f921ca4bd45f491032846431c5cc8dd726663e12882d48f10fe183c1ba901510fa42344388453074a21ec882884b2ba21f1c880868f0a5a58148bf84a911ce1294a1d94991a1a178494286bd0e6a57c46f590731cde47c480b87731be236ec2e591111c0a37fc39f87b49a1b19e4782854d274d57465f0948f174a21fc80a887d211a29ec92d8efd18e2323c60f8c6110f621bc5048e8f2912571c25484a5160e5744a098a9128b22fd46868877171e515c7e892592736520c87290f917d24bd4a1191031732431c9638dd728024cce7f495132a223c3c8c493329a1b21fca7a8e6b27ce3432a29c877171e514a872d0f917fe4bd48728da7a2064bf4a5dd0c727663dce6eb9359990e4f22882d3b910fd4f267878fe8a1b3436460a93c8a7bf2a649ef5123a2463212741ce83220936fe7418c78a56b4ad488253d1a56a31e287ecc05183143e660190f8a1cb300c60c4e999d324392873ce9921cd431e65890c69e4f32c47934fe999623fa2a45c85711014b869708874a57b0b1495e55c3ab862202aa2d54510e5530630794c0abf357e443a4e6b9cd621fa7f2cfe510ed4c069808876aaab3a3caaa5501aa0221c28dac2bf2369365e6cb948a9f7b3a547de56278632589a9dac4a511013b3e7678874a4473a549115081875642027dfcfbf1abd3a567488e94a94f529c1fc55dba6da3a02a8fd0bd2a3d4f160e1824f04b204649e2563d8d1e14fcb1e540f90de041402392a49fa7116c7e9523190de02cc43c810301023cec6999230a02b405443f4fb59f6a503a6c9cf1721ed55160b5814d250d518643b8b8f28c1405643d84a5110212ac80a884b2b0d405625584a510f6564443d84a51102185425588352a2a405443c95451b261f543e9933d2bb613cc8034d9390f612944408615095620d4a8a845326ee1f543e9933d1f923fac1ba8d9302a2239c0598263276a185487e94d7010203cc6b6950b27a20da280ac87b094a220430a84ab106a54543ea87d32a8a4cf4254922b10e1551643d84a51102185425588352a2a4ddcaa2887906ea21bc0598d93276a114c0b88feb04c6054404290fd9c96))))) (q (q (q (ReplayFast.packedGroup 6 0x4342859d58110fd3c2643687ab23c64e147848f870d5e42ca88ac68d222953c69119452a7eb381c9fa542f95ba3ea282ac1d520a9387e43f8e41a94639aaa02cfbf28093a366828e8d1c81494e43e84372c25399643f8051248e3fca77ccef91cc952de437805108b653b4a5b9252a4472b2453d8e9115a221c49118e89272648ec56495c9272657068dc936c9e3f42dc78f4dfda81a37f47c795c11e2a43727d4cac914123a3c5688ae510de27c47d4939327e6387c71c942f1d35412e564904b20613ea67478ad113e221b4572939327e6381c7d450799d4a34ba82fc87920be21f2a18c3912861417e82f828d20f14a2694488769d63438487355bb90fa0e9421b92292b7650bcac2961322d23ac2826cd1d209950165cc9197175a4bf4a06940529e139568b48e550e9241f2ad5d5ab20653ac643c8e1d2a363ac488454f1a1ee4bc497a94f09a5327c4694886ca3b72b244f890d727fe476c4365031a92640c474f55ad906656b2939d48f1b4d55c66da8be89e7345a479c55bda25a56f2a78cc6529e1561643e8437245250bcac29612a6cb08949b24d9da85e43328edd1db1b3a55c28e5c87d08fe10dc8e554bb90fa0e9423f90d721a229ec914942f0872582a80cc8770d66201480c4fc5943e28747e28115022e465c97e94baa4e3319c6df4fc5a85e56eca8654f19b7e3dce7418f729f172e947c58fb29dd331c48834d999b42366443d884b1dca14946e489231dd13ea67d48e9aa6cf318443e8c711dfa4d9a7a6c879063a3d32714d5c927264344a178e38aae32b2488b957121994d9e5f090e49ec722044258f62a70322044259380a97731c479a94ba9ec71c9c80b53c998ea375c64493c8a71f22044258ee5271d4416a369104a6b343dca0692f526b14dbe6af936ea6b3440c5f490c7289e4d62897cbf510f654448e88fa52a6e44ba872cba517ea439443d518d90de282490192229ed33fec70c8c0b25c60ca47b4512fa8aa4dba872cb991abe2eb487c90e525ea2fa4881940d218e42dc8978dd72a1a46329b7d0f526dd4d666eb92fd26b1458e8639162aa5f2a8c55292e923ba074caea52779ca252c2724d21b1c9249daabed57d1d213d16aea8e0cac134ffcb049176a7ab13c49ea52f3a1da4bccaf45105a90657bc979cfd125e5575619e8343111558466388c87191231fc64091cf18ea1054b0851d997c221e497891d918163034971911d068a5754a3c536fa5ea4dba80ad015220a21ec7a284a510fd3d1644088572879466e44088432b0d35e6728825f2039405680a887d1af20e9443f4d799af221c443f8171202a21f421c84531fd535e68828d792336215c33c8f45095221fa6bcc87f202a21f46bc8877220a466c30a86792a5e39447b18e6aaa5f405443e8d7910ee21fc1d2843708a63fac43f886f202a21f443c8d7910ee0a3c882887b233618541d284370e66215ca97906108024d9c755884b27ce19e40be95f52c56129480b8e29008e53c47e24e2986be397a6bcc86f1af2014443f8459220a405443e887b233618541d2873310ae19e4714927102a249ccb1595190302127c25190871fa64a540e890b521860e3c7699187294d546643f9105202a21f443d919b0c2a0e946bc84591c520544437805110ae19e493892732c561ccc43c95192bce405443e867910de441430a83a508b20144939885724e258ac9ae90ef02a24a0c95095190aae47bca518f2119fa3e72af3d35d08b221bcaf383911fd612743c78f67085e49127e9d35d21de21bc0288fd31ece383498a84852a0e073499595e4a3df054470b82a31c16541c2dc8f67235640ca714d5dd1c520d8c8824e29a20a466c43d884b10fe35e422c901510fa18541d28e2910de1ccc42b867910f247bc252937f1aba33ec6808d03020658b489392b91ca249e49e1901d0aae17848b08f491bda37aca3490c30f7e1e2479d91a31da6466295cc86f00a2441443d873310ae19e492392b91f3234c495285571fea38246f693d323f93576882919b10f61854425887f202a21bc6bc805108b219e46ae887f220a21ec8cd873310f2405443e88572a5e35e430a83a523de21bc02884590cf205f4afa8fc9084e3d8c95c8e5123ae46ec1c88ed09abb357477f884b094a4dfc42b886f24f2155c728901d22c237ac2f08f490e6621e443e952f275a534c082886f074a212c728885724f24f0c7898557203a17847a484a526fe45846f5887906ea569aa69c879275a21bc028845905a20e443c594d323460a84a0b8eb89dff441443d919b0c2a212c43f84a526fe405443e8879074a35e48f7885725421ccca97886f00a2116433c92471dfe4ae4a168d111d7a503c0eb8f991bda155c8b08d7d1c1546668cc863ea8d321e41ba9468ac5b44147b18e512c59569e22c82d12b4e1e2c9e991a32a3e3ae26bec5b9206550b602884591a8a3bfc923887d10f247bc7e98e0d23ae50b46c4828d23c635f4a6c551f9baa3f9c90d5245894205442299023294e12149224d799af20d8c8824d79a02a21f46bc887f10de21e41ba953d2a3d35e66bc8363220935e643f84a91af221fc8cd910510f6114c80a887d17c22824ae7886f240657f44f98fb52912571c583941315223cfc8b892c71abe2e947e894c321e23c5c56e83a518c20d7c918929d284555de5fa90e49b4f43dca2790ff1b4d) (q (ReplayFast.packedGroup 6 0x28244378ac913e221b471495c927ea4e4a9cec1c50096418aae0d23b2b81531ea639254ab2f2b2453d8add1d3621c4acb90dc9bef37dc9ce88809bef21cc43e8df7211a21c26fbcdf72b0221b4a4795a09bef12a443f5581ab0221f48468872ab0321ec43e9581074a21faac0c87f10e621b443e8f2f2b0221c46fe8e6b02fa06149ce8c8f13e2437c56490e114f63a447e38b07282637dc5c892891a362e949cd82c7086e114c942948f1fba1c9c77e8eb121d6496433f8a0910de318430f884b1ec64bb480e962b1522391c638882f1052307c346869121ae546c8b78da12b0a520c5cc8bad259e4bcc9398be917d62f7c88d93b921ba516c86191d126ea45e2944c86d10e63cbc4388df710fe21e41b8887d051e11fc437843708a60e94a3382c7250a523c9448d77026e4e7c18c8ea51fe601349364dfd895221fa967ca7b10e2282443792cf1bf9532e85b94cb25b95606ac0887e9bef21f46fb908d10e5574643d87c70e6a57426fbc86d10e2523c6fb887f09525682a33c87d074a498a6fbc87f10e63cbc6fb887d058e4cd26fbc87f10da21cc797886f1bee523c43e94671e9a21ec7ee872717ea27c486f8ac921c229ec7488fc7074a12a458394131d0e21c468d93b5174a0b1c21b8453250a3bf460f867f09d228247e88c61191e4e74735818502fa128424e8e1f18e256ec86f8ac921c229ec7488fc710fa0e942548b0728263bf460f8c6108fe0a3c752952b2396546cad581d32b0a2a8c911946d290643d497a9103218e375c7f48f0f190e4ecc97e919721da36d454890dcab772f7cadd8f1724464dba70fc87d074a0b1c21b8453250a12a433f931725bd3d36438887d074a0b1c21b8453250a4e7c254867f09d221e423f828f06e2498c83095ab1e9a39ac70f91eb0942127418c9147261e34dca0c83ed2a56494c92f81f12396075c99b9042a05718a439b901ea8cf21b4afe887aa7730dc475283689b4327c46d0526da4da0d6c69b4df7ab0221fa797cf2f1102129443f4f2f9e5e21cc846887c9b33212c7728d991bed3cbe43f8f2f10da12a49dc853f10e219fca478f04a77321d4254887ea167514cabb4f2f90fe3cbc25288809e5f21cc43e908d1e5e21ea6d0d22324523682797cc8f10e621f4a478f2f2a820604afa84a521664ee443988711a36519c5ef89f121be2b248708a7b1d223f1c583941328ae3cbc43688772bfa307c7ee87271fa22e945c78eb121d643c478b902b0cfe2824437887d1dfa318430f923525be4b44a67869118e21ffc7a894f124e53cbe85993b910e221f443688770f5619fc2748f2f23c63b348b08f090e4e533c25292349ea3287c50e8727021a044c2d38f512c2639344148f38a8cf21eca47886d216621dcafe8c1f27723f743938c8f1fa221cc4388d1b174a2e3c4f890df15923ac48708a7b1d223f1c87590f1205619fc504886f10fa3bf4630861f1096519c393886d10e219fc43b87ab23c64e143a38749253e533c9c15467a57e55040c095f522ae2c1c968939f2c56504c54886910d1a4e6ca4184a51f5a4c24a6788290e9631c43ff9467111a427491185a128c24bcc9398beb223643348358ea721914ee69dc887321ca423443e50e5a1ca21ea6d0cac913e229ec7488ad110e257246d09226a1cb42cc436887710de21e4254948f10fa12946478be113e229ec58395fd183e282477e8c61152252ec87289f1141221bc43c90b3291e12a44368a9129763ea421392bf10e657d49cf8185210212946478be1171e437c5648eb121c229ec7488fc721d62c1ca0992591e2e21dcafe8c1f15a221f477e8c6107224c3486495512b922b745cc95eb23b651346389524a1cb31c487251ebabea21c433f92de9b4336849b64fa9a166523c254886d10de21e443b95fd1f5221f42528c8f160e307c53d8be114123bf463089f1152252ec63890e49f5321cc229887710e2239c764887d074a3fac840849d09421294859948f191e2f845c789f121be2b2475890e114f63a447e390eb09522c1ca0992591e2e21b4afe8c1f09d221e423f8a0910de3bf4630930d2b262b747d48a91173257aca5d91eb063a3e642a28ed11f0e4e143658c710aba40a475b9577143e1c1c5f4917725753e66437839100a221c493c8f9929da40449238d111cce4e2c77c8098a3d721bc436887109d219fc2298ec9072221f421795fd08fe0e941b491eb270a45a47688d1f0a8a427a768cf871bd657c27c3c86f072221c433f845310fa0e949c38dc5273e3e1c7688ed51a2252da84fc86d09d221bc93c8f99213e426ca768e55022604547a25081a166523c254886d10e219fc98b90812bea4b7a840d0b3291e12a4438886d262e21cc437927906ae0d8445d849d094212946478be113e229ec58388772bfa307c33f84e910fa21e423f8453074a3bf46308feb085e42049868e64a1032e945fa90811fe656941438d1f1a6e3abc70693b71c7e31c48725081960e21b485988772bfa307c53d8be1171e27c486f8ac91d6243847488fc721d6504c92c8f1710f221bc43e8efd10ee3f444398c61029a42049438add2aa63ea4a025227959227c453d8e9115a221c44369223244e5722872c9f121be2b247588b8f1d2e43847488fc72826496478b8bf521ca4ccca1750338b2a42262789088a0fb0604afa94dca5774aeca2853f5a7ea) (ReplayFast.packedGroup 6 0x532c1219324a2c722048b1901ea64b21d4254887ea7eb447c6be54cba99621fa6bed2fd1afa38dc77e93f49ee72f8488f8f72a7eb317c6df4f2f910257f443d54cb90da532c79793f5110221dcafe887a9e5f21cc7979325211a21f2797c9f121be21cc548957d2912439c9928f2f299621ec9f688771f463f445d293f511021854630887d183e2e3c436887114f6435ca4784a911ce50f4583943b10f22f8474b8a0921e255546478f17278e504ca2b95c925ea4b346388efd220655dc8638be91bae51847f492c71e1e54f464393b325fa4e1c70b9550a70f21cc22983a50a8a239c254948f10e221ec9c39255298256dca7786910ffe202caac8bf5232d4b36440861524ca21ec43b92cd22ae57e49d78ff91e9e46a49c78ee51bd64c249e98831105655229f6d4cb264a3cbc43695c38cf621bc29f868f2c313e8e992887d222a523c43b93f529964c94797886d0cf63e8c9858be113e2437c4398a912afa52248738b8f05a221e42548b071d2e21f4a138a0910e229ec86b9555278e504c92c8f1709d2220443d884b0c2a318460f926509421274a0893170a8a31c477e940315ba4b1c5cc95eb2b924bd4647957717d25144a768e51273e45ec71a85e122c24f4cae18deb1be240a46ea8eb8a22b423443954ed98e23bf488190c71bae3fa47878c8727664bf450494ed13e221b45fa8fc5232e51f4a978c0aa823220430a926510ee13a4439887b05a24b34a0891571ff23d3cae18ee51bd637c498493d3106220ac88a90289f4721b49fa94cb264a3cbc43794278a7e19ec44086150d1e5872985c88110f61c9c425948f2615500e7f8887328064c34a9e9426aadb20b4400956ca793323c8468c5f291e36fe6328dbf1dd2431c63893c8ab272b244388873239a29f44f88a9121ae4ffc436911723b62bc45798a090d1e58f49a99491038a4a1a75ec881201a56b27e2cbf51f8a21ea992c87b13e2437c9928a7d1d2252248738871183e532c9fa8881171e21b44398a9102e2473486b9401278e43aca4784a909421274583941324b2212c6958727191e2f8478b8ebd28ae564c33d908528763e8c2a3886f141231c49bb961908a642347288feb18be10ccaab92c71d02054491493ed090a35b2ac9c87b27ea2204a65948f1a561c9c5f08ebd264a21c443991cd13e229f47488a9121ae50042548b0725de2e3c86f9489278e504ca2b90e721d6496478b8c7110e621ec4408d2b0e4e2f84a308be920313af65c789f121be4c9453e8e912912439c4388873239a2a4486b9401278e43ac2548b072826496443d93f51102532ca478d2b0e4e2f8478b884b0c3e127425088e702e22fd460f887710da116475e867b210a50ec7d1854710de31c49bb92d52c3257e4ac9958d211a488472892c7293a317cb17958f2bd643d48cb92f503864bf4975920a9d7b523c9928a7d10e221cc2548b0708b205c475e8c7110e62b248e689f11522435cac98add27fe21ec9fa8881299634ac3938be1171e437c748948928024f1ca0992ef2bd62e6487390eb24b23c5c425861f10ee21b480c8be9289a476c88b8a090d1e14b4b1e935326c93af643d93f51102532ca478d2b0e4e2f845c789f121be4c9453e8e91291221c443991cd1522435ca0093c709522c1ca0992ef2bd62e6487390eb24b23c5c436886f140e48bc86e945117d231c480c549d981a4624a9b875f293a3af29b2d39d27ed53ee09f94fb26ca51da80ccbf510f6307c647908d18be58429e0c87110e647344f88a7d1d222a4486b940125de12a458353f190e619fc44095911e1a458492a93f11e594c9699293c110e647340b8845310f627c486f8a912afa52248738b8f09522c1c74b887710da13a460f94cb27ea22047e89019214a21e45f09581174a43c478b8ff315ba581c880861f2826515c647908d18be38a42e195331dde15142a38661208a400caad4e2997c22c1c9fa8ac915a22b947148c712aad3bbe2e1861f214a21cc33f84e9259a4584aad8eef039258ec9438e3126b554ce440861f2b224994a994ff390e605c422982632a7a484c0c9818b1cda3a947f583b5260e3fcc7b75581910221dc852887302e2114c028861f291e5644786916124aa4b44a688f2ca203187c8af9100a78321b49fa887b0952532c43b8881214a201433f84e90c3e523cac88dc522c216ec97354c7ab2219fca638f0ca64721cc13195b91fe241da786c8810c3e56447a74f7397c251845f48e9d2b924bf471b8f732aad440643d87c70a7e19fc880963d0d1e14b47868d98a80721b4ac9948f2bd94c9643693f51102532c254886f0a7e19fca478f04aaaf51845f48bf510f6523cb084f1b9e36555a8b1c92f202d47b618c91ec9ee7317c77e8f72ac232ffcae48e9d25ea4bf49d991072c22458aa65c87f095221d296ecf8f216e4b74a65847d264a500c09c93229afb4bf471b8f739e22523c7b94ee78e6a3b9c7724d9d941221bca898d9c9b4f2eb49ac536798e231849b38fdd1b4d4d66a2a93589b6f473443851a7a5e2469c88f4df990da21e46fc85190f5636da6dec87110da19ec43c8df90a321eac9498839213a49346de8d7caaaf4294aab4df990f21eac6fc4f8390da1c1c75c8f8327814fd6252887eaa473bf462f511fa23e548a74ece9d21f957265fa90f8a967500c83d94b3214d4e769ce88729c53))) (q (q (ReplayFast.packedGroup 6 0x4c94985867b29964b342dc82152152408c8be9013230e3ef40e98aa2a59b54cc9859325299621b496692551c2e3dfa6cfc87710da13a443d9325261619ec8a78d9f0a7e3c1c8af8f831c161af49ea8f00aabb21cc436887b261621dc440932529964eec846887d106a523ca8a87d52aba1b3c6e0555d90ee453c7e88ba513e2437c4398a912afa52248738b8f2616532c1218b071d2e43c48e6887f02e221b443d888108a64c94846887d106a4eeca47951526ee3faca99867b269a484caae90d728024f1ca09939b290605440e48e591ed6239c9108faf18be57f460f8c8f1fae21ec985914f264a21dc4368d9f0f8e4fa476388ff20653f5e4378a091fae3a04a308b8f173257a4a9e887302e2484c0c4818d0326114c43b92211f5e31c40ef81dd29d63a9469293451c36555c7cf8be0aa6754cc252887e9b7b45846de4dc18d963b946e091a8aa6721ec43693252616532c9dd8877110254cc43c8f910f5614649c09293201a20e443e887f23f24ddc9268dd31b9a48940f581e9210554ce43f887b2616523c992886d2a66151c8428c61191e55b48a789f121be21cc548957d2912581ca658243160e504ca1e8be128ae21dc7e88ba5171e3f7c56e8e9921d643c478b943b141221bc44095fd183e3cbc5f49461258e52eca135533aada21b498588e710e6532c1219325291e4b348468870aadb21b443b914f10f64c2c44088e713e2437c4398a912afa5224b0394cb04862c1ca099325291e50f45f094571fa22e945c78fdf15ba3a6487590f11e2e57f460f884b0cf64eec43e8c5f1e3655b4b0a9533210a53dc64791cd18e229f426f86cf0a8e4ddc22990d72bf24b5491094011fca4b1ca8e90b2aa7f21cc548953ea61721d4254887ea84f45c4a008aa3154a5444aaf8fd6a29f453ca138871261621fc68d8872a6174c2ca6581e510e94c2ea1393252616438c43a514fa29e129443f514fa84e21ec43b9325229e4a4c43694cb2776523c7cb887d211a21ca8a7c87f10ea12b4a6593bb264a509c8a784a710e9453e44088391ec621eaa13d42710fd4d36131934d229d3cbe6388efd2aed509e2528881291e509c43688711e5e5774439932510ea19ec787887d10f2532c9dd930d280621bc6f494952b3e013c7bf54279e1e21f484688729e5f57745838b8f13e2437c4398a912afa52248738e9708b221b499288750cf621ec7978c1f1e1e318443e82d111022f8443c94cb277621dc56e96071096509ca09886f1412496478b948f09421274a088f0f222a21f2a08c87114f613a4a0890d7262e15146479555258e31c45cc95eb1dfa0e94ae4957725ea2fa4a2694ed1ca24e7c8bd95f522c25354af88dd51be237ac75c8e789e5f220443b886d10f657f4aee88749e1f21dc4368f0f1e5e438c43a4f0f90e6532c7878243093a21b443b9325298e4734583887b191e220433d96152ada116460f8be129964eec5c789f121be423462f948f09424214a1d9533152231c42a3886f141229f4a058e9321ae57e4b0c92d500a249f4ac69489280239447128f3315ba581c8de92c70386072492c95eb17324bac78b957717d25144a3e8a1f143a3f5c2d49572a98f21ec78d88809e1f12a443a5325a64a21ea75ed5a114114bbe97791cd244554fe8e6953ea64b21fc43693251d7a21dcafe84a511013af643f84a510fe3af49928f0f10e6531c0b891cd10ee3f445d289f121be2b247588b8f27da2c1c74b90f121c22a44abe8fc728264e6ca418ad1110237dc8528c1f299621b4229948f11ce34ac9f893290e4e323c53e887917c2435ca2b92ef2b9251845f48e9d25fa38dc8468c5f1b7e447ca3c8d9d1e1e22046fb9325291e34ac3938879183e2f84564887313e2437c548957d15a24fb458394c7239a21b443b90a502e23af422993f114fa435c9778c8f21c23f1ca098fd1174a3ac45c78e9721e24e6ca41908d18be1274250884b29964eec347852d2c7a4d4c94381c7038a554c9028bf5280936765048d9d23b6433456e922903be0774a9e94e71b193af69928f0f10e6531c0b891cd10ee3f445d289f121be2b247588b8f27da2c1c74b90f121c22a44abe8fc728264e6ca418ad1110237dc852886d29964eec4378a071a5248bc29f868f0a5a1f1c97790071732518427995e91d7a2f845f48f7328f2433453e84e9100a53742f091611dca44d477b8ef50d623f548d2820f2c49531e992886d11024fb443b88711bee42942748805291e531a787c87f18e20b4443694cb277637dc99293ed10e63c3c22d94b1291e4cd462f8ac913e2437c548957d15a22c1c8e6958114fa435c9778b8f21c23f1ca0988811a561c9c5f095eb109605c4ac6927d293a3ac474b92591732572caf78add10ee40644408df7264a34ac3938be1191e27c486f8ac91d622e3c9f68b071d2e43844398a912afa3f1ca09925915a2473453e90d725de2e64ae595ef10da532c22d94b124fa2b7443b8fd11096307c9dd868f0a5a58f4ac993531f724e749029358a03328248ed944d17d24062a58c8731102212c9dd887710de21fc29f868f0a5a1f1c1688171200e403ca58916d0de21be437f95631c5645cc3588e7923e61ff475491fb1f753c3e4408877214a21c42748805291e531a7cbc8810f561c9c41986b32952458c2a28f969f47317c9ac4f73983e323c6388f72a7db) (ReplayFast.packedGroup 6 0x4d8c968912d0b7618bc348868d20422bcc413882d272645bc7df95c91ac205c42138a7b2bc6435c5c892692c12445c6da911b17d23a749fa4d61a8622e948d58873245e564c50484a9160e2b7443d8881299637dc6958c8f20b2307c8a782c706e24ca43938be10e6a56448b0886d1e1a358430f936325a22fd43178af313e2437c548957d159243847438fc728264ed478b8ad115ca4e4c7df845318e239aca688c5f01ce584450e8be921a245dcb0f53c190e229f48a693c1239a56347df91db231257246da8be91d3a35f49788bf517fd564e91789f121be46ac56490e1286221cc548957d1f8e2e948a782c709522c1c7439413276a564ca9e95b92a7e46ac43d94cb1bee3de4436553f9f4221c2ac9c9f121be46ac56490e1152255f47e38b07282621b4a658ad108a637dc43d8c711102453c56e884b0c3e34ac82c963d1ef214b457295632bda1c9c6478c1f1ff621c453e914d2b262f84220958d2a7e4fdc9028f172a823e94a1f8c5f28da369a917d1ab1bee532c43d886d10de48bc7bc8870a7eb2204393873317c2307c9fa5527974a549a917c87b286221bc43694cb0a7e48bc5488d29140e46ac564887313e2437cabe8ad121c23f1c5d2914f1d6237dc638849d239a412c87493b5283629f48a6941d220a51b42548b0721ba2e6c5d6957902a205c4437853f08a622046959059200e58f489d8727191e307c7b596251aae54349028be122da099496e94fb1f4555e643788811096187c6959591200e1a3c94b87351b9e3ffaa0dd1ab10da532c4378df71ef221eaa4bd0a5292d50c6a6588810c3e453c16391ab1bee532c43d8881286221c4a0d94cb10da46ac6fb8f7910f5506e43783911a56564439a941b25a53de64408d2b2b221cd4ab75431a35637dc440887b229e0b1c220887302e23aa4a8a88331f121274228932506e2532c42590592b2257c49ab84a1286221ec8d58df7299641648a782c706e21104440887302e23aa44259357094257c4ac88d2b2a2a20cc7c4849d08a24c94436853f2ade1a3c89d914d1ef24794abc83b729c2384493b9077260e47a4220820f040a34b49cb8d2305120bbc0189306a3d3013c8f44e118a5a1a3c436853f1096453c94b8ee7290e373c708900b1cf63e849dc85952922348aa18c86f286253848da941b2a8a53fc985527780fa077ca5951aba91e21ec8d5914f10e649dc43e828f299621fc21b83a5210a220443d8615291e21b433d912f2152369482e8ed507924be2854d14f1102532c30a948f10e621fc229927710fa0e9421b90a910da5504af6886f02fa0614752867b210a21c4163928524ae50c44f890df152255f4a448a7b21ae2824aaa93c721ce12a4583941321d24ed45f08f17093a128460f8c8f1dfa31849639576a35744bc43c50a990fe453c4368f5f058e411a97cc87302a2453c147887f086e0e94229887110da0b1caa08371250a4be4af6817d030a42a44378ea5235658ca842c87324ee423443e52779102523c43694cb0cf6185443d914f106a21fca8a93770fa61f5492a82c729be21c493b85e3210949de25490969e33220439a87d31e31549ea938f8a9caf21cc22d8e5724ee3eba897c8811072184c7b14da79736369aabbcadd17c231c48a789f110da2e946af946d2b9255dc89792f517d23f149935325850647b2a65c87f095221d27dacfb510e54c2e43888732b1a45347065105974a44128a7d14f094a21fa8a7c87f10ee453c7e88ba52616532c1218b07171e27c486f8873152255f4a4490e71d2e43c443693bb264a19eca47887b110257f460f8f9111ce4d3477e8c8f266a21c453d91d121ae3c6ca0093c728264e6ca419461152227c49a6886d2616523c4738873266a29ec7c8887123a20e9424e84a12a660544a658243160e4c9410a95c328764aac8be8a092ac951865cc94612bd246b443885bd09d2146441c8e611bba377c8548e3527a546b68d69366a69b21cc436887710f64c2ca4794cb277654cc992867b269a22047c8887d214a20d4b0a951524264ddc3ea955f24aa58740a88da31b3608548c2863325561fec7454f919f22129443f4f9190da21dc43d930b11024c9433d88731f2227c486f8873152255f4a4490e710fe114ca99886d10f64c2c8a78877110257f460f8c8f18e24c9433d8fd1174a532c9dd8b8f2aba21c453d84e921ae090ca4784a1093a239c58392651d2e43c48aa8d9f0d963c6c43e8c611dfa37046ca8e150bc253bc2dc93a724ae202c3ff86db0dba5354854886f14120614aaa8ea5278e54aca0990132736583ca418b9928c257a4abb8be917c2146484e95872336359c4238de69b8321dca6593bb264a21ec4369265261637044404d9f90ee453c7e88ba513e2437c4398a912afa52248738b8f2616532c1218b071d2e43c4436887b110221fc473849d0942523caae8a7b21ae21c422995fd183e323c6389533264a19ec9dd8d9f23e62014a6a928510fa318469f81851a1a495c77e8ea510de2824a959555278e504c9cd94832026583c5cc94612bd255dc5f4943d17c1367e43b88732616532c121886d2aba21c4992948f110221fc473953329de367c437953d25993e4643c8f911bf21c9c43e85451eba42343558dbd10e13c6e78d8880a2ab22041d291551a6a21f2809c871152227c453d886d10ee13a4a99887302a2)) (q (ReplayFast.packedGroup 6 0x4da6a47914f2c1a02149b4929b2b521a3c30f8db72bee4ca482b847f1afe21f46f987d510fe438c99e931d2a0621ec96d8dad200d415e30f868f229e583404293691a9a085482b813d03ee08d4a43887aa0af453cb0680851a9a415c6a095a906ea187c347845b26d24a6cafb93291b6e4ddc7c690a71ac6051c6a5924f20f60854a1b951722d636246c1932906ea341468095a12c2e42849d190951b0221eca1a90c30a5a1244249910b221a443ca24834d08521e0c73b934eaa2f21c4a0a948710f5415e9b4914f2c1a02146a682151a9650dc30f868f08b64a6cafb93292b520dd40a383f726560a8c43d87270e6e1cd4a43907b046a50546c1905710e204ccab7916b2142545c6c093a3212a3624179918b20a650d43c18d59092644349a7529b88c211a46a655f7a29e58346db9163202e21f47c4813d1d6a07dc43d8235290d56a68a7960d010a051c22d868f0c3e36dc42b85511aa256a4399887aab5356a499595f7080650dc43e847522c557deafb83f726ee407a6a8d31104964262927c23d03c6493a6a5cd4b1aa14da66db9369265621ec94d87332b514a6e9b4814708b621fc94d94a507f221f462f840f1aa6353c204887f2536438c58382d1229e0dd460f8db7054621ec296948f17ea58349908ac9028e116c638868f0c3e544468284a5093a12848b195911bc24ca439387352a062f845039159010a1a3c30f8db70716222c12694371afe1f54896933d263a36b473d5159a752425405c80b7283e4c3c0be915922c23c1456e887114fa3a4c54890632622460c72b82f120a24e4c3ad8bb9019630344f99400a5370b448a783751b6e4caca478085028e116c30f937723020ecc6bf8fab09420da47c6907b07160bcc8c5849d08520d2494d9062a6d3453cb06814708b64da41f9948f1aaa353c9bb80850c3e36dc6bf943703f64c44128824b2a42525443885e30bc257626dbc84b10f5524ea498db72061570643c82872ba535466a881f69d7f386c08d8ebe9e3b381c78e54939592524cae090309fbf423453d4ebdaafa44e475e89f2a3ef0b640c291f69d0b21d442b8e849d333a648738fdf15924382acec0b326d5413643882510066413490d50cd80fe040c8505401a1be3a44a4490d72802439ca0990e926324fbc97a90cd2b9651548cb959d25fa114489191e525e22e3ca18552d889e21f41d2914f2a5a47046c3947aaa5b21f41d2914f2382492ca96921ca38721f423f9440a02b02cc1ba90a0ab3b357c8cb92fd22464ecc978910717fe431cab88dd7219a3fa4ace944aa23b4fbc88e55b19a9e56c2793c1d51e4d5836b06901510e9362e6c18d8b2385343e77e944a9d8b3efc9e694549ddb583443a901510e5469e8d3887aa23b4bd48cb910325fa431c9d9911d1baf523c6eb4fe1a7fa3bac7f093f8a5531e6c39992a9243d550e20195429b933724776518fa31e21da7c0c87d086e0a3c7c08ec4a38735ec445519d8a5a212c8ce54bfa97e31c48e150fda8b25882855c081067e046c855560d895221faa27d44f2c1a43f2779cef31a1d4fee43b8fd117c24fec8ec56239dd63a745ff92fd1c6e448c97891a72c464832793c1cd1c194f1e5d2946d278d3e3e9fc8f8f222d43e687c91071e4e39c46eb51239e22441c86391231bad4476a258fe8a2473fa4a91d44b297e548c8e14e719fd239c46419523224556569c995952c4155ee97e960fa766512a746c13d1a0233f47b38e8cac435884b07957b27e53e3e7c790b71c7139ce5fa940ca997465c74e8fdd29955036a068e9d17fe39ca86ad0d5223a544c9ba950d22414f1e5d293c721ea4756a3f91d2a7c72e949fe93e29f6b437c7da94892802475474a4eebabf63baa87bd0f726f64f72ab8cba52ae1479616091e4a86357ec7758bfea7c758c4a3f93e2a45f4fe4a3f8eeaa9972f849fc55dba1be3ed4a448e95282657ac8cb8e9d1816303497193f90f0e4db486e95faa1d7437c7da948921ce3a54875941324b24fbc78b8c0b181a4b8caf587872bb5453e43f84a5229d3a3667e8d011d1955f686f957d10e544e643995cf22713c9e6448f26a97f3224a5f4e71991239c26fbcc871e4d512e64394bea1f3319c63a55cb9736572a863cc8f218d520ea4190f8a7bb4f7487c4f179e2e43e287ad48321e94f1e9ee90f4a1ef4f7487b4e959d2a4f1aa00d401278d4f8e9f1944a9b2f4f8c5f5540da81a2faa977d3110496425aa87d50f10d939fe7c487e71cfd36666cc887a9ed33da443e5171a2e24bbaad6d5ad110140ae81588809d0b3a1443a5177a2ee21ca833d06710ed54a6a4795289b2b36546cb51719f6a45c29dad0e9276946aea098e872769453ea47914f110246ac6fb8879106621eca6587272611453e8a7887ea1b32fd486c514f90e6453c163922f286254f4adc9593286246ac2548df7299621ec9b1886cab273e8443853639102187c69595910e6a45849b1863325a150c6a1891ab10e627c486f8a912afa2b2487084a9160e3a1c7e39413276a564c504922f174a453c6fb94cb10f631c44408add1a5641643938c8f183e2f8478b93c1286246ac43989f121be2a44abe8ac921c212a45838e871f8e504c9da887b1102532c6fb8d2b0e4e2f8478b914f058e0dc49948c8f0e6a2b4456e8ae52b22187c425959314122e94638886d0cfe3c348b0854724aa) (ReplayFast.packedGroup 6 0x3bc44405313a62636dc2528880a6271294989901f0f221e548b1887d06c653d2989d31310e54a2e082928aa627407c3c887950f1e4c4c25284a906c60d7c953901722c621d49bb8f8910fa15442a484372a3639ac71d886f06f20b1c7558f3b24363b4c01a8e0d011a4094a51932b1e49407e3c887950f1e4c4c7ed8a7b24b621c443b8b8f094a405c80f91631f124ddc43e8c6110e6583456490e121ce12a443a8b070aa2152474b886f14124e844f992031f6a45c48c6949324b252341ac84a106c60d7c1b292011a362e947e891d32c6243dc764842726fa513c5ef8743257e3aac79d8ed3204d513e43b8fd11dfa31c49fc944f21fe440c8638dd71fd2512c72793b29d932e3c7ed8a7b24b6583456490e121ce3a5c2a48551274227cc8c68a0910de480c7da949324b221dc4388d1b1fa245c4a468ba523a658c487b845310fa3bf46388c610f265504764842f235e46ec2a8886f0a9221f424e8f890f221e4c3c5878f262602143a390cd205a09347f395d524363aac70e9190a3772f7c9fc944f21fe440c8638dd71fd2512c9d9887b1fba51bc5fa8bfea4030d941af836309420d64229855110de152443e849d1f1221dc3c987950f164c4c7ed887110f2574c0428f81051a41ec90095411d9210bc8168fe7243646ec08192671b0652f2900c86f1f1205f4afa8185084e48049be93111d5635e479d8e5f1a66011cb054e4f9c9e21ea900c87d1f120dd404291251d4a345cb058f8123c643329d5c87728f23f447394f81a2d21d1c89e4e4f97ea3f7472755bd906656f2866d0cd010a3e049d54fdb9fb612a443a4fdb9fb621caa79c177005a53cc9004ffd827e3ff27edcfdb10f547de05c91f6ac0302ccac14fdb9fb6129444053abaa1e40b27edc171229e1ccc42b8db70c3e3f6c9d5886f016658043c587930aae15642a48e6302e210e4aa04e6390fa4164731912d10f24a7c7d583751c0255a49049406ac03453c9d5886f01663f6c30f8db710ae583412896011fb6215c8db914f2c1a1ccc42b8fdb275621bc82c8f61016609441ba849d063611d4ac195fd243e405495181091d5604e40fb954b214546dea238878ac0321f409f8439074a391cb008d73236e215c39982512bfa487ca238ebb10f242fc0429436a7574eac43e84a520b14eae9d5861f0d1e521c6db8857229e391c6d984a520b136ceb068251087204fcb0083a51ae64efc0fb807f28813f6e9d5861f1b6e3f6c4378db30f821a3c6e44fdb90ee453c1bc80391fb609440b880b326d644fc908887d094a41629d5d14f09524eac0ee81df03c2220481e887d1d5a40f443e914f2c1a04fc7fe887904a210e4b00950527560784440885711b257f4a238e5b262621bc8588359219a3832756c8771d5a419c01c9638a07b4eac9dd81e111021ccc42b884b22c54eae1b284a506c60d641b3948f2756453cb06825108a6054481e8f7710fa541409f8439227e58046b2503d84a205c443b8fdb088200e489f903d035204e47068d151e953dde440873304a23d84afe8f771a2e38346a1931b268644ac7db531b9102429436687bd26364aa487985590c4e52a29d5d60d229e4eac43e825119f6340c6808d39044a58a48a787bd0aa2542c16c91451f2a3dac73e562990de0244b1494db08c24162a85d50b2c1a453c1289217026a58a442b873319f6340c6808d391f123acaa85d60d229e094490b81352c521ccc0a893ab10fa01fc3de9131260e542c956932b23bd542e42b873308a61ef48a7825102e2542c313862924323fac9d8836706b221dc0ca938d20d93ace05b90711d664c22856ccfb1a02340c69c550590fa10e48a7950504a2127467f8d031fb60e949a590ad257e1004b09944110f245a46b482811f1211ec3cd90c11cb64874a83916b10de51eca968355217a21ec70495fd20dd54b68a795051fb621f48568439257e21e467f8d032c2645a41d290c11cb621bc24e84011ad2541c9a5828122d61e6ca9695fd10f535ce43e8439027e35cc8db4d43a6a235c4ab451d5895221fa9e6c8271101575614695d50675490e39988809c5b21ec8e6887123ba4db4a2d852510f251cc04283751c593c76a3a9392a7e74fcc9c98f1d1d35372643d87330a5a372269ed07b1a2e34f492154939592524a7d6c8811b6e3eb2ab5d56b11014f86a2a93e1279a47528d5cfc7235555ae6db956a9aa335444394d479a8e350c0fb4d51ac1a354443f560dac1a453a6a8d14f094a02146a8885726d221bc30f8db71cfe38d47c490170e6621ea71ac8571c6a1164028861f1a0a340482492791a8938d643e905910f535166f18d451c6a4bba73fcdb70c3e354442b8e7ea14734146808cfd04a204e40b890a303ed39fe22c8d0119fa38743c887930f1e1e2c8b1901f202e21f49bb8f89027a498c0a384032c160fdc73f91e3265648e46e18dba9aa3453cb068db70c3e4da4437948f10fe12946a88a0909522c1c60f8d051a02540c9948fab10f62fd48b19377274621f45c790491a362f84ae78ac921c2439c74b887d027a33f468093eb18c24c8470e8c71294a470c7b48eb514f62b7474795752306504c9c992592bd644726a8cf89202e453c9949502a7471294168839101664f9c9d192d327723eac8b1813326ee498a9b4c68f0c3e453c9b4931104a2092c438948f1aa252542a695d122c1)))) (q (q (q (ReplayFast.packedGroup 6 0x424cb1153c9a1264f22a4bd093292d3c668498f18a2c7424c8b14ee7a1263b9a6ccd0931b31574684995d0a057424c81555a3a126568a83ed09320f93d8e8498f62ab5b424cad655fda12657f27afd0931ebe2202affd0932bfd429684990a4a5b7424c96d55f1a12657c2ac8d0932b2155be849956ea52f424c94b5569a12655a2a94d0932a5141668499058a8b7424ca2d4fada1263eb2695d0931a55545684995149beb424c6fa8880a7b7424c9ed54c5a12653126cad0931b29537684994dca5a7424c9695351a1264d429abd09326ad4bee84992faa533424c94c5279a12649e288cd093223148ae849922aa267424c89951dfa126477a693d0931a4d3b068498ec09f1b424c7c64f05a1263c12796d0931e59393e8498e4e9dcb424c7724edda1263b72778d0931de1513e849944e9d93424c7645243a126490aa49d09329253ed68498fb49db3424c76c4f25a1263c9297bd09325ed4f3684993cca437424c90d4f3ba1263cea97fd09325fd522e849948aa02f424c80b4f8f81d64282a91d259291a364aa65cbf5299543de87b902cac6f38dc7885481a90221b278fd4792659532ea658f1f232d365e6cb96369e233c448839523218d52fe9f78f17231257ac99093929dd32e9443b8b8f1fa2474ca4153d1a7a23ba4a5f90c6a47f3c9c025923ea2e3580c53d4eeb971e57ec7758d9717c2346ca3c5093894a21fa87eca91227221c453e90fca88b511443d4fb190de4cf480351c5a38a3ec48495177959245dc8b891d31f1e3f8287ec8731522473487e4e759fce13a483456279fde498cb138e74a55f318443e93d1255e343c863519d9b6e3b64ab1919ca65f2b7499795dea90f1a3ca4354459fba51126c9c87b17ea43d29bdcf1726f6364a7d8d3151f614e66438908d10f9455e39d8745202d4b1639e8747202d580e8a7960310f94d869959360a743431c8e7944aa18b4bf4862901eac6f2ffc8d35483ac62532a87ad0f529063f74b1b53e398c24f8c9d0948325894e865d293e327fa532a962d2f525fa407e630887d18e23bf4b0752b5a56a407a816cbe117ea3c5aa3bd477205a21cc962908d14f62a447be52c5960e4b149d08b071db221fc8ab939910e241d4ad18a08a58b21fc0b89398a74321c453d922b27414e6643c960d08fe453c43f9399027e10e41288add258a54d283aca7b20e954d68c1953527253df686b8f7d28b140b6254887ea8ef21ec5fa947718c240b45c7887f086e21e4147914f06fe51dc1d2847f257e57849c8951b29ea48dc438911923aa2c1cb10951323ba3c548f38d3b1a6621cc35d83612bfe56d479b502d974a4e6c8168add2306409c91d8ba5273621fc8168add230621cc824959509522c1aa3bceed28ee4dc4583547790fe21e4b1095132a2251dc43c847f10fe0e948a78add1a564464ae983db079a21cc75a9022a8ef460c9c991b9247651dc9b68870a6e312a443f5049a29e21fc43c8871209233fc6829476a05b21fc2548efd229e31c45f08879160e5884a89951123124fbc97a91031dda021423f939910e247444398151205a386c9b89455232e4bf49d9944b1fd140b643f84531b6e21e48a78375074a477471691191f6d347eb068872a393054410391c8a96b345ca7e51bf90f20c64ae0556183ba558271ece3d2a6e46fa6fbc52d0f8e3cc42b48ed6a04f4e4c8ea8b06aac355847bf514ba29657327fbc87104a204d47fb5201a402409c80b540984425022abdd2f52af5583e881960eaaf7440cabd560fac1e431a9f0d63127c2474c5f08d1b174955eeabd90c6a03f512c8634d4d9a9a429a8ced2f70f8e46727f4cfe9203e37da863cfe9203e431a6a1d3110ad64282a79c0b129e53926724886c9df73bec8a7504da09a21b2945d28b10d94f5e9eb8d431101405680a886ca2e345c443954cba99621ea7f0cfe12ae141e61bc808520f152f643c8d051a0221f48248d1b19fa114c0a383a5080652f41fb93151db252d4a478e46a96b546ca5a8d1e9baf3a3c7488a09232a27caa23d313288d4ef622293bca32b21d4347919522c253727f4cfe91bad433618c8f7ea26f013c89b51bb952221ccb068ac91c853bb6776914e9fd3407c7f44d3d9a7a22026a8cd51110138b67168880ab7b56f44404db79b6e220275ecebd11013a167428880a33b46744405497a92e2202773cee7110136666cc8880aba357444405487a90e220283ed07d110157f6afe8880abff57fc44050a5a14a22028cad195110155beab78880a52f4a5c4405569aad22202a94d5291101516ea2d8880a7b74f6c44051afa7b62202a62d4c511014cbe99788809b2b365444054dda9ba22029ded3bd11014f5e9eb8880a5a74b4c4405351a6a2220297dd2fb11014a6694c8880a4f349e4440522ba4562202899d1331101477e8ef88809d833b044404f059e0a2202796cf2d1101393e42588809dcb3b944404edd9dba2202813c8431101513e39a88809d931f4c440520190522202a49c73711013ed641788809e4b18a4440521b905a220279dc7d5110138ee54890fca54f4c3c0638874a03f129443f4f539ea63822724c3791c913bee08181051df534f6a47922b228141fe8ea8b069adf35bc1ba907f1aea35ac17c4d4d9a9a34f27f8c8731fe2098c83b554d90e219fcaa65313a62612944405313a626187c25488749de3) (ReplayFast.packedGroup 6 0x2c1c9c98ea12b5943d68a7886f10ee3f445c7887526262fd443d83752a063db45d2939b21ea2e3c5d2939b10ea4c4c5fa8c1f160e431491d8ee91c0e4e4a815d14f10fa21dc274887526262fd443d8375183e3b64687956b20564d5c7c695f122c23d3ca818f8117c24b442b194570d1a1a4477a902d10161ffcaac919721894ac6548887310ee3f4456e93391412573c74c8b07171e3a5c68f8c61159243848dc96072826460c43a9313183e27cca409595291a548c9f092f5229e2a44439887d1a3e4ce4437887526262fd443d92031412307c58392b11c0e4c84a9b919725fa4abc9788bff1dd64234acb52b1a29e2a4499c8d1f15922b7443992b1171e21d4989849d10de2fd443d92031412307c58391172bf63baca658bff25fa4abc6cb92f128f2302c9718d51094254bc8c491711f6546e65048a91227148ee5d28b8f273621f423f887526262fd443d8c1f160e343c8628ee9272648ec8dc93212a6e465ca2b8be1235e45e470c9091288229ea6e8d1d3290542465048e8f1dda2b245839595152251627a3d14f10f63d1c84891191ed956b68a79139160e4e4caca93f728b229ec1289600a673523c99c88751db2343c915887b252e56b47c692f71ec637443a1933d1bda3cf2ad6d14f10ea48ac2a7854d262621fcad6930f267221ec6a88d991db2343cab192971c5e54dc5fa84511a3e34ecb1e8add13e6437c74c8b07171e3a5c56490e1010a0dd43478c1f17c252d443e83a51fbe581c8c1941324b24fbc8628d6b232e57ac9c98e391a2e57449889161226552d68a788750d1e3b6468791631a4e4464773956b20f652549eb9311296956b643a8ed924561534ad694952ba24582ad6d14f1a1e21d476c93392456153c2a68d1f1a7658f4ad68d9910ee0214987837510fe4c4481f90a11a2e543c7c692c522ae56f49bb8ef510fa21ec8f885eb2872582c95f919f1c3642248494d3b88fe35fc693887ca07f453c99c88752456197481f808506ea41ec8a7887524564c3c99c8d1f010a4c4c1ba963d2622428469d8d17295e19745d28add13e6437c74c8b07171e3a5c43b8fd121e256b4564887f183e4ea485380eb1ae2281c9df8e0d215a50e4a1b8d472826317c63f953b27364cbc9f991d31e3940fe43a8ed91a1e3eac43d95d1207e4a5a6cccd99229e2c1cb1e89f321be347c56490e110ea21fc99c957d2c0e504c56e91831d0e0214915854d0a9e4c3c1ba8ed91a1e4c44a578f75247a345ca3395bd22c6349c88c8d7f2ad6429c83d93d705c634ec71c8b911c1a4e4c92c8d5125b1366643a887f2456153c76c949510e657d42f08e6b10fa4b6c43d5467a29e21f4a33847f074a10dc09b960b1a7641e296cd14f174a51b4042931306ea307c76c8d0f2b7a458c69391191afe5424853907b18be0b8c96c8d3b17224de48e98f1d98e2520aad6c8751db2521c43d557d952255f299cc87510f24ce4ad6948f245556b62a7854d2b5a21ea99cc87d17be21e4b1e89f321be21d443f9313183e2c1c6878add10f62fd47ee933910f221d443f8d1b10e54ce6776933915921aec8708fdf2356581c8c193ef28264314a2294571abe494c78e4fdf90e63f7c748563d90ea1a3ca6e85e10bc61a3c76c8d0f10f61f1cab1852d2c7a3662856d5cf21c23f1c54891389c8b453c04282251c8a42b2989d31310e5520e5fa8d93290655ea87cd3b321f14e8662f887d17ea532c97e93d1276638f488393a0a24b453c23f8085224a345c7918e0c9d0b458c86255afa776077cad790769c9f385c7788e4f22c535ae8a78879051a100491b8d6b07ed3c8e7ac8f22a627453c43f9313229e3a14437948b1ebe49e46878ed910f6416443e960d1c8e490c5fa8ac91412573c870920318c245045c7887710fe3f6c53d8e8f1f8e2a447248b072826511c7e895fd243e572c5f089f31d964bbc875907f08a657d4af595db21fe407c9d5914f10f221bc059887f00a20e441688d6f28854eae5d291d327f24eac5ff90cf28de4b8c71655cba29e58345648e851412573c870887f1fb629ec7478fc710de522c7af8e49160e504c54880b31a1e3b6443d905910fa391c9218bf5240631848a08b8f10ee511c7e895fd243e21e45f089f3241e3b2c875907f1a2e4494af595db1c5a43fc8678eeb2bf62ffc80f93ab28de35448c44e49895221fa742cf5f1db221fc2548e84a0b3416443d507fa0fe488a7afc87f1fb621c28a0d14110fa416443d5141a28221ea77dd3ef278e346c5f04dfda32e43148168d1b278d45068a78d0f1db2522c723887f074a490c6959141086e4c4c1638dfd24560d9c437845324a639ac9be8efb250a3d7c724519da33a57aa960d14f086e21e496095d6a297453c68d914aa813453c12681d1023e5022aebd5d7229d494e6818cff10fa0a2c9294e49a5de3922931c137075e498a917d22f2b963b1474e532d97c23f849fe8e9d265a39ccb1b50f7ac6243daaefd52325e94676a4b8b90a127424c8ce4db7a12636da997d093265d521e8499486a2af424c8ab52c5a1264b128d7d093235d48068499200a97b424ca5e53bda1264ef2a3bd09328ed34f68498d3ca32b424c8ca4dd7a126375a6a8d0931aa155ae849956aa7af424c9eb4e2da12638b2aded0932b79343e8498db69d7b424c75e4e85a1263a1287cd09321f1448e8499122ac47)) (q (ReplayFast.packedGroup 6 0x45dc7748d0517fe4bf471c91dd21b238dc9aa8e8324e2512c7f44edf90fa10e409f847f03ee3b7c8a7950910e209448a188729dbf3b7c8a7887104a23b6482692512bea508276fc87b1dbe453c43c887d08fe0dd476c80b306c221bc82f93bf290d3b7e76f93771fde3eac6e35297a29e21d43478ed91a1e458c88c8eed256221e4042931306ea542443f887104a221eca49944f252e14b47178ee71b9e153c76b80b3200d3b5e9d490c31dad38be8a78d0f10ea4a5c7178ed9290e458ca49868f10f202141ba950910e20944a108fff0a9e34ec43994b5286e5052958c8751db24ac497f8f6310f53b7e8a7887110fa04fc21c825106ea021423f8edf209a492ca1b8d7324c2383299ccac92a1229f47488871160e21cc8e69620a56354249cc8872aa13542443f92b110f24ce45838add1a3e46e456491832b2a343c43a8ed9291e46bc43e887311ce28245489459266a29ea8d7d1af22c55426958887910ea3b64687950910fa4bfca4791af202d54267768873211a29ec99c8a09256221e4564887510fe346c58395cf21c23a3c8d58bdf2c0e504c6af937b10ea4c4c60f8ed91a1e4f6ca479163288a4312958c87f229e21d4989837526722824ae7886f01663b645838d0f10f62fd4a478d1f1592021487091b92c0e504c958959122c6446497b944f2a062f848b091ab2a1221dc5c79457100a3f4468290152ad64f3490d956922d239d48a7933910de21d49898bf5291e3b6468792b122c64464a818b071412573c68f8ac921c246e4b039413174a54245c7939b15ba460c99093931dd246ac43d92f717c2515c8168c1f25fa38dc8e98c711e224fec548958d2afd39d67558e751dea350c80e92df0d1a1a442b18ee1249640a46e285bb235140568a7887526260dd499c886f016621ec5fa948f1a3e2b248dc8b071412573c870960728264ac476c8d0f22c64464a8191ab2a122e3c97b8be128ae21dc7e88d05205a2e949cd93a9072a5644a27916115ba460c60f8f3b18e24b9c8d49015020a040c7558e3926f238749c991d31dd24fe4a4192fd17fe317c71b91230fc24bc48c78ffaa02b453c4f9808510ea4c4c1ba886f0166480c5048c1f160e4054925824d04aa488c54895972c45341676c8d0f22c64bdc8168ba517c24c4c60f8cff1a0a340c8c49379232e4bf46388e372246440c97890c717fe512c9fc93b323a651dc62f5509a29e523c68f8ac9267246e45838a092b9e4384437887526263b6468792b122c64464a8191ab10f65644a27916125ee2f84b039413010a2fd41ba9203183e542462f8ea119fe3414681828927ae46249bc931f2ad64fbc6ba8f3b25ea31c4a1992e7220627cc86392232896357c9984ea1a29e523c43a8ed91a1e4ac48b1911926264ce443780b310f65644a27916106ea4ea468f80851d423aac07380e91d3603449738de31e7635fa74dd14f10ea4c4c1ba948f1a3e021499c886f016621ec76c8d0f2562458c97b91192a12317c60f8ac923722c1c50495cf21c2540c8d5960728262f8456e91831d42041471c93931abe40b497a8ba5240627cc90a8a7b1d36445c7f093fd245e4bf48a7886f10ea4c4c5fa8bff0206477462f92031412307c5838a911f16469c9e84ea1a29e2c1c99c8a092b9e523c68f8ac921c246e4b03941310de21d498980b310f63b6468792b122c64bdc5f091192a060dd40428add23060b1c5488ea11abe2e94a369591289e45847ba901d0d221a3443992df2a12317c24e93a9072a46ac60f8c7108a6537cab593cd243645bca668f2d100a1f945c88c811ba13cb68a792551e5a158443994e302e2372aa66d14f267221bc43a9313291e3b6468792b122c64464a8180b310f65644a27916106ea347c0428f75203a1a345d28ac923722c1c50495cf21c246ac9d48395058e12744398a9115ba460c7509607282651b497b8be11abe537cab5921b0d224f348b7956918e2542462f8c1f205a4bd45fa920313e64a2c90a94cd1b7238e453d8b912a4e4ff4a068d9721aa43e2a71d14f10e649542b08f2d0b7617ec71794e31b9536e64f992152b2d537e8a78c7110f621d476c8d0f22c64bdc816931306ea021443780b31eea4b7c88c950918be2f84a278bf52406282460f8b0726ee3ceca6f925513e64a2c80a95971b7209349fe962328fe520a958d14f291e4ce44378875262602cc76c8d0f10fa11fc24e92b1058e10dc147887327ce498c7ec95cd072a3e349bb90611f82494c8a7948f1a3e21d499c887d256221cc437931301660dd443d93e724c63a947b695cd27b64dcca3a8f151db23d8c163952b093a3f641ca8437051e11fc6878f8d26ee41848c38e2120f21df484786bd28e614ac8b093bd14f6452c5d28fb524022c1c50495cf159243848dc8e872c0e504c56e9183010a2fd460f8f7515223a8498c946d28b240749ff869122de445c9f15263a4c621f2958d14f15ba4ce450495cf1d322c1c5c78e97291e347c56490e12372581ca09925910ee21f423f9183010a21bc1ba8fd115224ac4815937721ea548caca8ea128b235cc53d50f5a29e21cc43a931326722b7468f8ac92372460c5838a092b9e4384b0394131d322e3c74b925921ea0c6418e94a310fa2a4443b8fd1093a21bc0598bf5183e4314846954114f610bca2c9595291a4f847748dfd0722014425093e49d43) (ReplayFast.packedGroup 6 0x94443d92bd2a2a3e2497f9349026a04e475284a127ae4d44ab494b31e523a42a59d4b31c1a3dfc86693c5067e358c7b28feaa57b453c95e960d02e2116443b919327763a8cabd914f1d220c6467c82d104a24c1c8f68d25244245a4a2e8f7b1f123d6aabdd313229e3a44b06825123264eecac4849d02e2116416883752af63a94250909507164cec17b8f4a9d473ca474852bda29e3a44b068ffd10fa0dd48c982bf257a4eec0ee8f7f1d4a0a0cab4887f02e21104a478ea92a2a21ea95ece91229e5834042958b257a21fc8a78e912c1a0944ac4849d1d460bf417f93c50942222a95ed14f1d2200e48c98251257a21fc8a78e912c1a0214ac58039057e53248a78e9106ea0b4401c8441250205c4b068ffd10fa3aa4128943322d239147948e0ca57b21fc0b892bd28663fdc8a6904f1d4a3d4a9e2d14f278a3a42866d14f1d2221e4042837524de43347b8530d90ea48ac2a792da9c174c8c70b93251c16457c43b5489a29e54247488c7110fe21cc2548b0729f2281c53d8e8f2b9e5224b068ac91f8e504c7439319010a4c3462f815108b20b445f0837517ea21ec99190771c2a07741db8e6d02fa3edc6a48ed50266523c24e927b25c649bc77d92f5220e4bf48cb9591233941de989914f1d225424638887f10e612a458394f9140e29ec74795cf291258345648fc728263a1c98c8085261a317c250845905a22f841ba8bf510f645ac84a849d071641dc748914f10fe523c254887b2646384c85d81df011e3b4c7c48ed92a2a3b2479d916126393b4e748914f1da60e2c43f849d010a4c3443981510942583422c82d106ea429c83d91691ae238cc748887326be3d64101923e9c6707f4719824d1dba453cb06808503fa4c44a4793231db2343276ecedd1d2221cc6c582191e4e48ca76ecedd255a0fcc9bb84252b6251946c28e0d2076222c402927ea0ef41dc70494a304b244dc0278f35171e3d2caf58f1725ea440c863944b27664bf48cb8c0b181a4b8caa983451e4d441e748914f19f621cc0a8887f094212a422c808506ea4c8c9d99107218e512c7c992051d7e392c8a78e91044a452410d90aa9c97392c30390351fce4c3a93dd14f1d2221fc43984a908b202141ba93231c1a012c93d8f4b1a3a4c3a76ece910716430c439845926560bcc76e8f4b06923c9c8a9530da6263a448a788732c1a21fc1ba847f24ba0e94986916b227a453c74895bf261a0e94439960d24ba11fc18e8ea520ee528c8fb95411eb20f5c1e281fb041a408a89ed3a9227a4f3c1ed83cd2946408c85d81df20354f3e8a7887f08b20b441ad913d279e0efc823549f9e4a527aa7cd313229e3a4443f94f92a060c6418e8ff0a9f321fca7c8878a64721fc437932329f221e2991c87f26263a448a7886f2a060c64991557ba6963a42a22cfbf26f553e6a7c8e909d8b3b149bd5347a68e3a429bdd50926f65114abd4ffda29e3ff47485069952244e2987c8752456568c9879068aa13307c989c87f262612a443a561d86823f2a748c87f095221cc43a8e911db2343cb0e887b2a124ac4874887510fe3b7c800886f0d1e3b6477395b6ac3b523c8b15001a29e21d443f8edf10de14fc3478ed910f640042b4961ca00321bc29f868f1db240046d695b6a2bb523c8ae50e9a91e43a474892b12a1256748578872ab3b21ecace88770d9e3a4443a8ed91a1e458c6f792b11d321a3c77392e49d33453c5d28add2a1229f492d8e99160e2e3c74b88771fa243c474888751db2343c8b192f717c23bb456490e12b3a524c74996072826515c816939b22324c4c43c83750d9e349cab593d7010a2a44439887104a2307c4378a092c0243f4a2c8bf51c72474c77493fb25fa38dc9e4559da29e3a4495888752b3a21ec807853f0ac628249809630a01f453c74888751db2343ca8492b12b3a523c8b1900f10e221ec97b8879010a0dd4a27949301660944760914f256221d458395091d222b747768ac91d2629f492d90e12c0e504cace948f10e221cc8078ba5171e4e6c43b8fd123562a441289313183e1eac907856b10f22f84782808528ae21ec5fa8d931412580468290fd28b238e48e98ee927f64bf49ed4ec1a60258c4504868f1e0a3b049688dcf1bed58c68a7959d10ee3f44583950914fa496c7768ac921c23a4cb039413174a2e3c9cd90fd23a658c48d590f7152251644388e9110e621d456e948f201e4c4c76c8d0f22c6094460f92f710f22f841ba808528a658045fa94cb17fe4fdc97e91d927b738dc9e4500fa29e21d4958948f10de1a3c29f8f050ad2403c43d559d9d22542443990e92562523c857d14f10ea21fc4388171088200e48578ed92626343c8b1959d229e21d4437868f0a7e3c142b4900f10f556768a7911900720de412880b32b3a4f6c1b4913f10f21274a558289010a11f47d350e991ce21fa748d509273221ca958ca9125613b7ea47914f273221d476c93131a1e45748b188792232540a8aec8751db2343c9cc8df522c54ac6a47914f10fe54244388eed04a221d476c8d0f256221e41ba808522ba3b7c8a7887526264ac443c8be1160e542453e925b13e63a44a44960728262b7474c90e921ae3bb499c931910fe2b248c1887104a2307c76c8d0f22c6446494b886f1412480c0599129267e54c4a81887b17ea21dc5c79379174a357ca4694bf1fa2))) (q (q (ReplayFast.packedGroup 6 0x4c4c8a78e9110fe4d2c43c849d04a243f404283752b72560c2509131291e45ac88c93a92a5653cc9838e091a4a21ccac6815108a6383493795989d2f21bc503868f0a5a3d0468d92bd2c1a5424776914f1d22573c87090e700722e3c74b88771fa200cc43f88791ffa317c0428be110e62a440b8845322722fd47e39621282651b4a2995231dd22ffc97a92fd27a24bc48c4958b041e4f6278fd2bd2c1a54249fe9571245e4bf478f93d0a1fb31c443990fd20d24e94748914f1dda21ccab0887d10fe114c059886f10f61f1c8c0941f2bea21e404285e10bc63fac77283612bfe4c542428489291e12748b193bb1e4a3bc4a4b86bd1e3221dc8478f89253210c4b0e55ff90e63a448a793a5016621bc43d941f0bc2178c772887f23024d84aff506990e2583468d8e91229e4af4a84887f016e4d2c89880bb160e02cc50395cf21c241a47e3941328da558462f91ab01723e848e78877171e33f46808fd123a64de28e7cd1b1d22453cb0692bd2a122fd443f80b7269644c4ab08c5f01762c1c0598a072b9e438483491ab17c23f1ca098fbf205a4bd4a36887d10f602e47d08877171e514c7748fd123a62ffc97e948327a2473c9815379a6f2520a87ecd1b274a3a448a7887310fe02cc437887b0f8e4604503941f2bea02ec58392a721fa343c803852d0bc2178cb128ee5043a4d84812541fa74a453c059886f0d1e507aab0d14f1d2202e405b887f237e42e2a0fd48f274a453ca0f8ed927493d5e9d2914f1d223bb4a6e8879010a0de4a0f94951eae4c4401795611d4a35328b5d3a51a1e3b648b1515d9a36573c8708e8f1f8e504c2548b06a6f7504ca2b937aa5f714b497d53a5a74a21fa7a1cf431d21346e7768ac8a57b2e94b06c873229e3a44b0692bd10e221fc25488751a3621e48ae925d093a46fc8b584a1212a0c74a5191b32ba610bca50914f1d2221fc8ae95d311e2497495e8871095221d468d8879212a46fc18e94a322d646ccae084a129f2281c8a58b8f17c24c8c5fa95bf291e56bc29f89f32046453ca8484a9160e58345648a7b24b643847478fc728263a1c92c849d10ea21c42018de12592488caf58dfca047085481154a1ab7e3a448a78879294211fc04283751eb2383480292372a9e0cfc7e555d390fe45741d2887f257a21c425488751a3645748df8879212a0c74a5184591fd54256989914f1d22583443f915d24ba4af443884a910ea346c43c8375237e0b4484a838b010a3c0cae995c122d6128423f849d08b20e949be8e91229e0e94b06849d085e0f041e9934720454df69be9541030a528c7bf90711ab64e541e5940920aa362c8114d5ba29e02146ad94e8a68f4d1c1268d8aab8321fc95e8871095221d468d915d237e4c4c8a78e9110fe12a4b0692bd10ea4574438925d1a3621e41ba80852b824f3c1688459291e11fc8b590951fb244648fb8151074a55046b583d71eb236dc0fd93bb22c546fe8df914eab833a448a7887f257a21c425488751a36457443c960d08fe49740c284291d4a5704ae990b922d63dfc1e683db217647247aa515da29e523c8ae91e310fa21fc95e8871095221d468d8879010a0dd4991887b1a1e3b64ad18d2b261a354488c8f3b0bc254a4ab5949520f64f5c98894fca2bb21fc25492bd10ea4c8c9538871291e48aa8f1ce91257a21fc254887510e221f48f1915d1a3621e40a895f519fe33f467d948f24f5478e8a78cfd19f621fc95e8871095221d468d887906ea478c402928d10ed4576748887f00964af443884a910ea346c43c932308b20b440a8915d0cfe531468c8d1320a63484924842709d23f3a8aed14f1d2245748a79509257a29ec43f84a910ea53e45038e8f160e544cb068ac915225164b1088711a3621e467e8cff234242dc70c8c5f24b643847e394131d0e2f849918bf510f64c94767948f10ee2e3c7fd95232bd6465c97a92fd27a238f4afd92c321b945768ae92bd14f621fc254887529f2281c7478b072a2658345648a9128b25884438887d1a3621e48fb804b010a0dd422c915b1e9605f47529488a587568c4f9515da29e542495e8a7b10fe12a443a94f9140e3a3c58395132c1a2b2454894592c4221c443e8d1b10f233f467f91a123ee42dc62f925b21c23f1ca098e8717c221ec8c0915d1c2a16ec752916b258621dc5c7954d2a4657ac4f992f521ba31c49d0515d90fe12a443a887d10f645747058d8f2926523c72753a1abf64e828aed14f1d2221fc2548875257a21c468d8879016e054467f8cfd19f6528ca47927a9d9f453ca84887d257a21c42df8a7b10fe12a443a94f9140e3a3c58395132c1a2b2454894592c42346c43c8cfd19fe468485b8c5f24b643847e394131d0e2f8443d932510ee2e3caa695232bd627cc97a90dd2bf631c49d04e0b90fe12a495e887510e2346c7058878a57b3a4495e88791d9e21fc2548d1b22b94af643f914f1d22583495e815123264ddc6fd8ea505a212840b88ea9093a11640428f292b12422c9038f59090a3d94855914f1d22094410982192ace3dea855d0ab1c1a562c1068ee29ecb10cc0b884591eca4f1474888732292222ca4d9232ab134c4c8a78e912c1a4af40a8919326ee37ec752817105a23aa421984a1093a11641ba82511efe4254ac4838b22cd4af6a47914f1d2258340b884591ffa21f404283752326) (ReplayFast.packedGroup 6 0x52f49cc8c711dfa281c0598bdf160e31849b6960314f6496c82090e10a5a57448d594a7232a0de49458f66a5f742e43e392faac0721f421c96032c253a3e747937b10e5584e748845310fa0e94b0994e51c194dee846887ca357346c85c960d1f8e46ac9bd4e8fa1723a448a78d1b160e21c453d88731d1e516c9b990c30f8e21bc05982631fda4db471d5373a172346ca2d8a7b1d1e2c1c43892f726e641acb108a9128b13bb643e8eed23a621fa776ceed21723a4468d914f1e8621bc43f8ffd140e29ec7478b0710e621c43e3849d25ee4dcc8ef945b2ba20e94995936120d64654a9c8485091258844f991651d113d0ea478eed1e8642e48a78d1b1d224e9476c8d0f10fe56e458393931ffa29ec43892f71ec63eb496291570e864ddca3986350a5a463443989f324ba114c968938522624a128e9d1d310de3ba4439914f262642e47489263058e02ccadc92f710fa4f9c83c93b92c4e1df4861932b1e6d3ba668d8eed257a583485c887d1ffa29ec8e98a0922ba51b45fa8ee91fba2c1c92d90e121ce397498c93c72a1243128e9ceed274a3a4443e8ffd10e2474c9d4887722be21cc92e953ca3a7453c43e887323a657849538d3ca3a73bb468d92bd140e2c1c43e8ffd14f6496c87090e722ba397498c946d171e474c43e8c611dfa542463888771fa2520aa9ed3a50d1e453c98993a51d223bb4adc913110e6098c0598ffd10e20dd41d2953d1d4a3f647048d2501e6523c70b94d72b3e3bc489995ed262244929d4d14f0166578643e8437051e5784989914f06ea4ea41ad8eed229e3a449d283fd07fe127423f808506ea34bc6bd948f0942461c7e592cb049a4eec85095ed1cd621ca9d4d3a9063a0c647208872a17321fc85c84a9160d42e685c959b239a21caacdcd1b2c1a42e4acd925b1522390c4388f7d27be3f1c8d59413291e453c98993a523a24dd48ea8ed91a1e43f443c808506ea21fc9158e9110e65444a89887910fe2f848df925d10f62fd48c493ef25d2453c9d2960d2a123a44a89951110f646245fa887f10e6497443c847f23aa3b6468790fd010a0dd45f0868f2b46527cae89161292a3d5c98894572142465c74283a502a2114c88c8d6b21b63c0a974c86f2b7254f4704522b90fa45ac88c93a924564c4c9d28e91229e21e41ba887f21fa45ac88c93a9154a2a8c43981d325d24754a8895131db2343c04295b92a560e5443d9591289e45840a884532a7a4c1c7db8eab1c1a3c548d8834b068e1aec7a3888b0c6a095496890a0a45721bc347922b293e153c69d907b214e35c443d8f150d763bca85cceed10f242e484c8ffd1ef942e668d92bd2a1258345f090b910f63a4cb1093fd23763f1c8d594131f7e48bc8168e87218a583495e950917c24ff491792fd1c6e3efc439957118be51e47768e91229e4e9443c8ffd10fe12a487e808506ea575c960802f27ce52bc832547990ee51e47e88c71265955c6b0692bd2a122f849fe922f25fa55c4a8493d117ea2ffc9788c0b181a4b8c3c3929118e2583a743cd1b1dda3a4c8dd8e8710fe21cc25490b921fa2f8443c88711ffa21f462f95df058e4854a4790aea1333df443e948f10fe12a49d2909914fa45ac43d944f2b22458476c92e7274a3a44776914f10f656448b5944f1db2343c87e88792ade4c347008d91032e34ec9a452e7a5ce3a449d2909914fa3b6443f8f3b1e562a4431995b729014b9e9738a9129013df69d28e91229e29ec4388ed910fe21cc54884a91efa516486b8a09140e27cc347826320fa537443d95d10bc2178c8b08ee523ea58942b38f30a1333a448a793a504a221fc4398a91095205c47be94591412281c131948f274a453c748887b0d1e3b6487e8879010a0dd443f90992c4a37da749c87f15223a4c254948f1d79577e68d950910ee3f445c78fc72c42504caef8f1ea17321ec85c8f411d2e29ec438887f09522a4485293a5152243f443f82c7291e45acac8944f25a63e3c84b50a590ee4294a47914f26264e9487e887906ea21fc8b595912232425c7c793a89e8321bc3e38d1b229e3a5c53d887118e2281c74796211e824c4412593a510de3b646ca85e1291e52527a0d2bd1a36453cb0695091d223bb49d28a7b24b643845038e8f23562f8443f915d1f7e40b4437852d0d1e21c487e8879010a0dd47a08fe725b600bc6848d0b1a0e21dca2988051d3a4bf47618e37041e08149168fe3206a317c8ff93b3240a4ad285cd0b91dda453c748887910fa3ff453d887108fe0dd443f886f140e0e944398a91095205442298d6b1d6a468486e89f3291e568a85cc87d10e63a4443f88792b7246fca9e90b89d6b3a44776914f027a3ad4aa14f8fa62219fc8a78eed21fa21e404283751f1e433a84bceed274a3a448b08ed9292a425c80e90cf0a8e49543198d271e5541969d2887f05b221bc4388ed921fa4294439818520ca3dac7d885e1291e525296dd3a5229e3f9c437868f10e23b64687887f25b6365470a85e11e7612a4a4795291ead3656437887f0952523c98652dba74a21bc438887722be4b6c9d293131dda453c748887f10e212a4548880510de14b43478a0714f6343c87e8879010a0dd470a85e11b2a3cec2dd8ea5206e53746d893a913e64374a14945f1d1a1aec81c8ef326a14b6ea4792da9d2f453c9d290fd10f202141ba82511d2e)) (q (ReplayFast.packedGroup 2 0x4384873960d1f8e57446eb560dac1a4af485c9413276a5112ae7cc71229e3bb45ef8b071412346c95e90b92b9e4384873887d1dfa31848468a7b22ba3974a3693191d89453e439914f1d2242e47478a09140e4e948d8877d25f54e969d28d1b1d2242e48a7845310fa0e947478a090f8e4bdc0a891c51dda) (ReplayFast.packedGroup 1 0x346c85c948f1bea45aa68dc87b1a3612a443f4d1b90fe21cc68d90b92b9e21f477e8c712732453c7768bdf160e31848468a7b24b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000008000008040000000000008000080084000000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000008000008040000000000008000080084000000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000008000008040000000000008000080084000000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 86, 91, 103, 123, 174, 183, 207, 230, 234] 0x44000008000008040000000000008000080084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

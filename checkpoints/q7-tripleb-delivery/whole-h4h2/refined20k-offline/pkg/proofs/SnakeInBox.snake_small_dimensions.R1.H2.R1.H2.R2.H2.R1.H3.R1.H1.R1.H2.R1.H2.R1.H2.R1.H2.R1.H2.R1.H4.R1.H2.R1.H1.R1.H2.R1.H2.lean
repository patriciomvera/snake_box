import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d84f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c437851) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x18e31461883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3945686d)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43685d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x122814))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b435865) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1da3ac728e3)) (leaf 0x16a2cc51833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842e851) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1181d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13e26c4b88f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x15226444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x124818))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xde19c27847)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba344668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c72869)) (.fork (leaf 0x16625449883) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1121d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x14622c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1b432863) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b235c63857)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1942682d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239452865)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x11a804)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 39 1 2 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe61ac32863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e2644b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1111c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023846c8a1)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1722dc5a8b3)) (leaf 0x10e1b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x72064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c53867)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbcd722e2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xea1cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x134838))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1c61cc35863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x110197) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43582d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb1d5c2b6)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xd619c32863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea354698c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21e434865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x6604c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16626c49883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ca334628c3)) (.fork (leaf 0xd219c32829) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18628c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc54831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xea1a432825) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021e43a859) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x20230440841)) (.fork (leaf 0x1622b45288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10d1cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x85)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10e18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe619431823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23b4728cd)) (.fork (leaf 0x10f19b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10616f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1de39c638a7)) (.fork (leaf 0x11318f) (leaf 0x126645274))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233464851)) (.fork (leaf 0x1021c436851) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12681c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac31843) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb0d5a2b2)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1922a444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5a034)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfe17c2b84f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13625c49883) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23746a89d)) (.fork (leaf 0x14624c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1021e43b839) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec5588b) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1b42682d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4d62234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235462895)) (.fork (leaf 0xf21dc2b837) (leaf 0x130830))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d639c728e3)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd219c32863)) (.fork (leaf 0x15e2ac5382f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x79072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x11018f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xee1cc31833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x105163) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d638c5586b)) (.fork (leaf 0x117197) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43282d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xce19431843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ea35469855)) (.fork (leaf 0x102175) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1d21a432829) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023846f8d9)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1de3ac578ab)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf61cc3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da3346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1021842f851) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d239c64869)) (.fork (leaf 0x1a62cc49883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10f1d3)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1111a7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3945a875)) (.fork (leaf 0x1be2844f88f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x15224444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d436865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69857)) (.fork (leaf 0x1021e434859) (leaf 0x132834))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1181cb)) (.fork (leaf 0xe21bc2782f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x87)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11718d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec5589b)) (.fork (leaf 0xd619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce19c31827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744d88d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43a86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x15e29c4782f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x10c15d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d81f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c437831) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1c61cc33863) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16e27c4b817) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc2b837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac738e3)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e821) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x10e1f5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3746689d)) (.fork (leaf 0x19226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1d432825) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba16c2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1a23346588d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x5702e)) (.fork (leaf 0x1662ac51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c718a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0xe21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x18622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca19431845) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1722644b889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d63346588b)) (.fork (leaf 0x1da1b43284d) (leaf 0x12a824))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4561234)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1181c5)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xee1bc34867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3344684d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x73066)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x10d18f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbd5732e4)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233448851)) (.fork (leaf 0xf61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3783f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d638c6586b)) (.fork (leaf 0x114197) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1622b41882d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d234464889)) (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe619c32863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21a432849) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846f8dd)) (.fork (leaf 0x15623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1622bc568ab)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x13e2744d81b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6704e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45a839)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a626c49883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1101a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13224444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b22644a889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be35c69897)) (.fork (leaf 0x1021e43a839) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba15426845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x10f1cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b45582b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1da3ac668cb)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce19c31847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x10c16f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x12223c46889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x10215d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a899)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x19631c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac718ab)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb155b2b4)) (leaf 0x1722d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f62f45d89b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16a2744c895) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba35469895)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1ec3983b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x5b036)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1722d454839)) (.fork (leaf 0xbe15c2781f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x18624c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc56831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xea1b434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422644a889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021e43a869) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x1da1b42682d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xe619431843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf616c1d81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x118a2f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1f61ec3583b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x11218f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c728a9)) (.fork (leaf 0x13625449883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a0380688ce19832048050)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646a859)) (.fork (leaf 0x12622c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd219431825) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63897)) (.fork (leaf 0x106a0b) (leaf 0x105603262))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b43282d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xce19431823) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x10f1c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x128820))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023846f8a1)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63ac5d8ab)) (leaf 0x360300588ae1582a048030))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3346284d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c638a7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e859) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1d239c54869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1111d3)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde13c1780f)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea19422825) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b22844c889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2944682d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a2334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1c629451883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee1cc33837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae15429843) (leaf 0x15a29416825)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822844f89d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639471863)) (.fork (leaf 0x15a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1d239c728e3)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3946686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437869) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e1a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b9c29f809104050fbe29f85410ff50fae082810705210f862a1850e879f244c48a828c879b143c1abc35906ae0a2213bcaed127e09dc4a142d195de0b44189434b869a0d2c14443cb9f2e3e9a181c3031bd50f261818de8878f0c0c6f343c5860637921e0c3031bc50b1e1638cfc877f0b1c67d43bb858e33e21dcc2c719ed0ede1638cf4828b05146774399828a33b21cac14519d50e4e0a28ce8872305146734147828e33421c6c147199d0e2e0a38ccc8713051c6654387828e33221c2c00b19810e0617c8c6a86ff0be4634437d85f2319a1bdc2f918c90dc61738c4885e30bc461c436f85e230da179c2f318550bee1798c2885bf306c17d82df18190d9e17d8c0886cb2b64455435b95b21bf21a4cad90df50d1656e85f0867f2b742f7432995ba17aa193c3ef15dd0a7e14f88a915e10c6e04b841701ed0c4e1f283d2861f0d4c144430d85660c72185c7930dde1daa184cdfd1bfe0ad615a8aea8607377c0008de08603334c37b8cd485ff200c402880710120a5c483890916010bd61f983d685d706b4571402981ee00a407e42e9950e2b8c02b8aea85cb310462182d78c5e2b920a3ccc5056e331a0a2cce319ca050e0a187130e2a2b9c0a38af282872b8c0a1814515ce1c5c57942cd99a62cfc66a42cb99fe34040b5c16b02ea2b8439d8ae2858f33c415d8cf281e732c46578b39190903c60788c9a8017002c6558c9b025a002c17b82f9195603cc62d8c6b18fa002c17c82e7195603cc6568c911926321463c8c6905fe3162096cc6f166a31c2079cc9b18a22c9c629400b860203cc17c8c6d05ee317c17a8c4f05e230fc09682cb059a0b5c17282c700163e947d18bce8017002c5ee42c7858e2faa172c2e917e90b5e1728c02859b0b5c60942cb8596308a096c2eb186103ce17c82f705ce0bc41798c81190631bc6388c6b18b631746288c4b187230ac07982df059a302c6068c0717f604b45fc40f398363054079430185f20bdc1738c95192e321417e8c7d18d6317417fcc4918822c8462142fd990a31bc5978c7085f70bec5fb829917f10bee1668bfa85f3318415c8c6285ef0b9c17a8c4c85cf0bdc17c82e705be0b3460e8c1f182e302c6068c0717f604a45fc42f985e630b217bc2f118750bd617a82f305d630ba17ac2f118790bce6128003184d0bc661982af18690bae16582e718410b2e16b82cb18210b5e17282d718010b9617482e517e50ba617482eb1f463e845e642eb80162f6a174c2c717d10b9e16582df181d0b2e16b82cb17fd0b5e17282d717e10b9617282e71f423e7c5e542e780162f62172c2c717cd0b7e16582cd17f90b2e16b82cb17dd0b5e16b82df1f3e3e745e442df80162f5a16bc2c717c90b361658bed059a0b5c7cd8f9917890b5e0058bd2859b0b1c5f042cb85960b347ce8f9b178d0b360058bd485972f8c163cadb17bd002e56b8bd0801300245c1800a858700245c0800a858300245bf800a857f00245be800a857b00245b9800a800f00245ac800a800b00145888006857700145878006857300145868006800700145858006800300045848002856f00045838002855f00045828002853300045818002852f2b7456c8afc85232b6c56b8afa851b2b6456e8af885132b5c56d8af6850f2b440054285957e002a141cabd00150a064d8800a84ff2334003427d9196001a13dc8c9000d09e6463800684ef231400342739186001a138c8c1000d098645f800684a322f400342459176001a119c88f000508c644680028457222c00142259112000a111c8870005087e4408002843321f4005421790f6002a10ac8790015084e398800684231cbc003420d8e5a001a102c72b000d07fe394800683fb1c9c00341f98e4a001a0f9c723000d07c6390800683bf1c7c00341db8dbe000a0ecc6d90005075e330800683a7197c00341d18cba001a0e6c65b000d072e32c8006838f195c00341c58caa001a0d5c653000d069e3288006834b193c00341a38c36000a0cdc6190005066630b80028323185400141818c26000a0bfc60f000505f6306800682f7182c00341798c12001a0bbc607000d05be302800682b3180c00341578c02001a0aac5ff000d054e2fe800682a317ec003414f8b6e000a0a6c5b50005052e2d98002829316bc001412d8b52000a094c5a70005049600385a50009048e00385a30009048600385a10009047e003859f00090476003859d0009046e003859b0009046600185990001045e0018595000103d60018593000102f60018591000102c6001858f000102be2c58008815b161c00440ab8b0a0022054c5810011029e2ab8008814b154c00440a389fe0022050c4fd0011027e2118008813b107c004409b8576001203ec2b9000901ee143800080f309dc0044077829a001203ac14b000901ce092800080e3047c000406f823a0002036c11b000101ae057800480d302b40024067814e0012032c0a30009018e050800480c301e4000405f80ea000202ec06f0009016e0368004808301a4002403f80ca0012015c063000900a602f8004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x322409682f2817731bc05d8c708c0b09741204185830a2b82301caf30a922bcc0a082fc8c03033406482888bff212c316868c87e70fcc22d45fd95c604d40dd81b68bf734d43cb8d368beb26144c68b0086432bac18e8321054e016c14845f1950e17be52f8bbb14ad16762ce8c1886fb0df465145938b263daa2f6c5931ed117ae1be8ca485cb0b9462245898b1231522f3cae7012e09ac10145dd95da228c4ce893e8bb72b9431585c88bb31e2457145d791f22ba22e4cae5100e1f7a2dfcf471e9216fc2778af28b872bb41f683f315d2228c4a345bf9e8e2a247a445bd9ca60ccc72a45bb857218ac4c886628b7336244058d8a8b6f1e7c0ee8297000a0a422dacdc504d2370a2d9cd971b3236246c58d7d16aa35d22d8c099012a16be3fa8ae687a32bbc1e88b2d07b516b60678571048106d60da8ae28b57218c57145a9867a0f5a2d3c3d716c60f422d2c97312de2c022d1c917083b107457a440195de0f7c20083da8b43234c2e388f68b3f1cfc3a2828c8917091c11b43af83de07b4144438595c61c44280437f95d205640bd88f486470c8c57543718ea61d54146433b89162bca17ec4ed0ac10be614c85ba85ef1d3c3a4828c85cf0e6c74842cd95ca1f8c5d187de80f71bb43ed407380e601ec14442c795ce1c2440287f8828f03ec5928100828b29b44df856681e30ebc1d58afe81df394c19d8e5480170b342cf82c7028a0bc4670814706fe0dc400582e705ee0be46608caf198631bc17e80ef18e232c433d8c4281df312462e80f118de32bc62880ee81e331ac62c8c6918fe32440788ca686e30dc463c838501e632321bfc38501e60dfc6488ca90016330a2cfc2cb1a150b3668f8d1d0b3e34341668d0e8b3f0bc466e8399077e0e361658d0885e30e342cf837d19520bc41bf8c928b3f32fc1be8ca3193632f46588b3b195d0df61788c8f191a0bf4179c2df18e90bc616f837118f50b7e1be859f0b420bc4179859d05bd16861728c468b3f162462b459d982a016460b459b9ba2001c6e945999c160014706459795d6386457782dd1c35106676d84191db916562cb859515e23cfc53f8f3c8b2f2ba42cb859515e23cf45408f3e8b2f2b8479e84d71e7d165679e84d31e7d164e57a8f670a4e3d922c8cf8705863e221c0cf8f00123e421bfc37118fe0e042c482f718b50dc61bf859105ca0dc22c8c58918b1080e1018ae68b1f2b9c38888630ff9162e57181bf009610822c4cc510132314a0d8ccaf196206b636986cd052d01d657181ad00ea06c22c3c99913262c022c2c5270a310a4e00082cf05260a2a2c0c7e115c9129679084a51e4515fe5378a5c8afb1994333828c885329b452e41f388520a320efcae503e6077c3ee457b927a2bb22bbc7d915c915a6571850103e21e2a047c08f05210c3e1a7830e8acf29645d68a608a4f149c2ab8af08a2b145457a409b873a026c1d145618566121a2aec9bb137a0a322adc76715c115661b08aee8aaf2a7457245558d7a0a5a24bc49709320a422a9c447088a0a222a8c90512160a5a2a7c93f15d915164eb8af08a831b3c3688b008a6b283c5058a09141a0a5c36486cb160114be7908a111e4514b64c58991052d14ae3cd8b008a1729b44688a5889a7134c53b8ae88a031e1c57144c384c6057411f449f8682127a02cc05915d5117636a86d716011166311868880832b8c57584c309ce120c18e81ad00fa01d4148402380462bd42b88aee807f3db42a68f6e806b1c445794033968206ca018c9c313820a32017c32115d5009e69d8d50804b0f545764023804a008c013802f006a00cc0188ae10a0200fc02080ff15d2117422c845f07aa2b943168aec8a0f227414b4505928e2bb2281c42b09791406575840715dd13fe45c828c89fb12a457f44fb95c606dc5a18420864b240419244f99ea20afc7a944f7969e08da229c1c508a512c612d846487673a941d98ea6871f3c847918a1d143e0a5a192c6c11365010601384b10082008c1928025071e118227ac297113a251a275caf515ce1c443fb8ab509c70d0428a44e1964603ea1eacaef07aa2d9c1e844df8e72297226cce771d19135677382bd1dd113067b884c089a3098c07d44cb95de0d441e844c98876143a263cb690a2d13163ff8ae689872bac273832088fb11f47bd44c188fa3de225fca0b14122c0220cc41915d512f629285188973280c57944b195d6101c57744af95c2213c25842a1854212ba25bc8050ffd12c63a181fc895f229c57841fd95c21d9c0fe87648947101c57544a18cca187a24fc5250a250f4e1e98aee893b1eec3724475956211d2241cae309ce108223fcf2109363c8a23ecf7505823dda23ac7110fe911ce3878af288e32dac1e9445188a22bba0d1c1a3051911960f28234836f06dc571446383a207fc14b446187a22bba22fc68917321a1a22ec9a508b70f54577445990aa2b9222bcae10eca2eac3b1445583a6114e13f829688a3266c4d28aed067a0f62204c40915d911362b88af4864b0c94575444b881e2baa21acae1109e1d0c21a44498a262bd221ec89711ed10d657085cf14ea1d92219c141090d10a6571870d0f0d109615b86e90e7e1b9211fc23f16a608e2211c3b1075a0a42210c1b115c5107e215851a883b14fc28743ff92e20ffa208c35d06be0a22204c27712860ffe4ba829687f7) (ReplayFast.packedGroup 6 0xac414545038a062bd2037c12f031501b6037806d0a1d1c3657a85430a1e07ac0f482888e0306ec0df84228dff04ec30d46b7888210fc144418383062d140c246b1837606fc14846af819e102c1ee46ad88721aae292851a8aaf096c123815d048114a62ab852915e10fde338837c85c30fdc4ce8aec84670b8417182888447088c118864c844b08cc112864c853f0a7c4528ae88b6b3acc75a83b31d3239ec7424333920a0ccc574459d9d023a6a2cdce2d1c8516667168e488b2f166c2cb45959b1e368a1e0cd8f1b510e461c88d78876f358c6bc4325864a35421c9cd131a590dbe6898d2686130c242da8e5a86130c242cc8e4486130c241b78393078237d2184c3091c5d0dbe1db836f0d6236ea1dbc3b70d5e36921dbc3b70d5a36421dbc3910d5635ea1c8c3910b3a35921c8c3250b2a354a192c2cb076e34f2165c2cb072234a2165c3870596345215ec997057a0c922dbc79903aa16da24ec74713720adc38686ed09391ace43b87008bf32a342fc46499572247a2c9cac90c9116465638aa28b132b1c3d84275958e1bfa043c275010d0b7e16f86b685f70b7c64f82fb0b2232da1c3c2df070e162465044f989f2164a26ac4d50d651c7678f8f2e8e373c7479747199e3e3cb238bcf1d1e591c5677e8f0e8e273bf478646fd9d960f1a37dcea31d711be67508eb88de33a8c75b46eb9d423ada372ce771d1d1b8e73c8e8c8dc3393c73246df9ca2399236ece511ccd1b6e1dd8e38860736bc18146d99b620c0a367cd871b351b2e6c28d9a8d93361c6ce46c79ab635c2005c00b1a911b160058d468d6f327c1c342df8d6e0b7c63b46b798e6322a1c0cf7f07010efe7be838087333dfc7c1438d9efa3e0a05dc0bb1a610d9e05d8d2e801702ec0058d3285e30d9c68b40bb8d6e0e341df839901760bc466f46b786ce346a35ac3671a310e067c0838088fb3dcc23e45939ec6164a359cf610b2517b67ae85ec89f33cec27c44d59e7213e21e4cf3507910f1e76c83c6878b3b5c1e244199daa135420c8ee089ab135477645b59c8216661848e2a877737ec1dd43b99bf20ee21cacdf70729165e6f9839286130f042cb85991be20c2470045998b32383a2cbc5971c390c0e6e08302871336fc1c4437b9b7a0dea2cdcdb906dd0f0635883c10b3636dc2da8dc68b37166c6ea46b19b421abe6c686ad9aee1aae6b0859d9a9e165669c83b79a4a0e461658d10870f32d417d42cb8b220b2c1db839119ae32cc1c342cb8596340a2c8cc9d0b1331cc64342e5980e0b921e5cc0505c90e061e583810b223e321c0c3811f290f2e1e585890b223e2a2c4c3811f2513e627c8f4f0b2a3d1227cc4f91eb10f261e48f4d0b2a3d0a1e4c4f91ead0f1e1e384191dc90f1e26a8ef0878b0f1420c8ee2878b135477743bb87760f141848e08878b166470b43bb8b2e38921dcc3b907760c2470343bb8b3238521dcc5971c450e561ca83b9061238121dcc5991c250e562cb8e2087270e4c1ca83091c050e562cc8e108727165c70f430386060e4c2da8dce8727166c6ee438987920e242da8dcc8713166c6ed437b878e0dec2da8dca86f7166c6ec436f878a0dbc2da8dc886df166c6eb436786ce0eec05d8cdb07290d9e1658d0685f70bec1dc83930712336217dc2cb1a090b961bd858905ca0dbc17d83670b39170e37c8ae48a5725cc4b7852b07fd112e46a844b08c10f3657a853d079914660b4848a885f0fa42e14127856e10bc095812680ff0abc059809100fd127e57a83410a4a127c5a985188d4b127c57a4541855e025403f45359412282c2a085348d470adc0b6813d024d1166336845889430abc250430b86162b82350c3a7164a0e8234fc237169208ea34acae50fc62e443f0451395ea14645a9851289c3138407f46858f162b8a28bc51715e9143e2878af48d07146457a4487890e2bca33ec7fd15cd19ee3fc8ae68ceb1f7c572466b8fba2b92332c7e315c9198e3fd8ae68cc31fdc5734007800e21fa32fc78f15c519763b68ae08cb700044484659857e2a4232bc9d915e119564ff8af28ca7281c579465194022bca160c2c11581193e00288ce8c9b27f45794583940a2bca161c2c30b050f6e1ed8aee87b30f6457743d787ae2bba323c2b90cc519164a28aec8c872504576428b80020a2a31bc09915ba191a318c94315d918be15e89b28c3f23fc574461d91fa2ba2233c46715e1186e15b8126884f0af4213438387062bb230cc2af00fd00b614c802c836706cc57142c5800a0b12237c46f15e111ae2358af088d311a4578446d88da2bc2244c48915e5123e2478af2891b123457941af835e2b8a0c6c18d15c1061e0c38ae08307060c570418983122b820c5c18b15c1185e15b86e4840f081c573420984122b9a105c20b15cd0c7e18f8aea8c2b276c578461393ba2bc2308c76915c1183e3b58ae08c1b23d4574460b8eca2b82304c9df15e1181e47b8ae88bd70b0c56545d591f62ba218ec31d15d500260048ad48b1b1f6c572451193aa2bc21c5c51115e90df6157861e85e700242c6412d95c21ce453a8768808b2bc453e85570a89010e022804315d2175457040bb871602ec65c80f3195e32c465d86c31936327c64482f318de034463840bb8bd60df464d812d0bd602ec1798c8b18e60dec2c482e506de0bec2ce8367180a2c5c603412d990a))) (q (ReplayFast.packedGroup 6 0x20361b3800a8b7f21cc68644939de6110c77a430199a6124c6698cd50b7e0c0457245bf82622b82249caf10b8633521e5c5bf15d50b9624982e50ba20f2a249cae109260b942e983ca89272ba41e5804705c90b861708aed101a124c57448cb9da20fd476748c99f0a0e02463c2f101751dde3bb8aec915f02dc0b388ae84e72ba42e385a104e6175a462c1671159230e576862b132215ea17ec2fd15e5230657a853d0a0522fe71f8e4682e705cc0ba8a5880df06ec03744c3816e130a45ec893116a196a138c2710b0522ee1f483dc91630acc20383a6906b2bb441a8ae88ff71fec57144b195ce2b8c409871109620bda096cae10f2a1ce40964425851a00c438784248f631ec457348af80a622b601b802c91572bc457482970e62227c13e861e91531af42e5877b114f2e3434546bf8d7e1b0458048a595d2240c533861e8e5f22545c6872e9143101c575458195e22b9408e81210de61cc41098580830b2ba430e861f0ba6223c0c240a995e211a423380a90495128631d84a0913721542e7845e8e5f2b94402872e912b2b9440286f30b01223e53f888e88af2b8453e86f508ad22465748a770bad223e2698af0911b175c13986069117174c2e7802d02ce2b82444cae300aa2b8c276814102e20baa185cae10e720c2a3c7c85910aa08e40ae8ae083ff16340ff867487eb1e3c4d283f515d11e3e4d08aec807700ec01641df95ca2b9c0ef878e82ef05ec0bb8686910f1c442ec408181120202138c2710c99146e28e851a910b2bbc16c8883880e0f42440ce730df73a2c74e86fa904b209430f4335866a0a423c9c53f0a350c2e57087930dde0c2c5c4865c90ff1e4c14b487d9e361c743f8887b9e523cac23f8f111e2d073e69a81cf1a6d21e60c9818c90ef2b94403862b05f519ae7428e991d5d0bee572866b173e19d216fc63b0b5d03ce16f80f305f51e8e69a87a31a6d21d6570815d007921ce69a81c31a6d0f0e75283c31d4d00f657082910d6200f40c648718a5618bc580448d95c61c1c2c182110cbd0cee579833b16c21232430cf051e2d217e04b80f69027204c57148518ffa18423fccae3070a1c443fc48479abe359a106cae315ce1c1433e820d0cbd21060d58296903f075c262452d9d4a14b475341d7838a069431841cb83ae072c31847e3914629b43d347d9912e196a3ccc2db05aa0a220f0c1e103c60a223b0c24702ba08e224acd350f3234da249cded054237ba170cded053e37ba125c495092505fe57780c515ea092c0bf8af515de031457584070fc505fe287838b0a7a150c5798ae7156a2bac3ee840708c20b6c16a8ae50a52207c57283ed15d20b841f48aed018a1a7c0bf80e50fb21f0404c863b0ec1207e571876710271c4454383850ff3055432f46fb8df616d437e8ec70e260f143fc47299006204a125caf515de031457587dd080e0fb41f4846115d20b6c16a87e105c21c34287838b15ce14f440d8ae515e62b9c5768ae90a521d14125869f15c61c44543867d0b5e201c14b881f113a1954229850484972bb4574824b048e1ca4570829714ea20d644e861f04f61412412cb890c39207e44e82610a091d1657388050e892076312828c903714f455a8af29033185c1464817840a160240ac26301ed204e4048b0090233a24407ce9d1d6502060408618901b37b414e8dee9017015439047ff95de03141f683d305a60b3c1d7446584ba1192051c0a315fd12c631f85ae82ff1a7c12582470fb22b84157819102fe0a242c6816d0dee12c430d81430b5d04b609687fd973e156a3fdca8707091f66574824b048e2b842e68a750fb213d40be88970b3e156a3fcc7171df61fc43fbcf090feb3c6479447f3881e0f423f8c4d5079211f42f6838d09820efa249c49315fd130e12384c28fdf201c14b426584ca2bfa3f1c4610fc30b6c16a83ae8fbf29d439c8a8714b51f7657783d716ca0f4a3edcd671af91f6657485cd14ea1f3e2eb8bb30ba91f06312837c8f63201c31c86628f5b2ba42e585d70eba05ec5c6868e8f5718841be47a995de03141f483d68f4f151410286088f4b08d45a3823a8f4317342eb817d0ab51e7e2e082f88f372b9c382878f900a19f23c6c21303f219f23c5c41d15e51e265748a6d0f0f228c27ac60702ee187a204caed08120ffc31584f48ef7172c35e868e8eef0ffc14b889d0c891dd65788a6d136a1d5a3b9caed11462a6c2a7477195d2173c53e86068edb266c2e787688ed71af423147698c5a215434447678e721d442458ae0808b2bc445186f500891d96576829707fe18ac322476395ce1c443208ab10b5d1d86067826301f91d7e067825d01ed14a654f852915d91d760bd81770d151d6635d86270d191d5e57887230e611c9e3938ae68bbb2bb454d85dc8e8f143c2a18ae6818702fc0618288853b0a7c14e8aec840f081c5a082088e8b1c2433e455783ca155a3a0ca6714c106365708187167a063239fc5c505f11cf63a5874705191cee20580b907b91cde3a0873d0519110e57a8443138a2bca399c6290d761a3225bcae70e1212da398caf10c12184c44f86f3052d1cbe379866a8e5b26dc4dc828c8e57226432d472995da18ac33a81d70c611c9e31a88070e4b13145d486628aaf03142ab4723941a283c14b403395c600cc210425784ae09b457f4721806e030c0af802c8e3f) (q (ReplayFast.packedGroup 6 0xd5673583551cd1126e790849b1e4513be2778aea934b19bc39f451195e21bd44518511177e15123dfc3dd07e20f8c57f46578f661efc5738af50a7e0d1c2b684c888672bcc29f84328c272bc432b8bb50c25268633886730519267e5758057081e0c724ccc1c1037a2bfa4cac62306f912265808809152a19d217ecaf305fa13b41598b750911264e577833d080e1c4a4c7cd0f07262b8469f8d4110e634841b744f789ee08e2193c32715d12636577840f0f320f52389caef05921c4a4c3c1ff052d261600083af15e9260657182f70a01252e5798711150e193247cc2e905d50d561aa8aee8e270f941ed46cf95c621bc1c246bb8c521aec347423d846e2cc411e46c98d9e1b246c48d8b1b0235d45aa8d72838f1a2c0e38688878f252c57a43bb878e0eea1cac3c70e250dee1bd839486cf0d9c6a14715817635121ddc8f90e290ee647c8f0a85c30ee417083bb1c7525be1dc8e3692bf0ee471a43c59d920f12279c0d312bd13be2778af3150e13cc57144ef89de2baa42cc85915c924b608b892c891b123457948ef933625ba037c06f15c12316577840705920f62397c72f15c91e3e425878e8fff2d4c3ff47678e9a1d9a2abc5710aad1d1e57a87bf0f661d1a3e7c7bd0c4a0fda25ecaf5136a271425e8af08b431684574466786762a822a0c8d30ccd02d602880b4893712b424d442d91de2bb2060c0c11189078e0f180d306a6150216fc2df15cd0ac63e78ae8852710b41a782b10525149e29485270a290d9614e8364810b0b5c56b808487270c041c9497f84d20974466c8cd15cd25f607f8b3101f125ee53a888c92ef033c1eb497395de033c3ee455395ea154c1c5496f8c5a25ba4b8c5cb0c3925be4518a9b129125b676383c492d3110c1c5405580aa00b24b0c0d5075d257e06a828892bb1bb430b46678bca199a4aac271052d254657a85710a2917ae54c85ea929b22dc409829692970e2c30c89468f2707943c94425884a0a324a3c43708720a22355c6ab0d5a10dc144457795ca15dc2c6492f925e2bc24a2c40f07b9250e0698618884b045c05e87b5084922b607e8b1b01fd1ad62ae8566866f1ad438940b5816a057c4564325866e24ec57f42cb85960c9401388731a41040607e8b1d020123ee757841991f63b0c20c494180ae1342103c20715cd21fe3ca887e927f1f143e1828c91c332c4657811091932bc477f8f051e361c7426a847d119213042f688e1079124f623f838f15e524ee729893b1ca90cde72a8e53066e2baa19cc33706722bfa49dc33915d524e657f84dd038210822b9caf507162db428b45298ae62bba24cc7531386295a19dc52915c904e6579849902720cea49bc7b70c7e1eaa499c16502ce0a22497c6f514de1512496c3cf0f8115de5d8857685bb0b74575492595ce35cc2dc8d7d1b25237e57085cf11bd248e1e487f791f21fda490cf29079111d623a8ae68b6736642d98d731af9247e39185828def031c48444fd9e423c8c25284fc830f2b841238186826304c437b8ae09213024c30c449b893612ac5798291143a242248ec8f91e111a8615986a09233139c175484d909a29ec2f5491181ee2cac07c43a181320df214fc3a316be0e8214ec29d053e2ba2487c8650b5d194e5798653174e194202ec09707450106571804115d62b8c02784e7005e0174241404d809a1382486c84b0c5a1a22485c0030521121e09e84869213000c14b49079172196a482cae303662c6c0da404180ae010247fca6d1155170e13582ea85a32b8409881888457025c07c41a381f6018c07b41318262170c578409b95de15b41684029919600a404d8290829f053c11581a28f73187c27a87b891fb2ba44518a6d0c3e1e243dcc27b052d079e3dc81e715cd232e082808d01f9220657a81e507c107764cd83f515da0cf41ed41d59a6a34dc0ea81dd052121f620b80970739155635d85548fe304240858afe8dfb0aec14b43cb8dfa0f2c43e46fd95e20f2c78d871d11c21fc2249c3cb1196124c7318e751cba220237dc3cb1196124c37d46db87961fc235ac8cb0df91066465841886030c0435a459785c2165a1cac2e107290ee617083b887230b8436d436786020d9a178c30105e102ee18080ba85cb0c04172839086130b9418082e1061239ba192c30105ca0c92165c30105ca0b2a1c3c30105ca0e1a079c30105ca03ca363c00b0d8d13561e584d489f30f2c27c43c987960f2238ac4930e291c4e2498712878b232c1e243c791963b341e348fb89263be247cc4931df50a86336866f05190a7e14f82a115d923de0b681710511199e333874f0e7d23d62d98d5d1acd08965798711150e0892479cae50f66088e40382cc82971f0c3e28ae310c62bcc3888223051a1cf40a5838491df190c5d9863091d702e407e42d3950e2bca167c2cf05a60a222d4caef07d216a2474c1650915169e2d38aee91c732c43618cae8cd72bb473e83b30cd523867948f2b0a5e3c4c78b48df90aa182a46ec2e506020b2c01383250bf6348a196c32d065e2bfa46dcae304b605040da48d99c7e2bac7308e6311af16f472388d59c4e38c2467ce5d1cbe16f4713859a919b19845d885ae85bf21943e282de8f731ee457248c795de0f6c3ee82d5018520361f6847188e2116a362c407067a0e722dfca6d14c1002e18086c5101a34842df88c70015) (ReplayFast.packedGroup 6 0x32404980f685f71c5c48e82a58fea1b6a126c5cb0bad02d62388aee80df2bc41a8873b07e20f8c20580b915c202d451182fb13321fc412c824d031622b4465806f007a04ac04982a505112576387895c956f02344564ab384b203ea557caaf15e11b9e37387030c2d1bfe0f486fe955f2a6c3ba43dd86a20fb406283dc955b025c4884aa98822118218bc317051510be094828c839b0fb45368a9b0bba10bc31289d303992a9e146863d8c7a1f3a552caf1114629b454d85448e3b2bcc5738ab10e221bf416f85e50f861c72551caff07e20b0a53bca7715e1207e403881e9543225c48342fb86a2102c51187be83972b9431581cb05f52a7e5798ab115c625344a54a9d8f6a1edc1464a9192ea10b241ac835052d2a3e1f584e080f308d403c823694df24d45b58a6e951b2b842e78a7503f92a2e067846a8e3b0a34018871c87c30d441f04a89914615ea539c7c514e52a065798707143e12e2259c4b315dd29fe0ac868c80f718b454d807a896712cc575493587ea0f4a385c7490e1624d253dcaf50a7a1c7c53cc3af0a1d29de3c48774896712d425980cf15ea101c2654a738c7e2652537c3f508b529463168a50949b050c098861a87ef188c31e83f6908308342c78271108216ba467ce3f15d638cc72388ce935326a4004477b95e226d453688a30ef615143ab87c90eb11a16526868f02a205bc3424a4d82a605e4342451b87fe2522024c5330a35008e011804894532bcc526828c93ff28a457945ed900e20143bb44a18f6e128211cc24304a608e2260c5ed098127c657a851d0a66145a442c51d0a422bfa38ec8b9129511ae2358aee8dc70d44442435593e227fa01fc355007e1b8a165c03f0e3909e64f882790595232601f88c8879700fc1e5449386aa00fc24948dd93e209e446e46fb807e1bea36dc03f0db51b961aa86e489b30d5426c42e584f227c417240f384f203ca013c9f1004d002e4f8800b1ab235c223ec03f08f9130601f84c094d70d547394a6993e2355a531c9f11aa929561aa8e7494a7266c2e9868894a3266c3b94a4d80621c3c3264a4b95e6172c2e28297006209c24dfc2cd137d292657a851d0a621a0a024c0490059291e57a868316a20e2a521c68901a2118251fc6690aaa1a4a51ec40f08c1118e13b846294772b8c43485e5130128e61e98b3307b528de20780cf08c128d65798707141e12e2517c6d30d0d1fbe40287ee8117022c07c4a2b8256186a514cab1129526fe33a8695067626fa513c60108c111ae20584ca814711ac05180a788ce029c2354a2395e22bd428e8683014a11ba184c9f106aa09e471f83089443177c3cf4a1d87820dea20ac41505e5286e2e6829690eb2b841238a6d111e2bc40378874807f00fc50d8af31eda2ad47b7403f807e2b9a50dcf6d0a963dba363c9f11aae1b1a2d9cd830b6528662318a158d1a2e1c348481795de034420783d486ff084c40b417b95d20dfc0bd8bbb0c39284657782dd01a211842038aea903714f440d894a82c71d440b18ae288c7163423186748dff04ac37f4a0b95da22744ee49f19a96079c6a648f595ce35d46c088f4930f2bd429283470715231657a83510a86190a199ce5306663952321caf5130e143a13fcaef07da27c2122c24504fe190c4628ae913362522462c8c515de2cdc4c98aea918b2bbc19e83e5118a2baa503c91d1e31281657a84310d4b2bd42a186a489bf29d426f4a038e9a17c22e8c5950b2d011e2e8804715c128061d28b29074d27fe13c85fb15c2075447082ca8ca7097406787a482d309740b48247016e15bc120427f84c209fc32949fd95de103c05c845a93e32bbc20780b907b127b62ac846093cf150c2f349e195d6139c16c831c870f0e1c13ccc6f18e20342122c24504f2194a271c54309c5277e4af8e4a93bb2bb44cd862d0af5276e3f884e093b32bbc1f489d781720f5a4eac83b1b3d274e46888d30519274604a839c93172bc45368608930f2ddc28a436986d20e9a471c7bb0f7a0a321c3c38701e6238c64d48e5950e26d452e482390b2208c11e448795e61adc15984868d471adc351476391ca239c34446178ea6185a25cc4b91772160a37ecae710de1d8a1dec3bd13161bf243ec2b30a9221f238ac37b1b26369a2e4c5c9130d04fe0958466824f04fc093437b8e2a0dea2cbc7150b2d0e2638a83888db31c5436c43038e2a0c0a184c71506111bf637e829089af223c26b8ae8854b0a94145471d9e222bcc1dc8f1907961c7478286db1e0214bc7944051819a014401649cf8a3e148c4cc49cd95ce21bc38887f78c6a2332371ce311c9a236436e8e750dc63a243758e9d066e3acc38b896d0fee1b6a46cce4d11b1272e02b8814938f19a44258844926b26f44ae48479b2e16cc2dc884688e7150c29e847315cd24c602b8146839b073449a89310f71134e26989c70886119a4e4c5e513492716579864d177e195232ec86f0e22200219acf211e46287c24d40ef9ca6395407783348c1f19745c4860e937f119c098c13115c9082608f81230eed01de573825d041201dc10149b38bca1b3a080c08b020126c672985511ca926be57584ed00ae0c724d6c70f0c2d10ce57984ed0865135e26984d715e229bc57046d18da2172c34347159b6a21646d940bb8e2a02ec4d58d2a817702ec6a149ab9a6a34dc6918b4d1a41)))) (q (q (ReplayFast.packedGroup 6 0x22045738d73124a16e46d3837b12de009c68782f1017629a46ae8d6b190a0e1c4c78a631ace16cc6cf8dab07122b9401f844315e62bbc57a857106a222044928da706f625bc57385b91ae626d47808f5b1d7a1b1c36486d905c218b458d899b1e223a4479888a9094200c42a085c515f61aec1db838f0b2a165c71988d91c9a295436e86e50df6233c53540279936033c565887909461e9471389691672261c13480af162a09541318e310676148455a836f15c623647268325004e1c4452a86dd076e25fc372859503ae165c2cc8493071e1eb45198684807f2c6c577803f050e2b9c12281e515e909161438ae715ca2bcc58d8aef0dae16ea01fc03f10a621e201fc0cf1936343c17880bb0d8e29a46ae8d6b0d9232141c3898f14c6359c2d986d91b3e36ac1c482e115ca2b84277873b0ca61e945738d73124a2c5413185b915ea369c1b78ae306a20dec0138acb12de0edc71385951c62165c2cc8ae515e61cec3298ae715ea0d445658e271c62393436e88d914aa1b9420580cf07ae1e941318ae30e223af4316899b1e223a447988f5b048a1edc3b98ab5103625fc3bd82b501322a6c3e583a51e022854344836d034e172c5258e7b071e0aec01f8493078603bc575424595e6194c57380cf0f4a098c571871115ca2bd41a882690c5a266c122833b0a2a2ad4138867d0fde1f4c2e58688848b102c0678ae515e6194c5738af506a20f5c3d2826315c61c44134899b048a201c40f867d098a0db455a8a08848b2b94579865315ce2bd41a88acb019e128c3d2826315c609a4316899b14ee2ce455a81df048a0a5c232881290f3033c57a86a715d5214e2b88af48ee718b44cd8b390a2a2bc41bb87728ef72bcc1318ae30e2209a4316899b129625fc15a8099074a0db42a781d7112e0bdc34286da8e7715c457a44a385ba128a2facaf114da17d22ddc99b115218b457a88c506a2150c5788aaf0a2a1dcc477899106ee2b24575428795ca2bcc58d8aef0dae1cec57a85bb03ca0a1c3bd8af501aa214a3bdcaeb0d4f101c3f084ca850f2bc4536899b115218b43bd8b31050e285442b85f48b772c6c2778aef0dae1cec2dd8ae1019e1e9413145bb95ca2bcc57a86d715c621bc2dd81e5161e1dea2ddcae315e62b9431684a110f22bcc5718ae50c5a12844cd88a9149e0bdc44b88bd0cb62bac3f782b5080e1a9c57a88c506a22cc455785bb140121e643c8b3b06aa274c5964b3b918a2bc243ccae310de2bcc388877b10f21a9a587cacd15d61f8424a80d5099521e61388749956a2ce22ddc6350b751a9e571886f15e61c444cd88a90ef62ce455a89cd119a160c14b82110bb21a9a39dcaef0dae2bd439d81ef03da033c235879915d51cee57084ef16362b9457786d7133622a439d80cf0f4a098a39dcaf315ea17bc31684a10dae2b8c3a482f713a6000445e873b15d6101c43c81ed0fc22c3a43ccaf115c621bc579871115ea0d444628643156a23342c189cd052e084435385d88daf15c457a46d595ca18b436a86d709131224572421b95c2057410d887888e72bcc2aa8a4b117a11cc1464b3995ea0d443214a0981320e8a429caeb0fc212522fac62d13362bc44518a9b11de18245048535142a1a3c42985cb0bea2aba59bc2bb01dd2cd63f786d10e51192e3f7867c88cb2bcc5718af502c6033c2b8846515ce1c441a8874f0c861e9411b8ab504d22164466858304e2285434481a70b961fbc14b867d04221edc2ec863700b20cfc2fcc5f90c952cce35f8a148ef7266c454862d15e22abc54d877b0e4d2cc65788aaf03a623ba597caf50a4a0e2c4a3808312112cb653688e48dff251c37f4b2b926608da594c15b0dfd2c9e13580f680e72bd41a888c50e1a07ac0394b2595ea07942b8864293af102c4eb4b2395c21d340b18ae3031a064c12043dd880e0b241ee4b2181a2102c2d3434580b20d1258ec24304812c6e57a8b1b15ea15c45774b1b95de0d445748acb95962bba4aec947130d12560f781ed075e251c58d43558f6a2572013cc851a1e1254013800506a92c6e1ab87f494ff29fc344412f825e028a57dcd0f15c22b8c691887315f5122e062848a96330b744418aea962f0f8c4cc818c8abb15745304adf88162b7a054c3df01511c7e38f84f281e30cf407883a6962b348c0d48d209623110421f8b0f89e6132a457c2db115d2c3617b85ee96172bbc300846a9613094c57f4b079b560e22251c4a309952c1669f8a6296070b3c38f4495990a343c570802704f212540d8435986b22b7a4e8c35913a12bf672e8a6a956f09ac18d480d8592203201ec03d07d62ada57dc36f004d2be616e8af795de0d44441c88315dd0b7616e8aee95bf024c1ce4a6194ba2ebc5304adb94da26d439d8baf14b92b6615789d295af04ec2f34ad58c022422569c0271ad1134e2f784d314b516fe2df8a6109ae119a568c027076d023e19e8423011d2b3e0a58a56959b101c57543bd9d4a3a9c1e183bc9597102c06785a6877b26441de41f395c60bdc0f94ac995de101c1ed831114012b1e4678a6a9583228c4c54abf8ff21b6a55ece911b02211c6d5838912be35f46c986df1c96369c730837b14aa38c43728e4709252aee00281b090832b8c4208af2811f0e9c1d182a7011d2ae66d3837a80ef025c03b47f585560a2a39dc9b50b7d1b6e246895488e3) (q (ReplayFast.packedGroup 6 0x64c129818b110a04ac1f188c685a3251c3cc872084732b9c5798ae51636086c0138aef06a22c6427780e115b62b8c3a68a0314b6135c11f8aeb15e62b9c571874d09de218c1c2805910262b34570844315ce1c4443187b315e20d4411c896916721d2429080ab0b5e163c04c87ef12fa0014097423f93822b8c388817f147600c2097caf10212042c09783ea84471fc407d421b95de15c457a419b85b61bfc3cc403d95ca2b847908f23094a287c25484ab095a1fc401e88ad10b22c4c046849b0d62201c168869482ff18ec3e74167818a1a9a070c02715de03145798ae109de03840b384431382270c57a83510ae222042618ae715c61c440bf81e7033608fc3d2417f95e62bd4221857106a22c644da8af1018a05fc13487a504722baa0b3cae50c5a2b84013824715de031458d8af309de214c10d81e7091623a43d2869f02c6059c1348ae3061e2c645968af115d60df4229421b95c22bbc0138853048e031410d84f702ca059c187837d15d5086e5708af316362bbc013885301c21a0412380c515ce2bd41a882231632118c34f876103de09a410d8037128e05fa231cb1b15c22bcc577802710a62b9c57a80e10d02088c062846304d21e9411c8aea88c72bcc5738ae30e222b9458d84ef15c22bbc013885315ea0384340822308c608e4575423f84d21652070cae516362b84013824715de0314579823f088626d457a8af106a215c458c888115ce11cc0f387b7091623a43d2869f0e9200c40b1826915c6150439f8acd0e22016457588cd013225f407080e712121e643574473847e2bbc5798af50ae226d45788ae1004e031423982690f4a08e4575447395ea15c41a88b19088605fa11fcae50c5a2b84013824715de031458d8af309de214c11f81e7091623a43d2869f02c6059c1348ae3061e2c645968af108a60df4575423f95c22bbc0138853048e031411f84f702ca059c187837d15d5114e57181e7018a2bcc5738acd0e222ec43a483851026160c330848d00b21b6c04c84530c6a25f459780e1085a0cec1e3437d818a1f7444180e903c61e62111cae50c5a2bc4111899b06f908fe5728b1b09de2b845798aef004e214c57a83511632091c06284c315c611cc13487a5047e058c5968af104722baa239caf315ce2b8457a84c315c61c44239846304722baa239cae715ea266c578837d11de201c239446395ce2bcc23187490cfa201c0eb4473838a1312231c247018a122c34f81630ff10df61a88b1915e22abc3c483dd15d508e63f088af0929075e579874512a9065e3a9837113a61f620a6c33b0a4a118a01fc7ef0fd21f9c1384027804e2c6c57984ef007e210c337883f0cda091201fcae5004e212c3168b1b13362bbc5798ae109de17fc52986890b961714598814d088627040188af511c60df41a885710132069c01f8881045a089c110822f15ce0634250840b01ee03f402c819702222b8c2db8863110d05365728af31636009c4cd85ff109618b434485cb16622bbc57a8571029a0794462414d95ca009c425862d1636266c34484ef15de2bd42b8814d019e17fc2e585c514a6075c3538aea83af2b945798ae70f6613bc57a8571019e0d442258a6109ae102c598884b15c22ce40558531156a0f5c11c8ae715e613bc134821d04c62c8c0eb8ae28473077c0ae85ad049208e44cc8197013e134211cc2d10d2a1fbc13888bd0e1e1fb411c4245806217ba11cc9950519077e5738af315c61d3443181d78e2221020a6cae515ea2bcc4cd85ff109618b434485cb16621b5c0a681e511890536572899b0bfe212c3ac8af30c5a1a242e58b3115ce1ecc57a8865029a08bc3538aea829b0d445728ae7094217142e58af3167200fc55a843708721d1423984f3094500fe1c589870676118a013caef15e62b9457084ef004e034401f8443136a27044e18af515e20d442b8888110f22b9c3d28b3904d2098c55a8ae30e2225fc0c88594807f009c5728b1b15de2b84277814d004e2c6c577803f0dae034457a86a715d500fe5708d0f05e202ec3638a691aba35ac3648c85070e263c5318d670b661b646cf8dab07120b842778ae515e61b5c06887a504d23af46cf8d5d1ace18b44cd8f111e622bd47ad8351094600fc57a835101a2150c3b987dd15d500fe5738d7303be16e40eb833b153614547808ab5007e11943da857d112e196c5758e3f080e132c2d383071c4e394c55e8f23071e27bc3fb41df81a22bd425183510f4a02bc1348ae50c5a266c57984ef15ce075c0ef87b5176215f444b865b0a9e252457582b516e2101c3ee83a7074a0f7c1bb83e70a6202642758ae302ba08e412241df95ce2b943168af30e4e2abc59c8ab503be00fc14b414d90a621e420580d10f4a194c57a835107ae1dcc5798ae704c62b8c3888af504d20344316899b156a206c138897f056a02640c883a506da053433e87b50b2a03d444b86770c8a19e40e285930c6d16561468149130105360c888070fde18dc3fc8593029a19e433b44658e4e0a1e3a28296848b137457f41d78f4a09a42e5845f10b208dc34f8163102500fe5798271117a1c3c2be40279d7a343c17880bb0d8e29a46ae8d6b0d9232141c3898f14c6359c2d986d91b3e36ac1c482e115ca18b458d899b15de3c445798e9115c213bc798803f088626d457a8f5b15e23c041a885711492) (ReplayFast.packedGroup 6 0x195450b80368337296c26b8a7114ce2b94425862d121a17fc25485c511da2b9c47181e50ae226fc4228987043221ac27b411595de266c425862d121a17fc52985c5022a2704018848b11c61eac31e8ae70132103c3af411595b62bc424c8aef140617bc55083b702c6238c1578a730f5618f45738099033604522aec8d311a22bbc4cd884b0c5a24342ff88e314a6172c59885930062122c3d5863d15ce02642ae459391a6234447182dd15de280c2f7816306e20abc53987ab0c7a2b9c04c81148abb103c3af411584b6103c02885fd01f2022c2528947022a2ca414882890a1b0a8c14544f78b4a1912275c63f0f8112ae5798ab1095509fe16483ed04fe2dbc4fe44d18ae203141ee8240899f0d4458584370515022e088808a8987269c39444ab94e628a2168cae71562218c16844a586be1292254c86304071ecc42240658406019410544a58822251c59444a18c661f0224dcaef06a2275a1bdcae315ce2ac4431871106f62332189c31315e912566c98a1c82ff2bbc1a3817e86272bbc574822683bf0d1c18941d183ca09742d6414b95e62b8c3a68ae710c6204c3fd82f50e222ac40ef86db0f86052c49f86390c520a8452b81290cc220840e8869089272bcc571874d15ce218c40981df10762b3a239caf114da228c2a2430795ea2b84183815d15de15c413180cf08e608d2246c61d17761832245c9370d121714018447395d6033c2b886a688df1c3c1db446995ce1c3c3da867a88cf251c1c544638a4a15ca229c48d153d113e31f897e87bb15c40f687e1078310441e842a58e2e0a921dbc9d315420a321cec99b14e20e721dac947148d0e8651a83ff11dd0d2e57a8525148e0d2c233439d90ae17aa1a5c12b06950df61a38712860f0c1c0138aef15ea15c41a88ae106fa110c4408ae715e62b9457180cf0e22266c316839d0d4e2baa1cec0cf15ea15c41a8844311022b9c5588ae5136a2bc44b487a5130e0cec4bf89570c610df657a857115c62bcc20580cf06222b9c55887111296132c4b58aeb0fc21e944bf8ae4862315c4188437b8c7e16521acc10d028d0c1e57a830715dd0c460f28652860f089c57442f595e62ac445c89c112950b865738ab10c8221bc168c71111990b1652a881112d906260c58b1303110b0e72f8a6a849f29b43a9875513a6157211fc2c9110508e62b883dc844f0d442b88aca843724cc302419795de0cf40bfc3e507b1059e4068aee80770b3c01d402795ea2bbc0138aeb06a214f4458817f15ca059c2b883510a7a143c3f081ed0e3e1a9a0bfcae902fe15c41648407162105fe2b882c906a2101c2d380d514f5059e2158af114a22dc447740e1882e0d6201bcaf108de2cf4234402795ea00dc2a18aef004e086c2778af3163603841a88b1915b62c945784061867614942a7403d8f322bda01bcaef11422b940708b1b15de009c10d8037007a0d4406283d707c62bac57984ef06a22c6456d8af115c213c426e806f048e05740b38b39048214c4584403d975e2b9c3d984ef15e60d4458c8adb15e22b8c566886307a20e14409803d01720bd42d38197146205fc5738acd06a202e42d382f513b22b8c431838500b2189411380610e91089e5738ae310c61ecc106858f100e1fbc44e87b90c8905fe018812915d622340bf87ef0b1d065e2778baf15ce2bcc566835116322b6c57883d115c6218c40987110f662104575817f95ce1f843a4406195ce1ecc312822710860e84488403d95ce2bcc5718863102613bc1c28711159a1ecc0bf8727047e179457581d706222ad43a4839d00c202643cc84c5056e1fbc45e828c806f2c6c577802701c2086c1a88ae109de2bcc58c8adb15e201bc11c8037007a102c2218a4915d6020605c84f109ba2c7c3f880fb04b22bfc1f187dc80df133c2908080807b343c17880bb0d8e29a46ae8d6b0d9235cc6c08ae515ce16e46cb86d9006e326c079898f14c6359c4928dad07120b8411c8af3163603845018afb076e0f041bd896f15d613bc58d821b004e2bbc1a88b1901c2298426b85ef15c2058c05c840b15e63d6c56d8af11e223a4427884dd163e00f405c840b06a22ddc02182af0126065c45682b515be14c404087f0807b01bc164830705b60b547138e531c7e38c436f8e4b11b2391c52a86e5049e298426b8ae10bde058c57287b315b63c045788f31055e0a2409585bf0a4200f475e8492849f0dc41238985030f098c120408187e2093c161404388720b4201bc23915ce2bcc5728b1b0436009c5778351163213bc07084990f662b6c5788ae110ca05fc01b8443138200c452489a106e205741238a5b018a2bac26b829915ce0d4458c8ae1080e13c426e81670e9209040c98253030e062c3df804302560b5417c82890bbe0204232800510e900de0708af3047213bc58d821b004e2bbc1a88b1915b62bc42f78a6109ae2bac1be823915e62c6c0708ae515ce05fc27785ef15d62c7c5778407032e0ad410d802706a22c6456d8af115c210e4229802715de03845728ae702fe13bc58d85ef06e20004579821b06a22c6456d8af108722ddc5758197056a298411c85310a1a030c26e84f1080e135c5708163048e2c8c12080370326094c144818b0f7e0204227830710ea0b141da8aa288a72ce41ce806105a10df626e84f1080e2b840b18351018a091c0b382410716))) (q (ReplayFast.packedGroup 6 0x2ae57387c50c7e218c23a40a3860e2b8c3a68af301822bd42218aeb06262bbc08a802709de02bc2bc8a31148a028c1838aef15e6030457a89b515e20454057857915d6009c15780b10f7a24b431f8ae7118a07a401e40a380620a64250812f15c61d345798ae705a22ac43d988630e220e1431c820d025209fc4a68297056209f432a40a195e227c420780b915ea12ac03780a30142143c1e880ab062a276a026c107009904be57a835111060b5438640af860e2b8c3a68af301822bd44da8af11382270c2218aeb06262bbc08a802715c213bc17c803113a60a642508a5b09ae02bc0978aef0ae22bd2097c34b025e231420780b915ea07ac0f48b5108221e64144868307e60a2c19d840906320a8c15d8a8e825f2b8c3a6886903ad02be571874d15e22bcc2778ae703e60b4455887b310c60e1406280990c7208342b88059081e0a5c03780f701fe0014057812e85f30c1c571874d15e6030457a89b508862bac5778115004e2b8427782af01621ef4496863d048e18fc573840f05f222bc57c8a5b09ae0e840f48316874302e457a8af100de028c1ae821a862f1e641e042f98ae22bd2060cae501810866387846883e72b9c5798ae30e3a1b3a0ebca2115c6122c51d85e517221c1c17c83ff11e223b432240c184322bbc0eb857915ea2bac08a83a1094a13bc579830706262bd41d08ae115de075c2bc811504320fdc57580c1092607ac46240c1822a0c1c1898aef09de009c5798af507ee2b8418b8ae310d22bbc579829905b60edc08c81f301810c5e25c81eb03d2251c3cc8411062d12e65778af3118a0fda252c4a50957103c05c835f03d601fc3ee83d101be0c5427044a5822a2bbc57a84a503d200f2252c4ef15e60c1c1898aef118a0fda250c5e10f3d028e20780b90fba190c1e883e301560c543cc84e1025604240514493963e010c59487990e42129418bc289062e0f42245cae30bca288417c856911e21022229c49d13a50fde5788adb1536274c376847287430c1c57784ef004e2bcc57a8aeb022a2b845738ab1081e091c24988af04c605741ee85ac84330c1c10c87bd15c9086657280b1055e0c1c0eb831315de15e4277802715e62bd457581150c4a24b431f8ae70172103c0cd820515e223140f4803c842b2bac5798af115f22b6a104caf31562114a102cadb0bba0b7422d41d789de0c1c18985ef106e13bc0138af3060e0c4c2f787550296280c5718aeb163e2bbc08a81d715de02e20ebcae5035b24b431e80990c7e06b4573407385aa01ca0d6c40f164d066e1a383e90fb9052e3a98755076d04561898307004e04542778af30cda19bc01883b70ea617bc41c820515ea20bc5778579056e04643348b9b01a2266c575840f15ca18b40a581f309c20864104819b0b9606b20a5c62d09de08144cd8af315ce052c558870f163e23343d88099149608540eb41ad835a1d9210cc98d03d62bbc1a3898d0fba02441bc861883e713bc02c8b1f03e5085651780fe835b23b44738a6083371a1c10481ac822b0c1c1898af30336270408a821515c90456579819b136a2bc42218307022a2bd41898aef0af2266c10c83a115ce2b94316890d0bfe172c0a68351148d0e86579819b060e0c4c4cd802714e600c42e2890d15c90866183884b15c9066e18381151076066a10ac99b121a1714471419b862613bc183821514c2299c5798adb15e204545778579158a2b0c57580270742066c15b82050432122c5724219840a299c5798ae715621c3c1388ae515e62b9c3878ab1022e2b14561899b0c5a243459a83f71495066e1d0831309de0c1c10a8a6115e62b6c0138aa1022a2bbc2bc8ac515862bac2508ae514ce135c5788af515de266c316890d0bfe172c2e288ed051a0abc0cd89bf029a086452385a5068e1912250c307042a2bcc18980271542266c5738a73051a17144868ae489172bd44cd862d121a17fc2e588ed07fe19144a483470a4a2a5452386bf08ba10dc207860109c20c541ea446995ce190448743f78c7211a20cdc4390f32066a1d0c3071052045210ac3070626085446888d311c62b9210ac4ef004e0c1c1898115042a0fdc1d08ae4840b2bcc38184b9040a185a1d0c8d311a20a3415b8af515de15e45628ac313362bcc425862d121a17d437387630b960ffc1d0864506760d1c2508a47086e122a250c8d311a20a3415b82dd15ea2bbc2bc8ae709560ad426743f795d62c7c5778a73132a0fdc5738099081e1d7a10ac8d311a208544718ae4842b052c5718aef0af22b145618aeb15c2085457244998a6a1c8c3148a148743266c34487630b96146a10ac8d311a20b7457a8aef13362bcc425862d121a17fc2fa87630b9612642e583a10c5a212c57a8aef13360abc250819b029a291c01b83470429126614682b70dce0ffc32283470a4a291c21b848b8c02112a10aca810eed066e21b8439128e1804029888a822b2bac189830715e6009c277819b163e2bd45758ae1022a2bac570855d15c9045608a8ae483370c1c1898aef13362bcc01384ef15c61d342f88443136a27045788af5033613bc5708af3060e0c4c571874d0be226d44e089c30886009c57289d314e62b9c31188d315ea2bc43a68aef13362bcc1ce884b121a17fc47187ab094207943b185cb108a15c410a886b130e1ddc2a786450e0e0cec4a789530b4a) (q (ReplayFast.packedGroup 6 0x4be1e7812e8b4f00bc03e831c84072194101434f869e169a33bc3ed0822134a137c26f05e506e635881b88427084c255878c87a7030c1e9426d84da1052132c25304c919c63d08ae88b8f171c158466190fe1e42308c7950c21196e3c38ae88c9f0ad44cf451195362bc453e85108393072414843d98c020f62323c3cf154d19164128ae88c47015c13586228c6b04dc0dc461b8c362bba319caef05b21fca312c53915fd105629c8414894b2a6c252434995e614f41a44101820a0402311c4171559186e2078a268c2f14a457a427f9b2609fa122c37104891816581828884332b9c5588218858b257c48e8e4b0589128e08e86f3094515a6203826910ca11c42b445fd84c611c22fac83f1086295a2f5c5cb0d7a1a2a237c66f08dd17a63928ae68bc3172c34545df977a2772259ce6105f1009e25980268bbb2bd4215853d08910b9657282e50b7217422ecc9b315c516fe11783288b772b8c5738af30e221fe41c0c5af070219f22d9c3290f49169e16a87f4870306ac1c0459793a6112c15b86008b271ec414b45698f322c2a201caef07c6100c1eb455d95de08cc27142b981de0ae44d8454f95de0e341a5844109e5153613480cf0f49152e2b8853d16722584194442993a610a21c0c58304e21e3414b431386260e022a2c3290719147604680fe8a37079c28741ff83fe2b92284c33b148d121e57388630f66121a253c4a70e4513de54d862b1521138e5458aee878b3abc1e24187816e061a269c0b91289133e4b78e4a858b398416241eb966e26c203fc1eb00fd07fe316884b03fd121e5738705100a121a265c357121112e639e881889572e5c26244a78c5225d44a4405d8a860172252c28d0e5a1bb42a2438995ce150c0f48ad6816702cc1c444a38f661fbc3f243bf8e2209c2183c307077d124e45b89c48917150c4e84487898a2e5c3cd447d924a2ae2237c99b0b8a24321fdc62b0c72191a1fbc48108f2143a1f5cb7907150f76164894480f72b943dd884b00f5061e123815d030d0f06079836e876f398415143a186ba0d7c2798b2a871b0d441c64399812218621c8c7b3138d0e3629e850e8713024c07f438580b217621bdce9f1d650d9e2cc82c31c7e166a1adc1eb15ce09ac1fd43558cda29ca1a5caef080e132a1a4c013001e121a19fc4a315dd0ca65778b530d4d0c660f680130d4507760ee8aee862f270c3dd86e6862b1b641c8430386060e42189c47d07310c1e23e838c85f3295437242bb94aa3a2a151ca551d110a2e1b38a68817702ec534427f9b5a0e2211fcd4114c5089e2a58af3156a1534573407380e62bd2111c95d15e9086e1a88b20842b0f74577403d807a2bba106c0d11479072e0e58aec814f029c577419b83362bba0efc1df15dd081611f8aee83e7279c573416983ca05a20ebc4e315e906b63a589c88343089c577418b88722ca2037c55f00dd05ee4dc835482b31ed4385414b94a22bb2099ca3915dd04560f38822821705640bd40c182620d6a052c059067d028602c8add0bd1020602c8328808704c41a4402795d60c1c021811509de2bcc1898af5004e234c56d8af100e615c4577402795d62b9408a84ef004e2bcc18383130102034457a804301422b844698adb0ce61d5414c80f5017a0dec42184f1163e13745778af100de103c27785ef08860294208812b02b604cc26985090c3502862b88aee80870304277830706262bbc57a8115008615e4575821500e72bbc1a8888305b601ca021c4ef004e2bcc1838313029613bc1898ae1060e04545798af5010203440608aeb055e19c40c580430bde110c0508af50ae22bba050caef048e079410d835d0141010e5788aef081e1d340b18ae304d6137458f84f1092617f407d80430abe042a0c5caeb01a226d45018ae304d62c7c18d40c181822b920a5c031029617ba060c3070102210c277802715e60c1c189808115ea04545758aef15ce1ecc060840f01a22b840c5819b034206b457084ef004e2bcc183831301022bbc57a818b022a03445758ae70f660304207819b03422bc43a6875315c604bc58f84f109ba0abc0218351014906b62f78443138627041bd8b1f09e213741a880a4834326d410285ef0c4a052a0c5caf50ae22bba097c031076d03065738ab10ce211a4018846e814f0d1c4ec40a383ca086a040cae5060e0c4c5778af3018226d408a80810af229145628baf15862bac0518b1f0886009c0538031053204bc5708af509ba13c458f844303422b9c3d98ab1144219044328469096e198c23289e313e60ffc0c541a186a20292099caf1034204cc07d810b8212042c3f881d707d5029620780b915ea2bc403787dd07c6064c28e8037014a1a0a0c9c7f115662bfa0c5c89d0c9e041e48189010e51020657a8aef01462b8408a85570101029e3de80b9035902065728ae715d6028c26e84f1163e2bcc0608af5136a2bc44e089c308860c1c1898aef022a009c57084ef0f6607cc037820d0172103c08381ad06e200c41238a5b0532135c040841102b604ac0c580a70326088a040c40f14460202106cae70f662ac457a89c113862bbc31e864110ca0dc401889d30cc6031442289a914b6288440188090fde1f443e9819b14ce161c13b41f395ea15c457741d7910a129c01b41ad816206b2083caef11a606b44e940a381462b92057c7f111d5) (ReplayFast.packedGroup 6 0x21061fa87dc889314545bd84489053058448c482584aa2c723e1caef019d170619d8572882b17042eb43cd89e2105200bcaf11336228c39985eb0f4e0a5a008c01700222bd421f83cc8dc71b8c577411387d2044a36ec6dd1c7e392a269c79909a5124e5798ab109261f0a411c7ef0bd120861aa812e83ef2bbc20780b9103907d60fa81f701ed0dbe1c3836e8863212c3168a9b0861039e0738146903f172424489831415207657787990e3a2aa240cc057081e2442289c51315d9170e57181410b852046578889f141a1822406c8990c111fce16e8aeb0fe62bba405cd2b160918263048af080ef01dc573480995ea0d1c4a847f9854e2baa136c56504d919565798651178619523fbcae90b9e25ea1a4caf309da0d223facaf50a7a10ac24f47ed90de190446647e79b02365a289caf50a7a0d04289423194ea08c23f2caf50682230209bc58b026d1cd65798af507c20d44573850f0e22089c57989b5150e160a330c7350cc105f60be87908e970b643a546938c5a1a4a3ecc05905ba0acc20384ed06391f5e11384648fa715543c347d185b2182a264c4c915e90d3657a853d06991f3e57889b50e460a5c44f898a8e131c2457947cd86a22bd23e5c135037606d21f0c3e115e91e1e425878684fb09f42ea47c18f822b8a3e4c28d11321752286c50d15c11f1642583fc8f870a5c3f7863910011cbe3d9872e8e131c245798a0f136a19423e0c4ed05d51efe57a853f06991e6e3cd8af28f6b1c440da47af93a629623a5c2dd05921d2a3d5c14303691e8e02c84ef0f0a0baa3c6ca570f1a13bc17546098c122e8c30a417b8ea605ea3d0caab10da2a144d4479f89de23e23cdca871469023e203808e8f1b1d345438a56887b266c21e47878c4e28523bdca7d0dea237a3b9c55d052d118e2318af4883f149420f434f91c21e8c55d81c8852b0a541a7460b880e0772286c5cf0c150a3e147850c8ecb2bbc0674761844e145a3acc40715d51d2e56d8ae88e8323fc57843bf877e2bca1d4c34108460ea220fc53d083d132629e84c8835719f40d585ae8e7b089c32140d7818a035c3b646798eda21543168b990cf11cee57085cf08ad1c9657889b5125d131e5708a1b0e490fee3f783ff07f60a5a020c04115d506de4e084c6836b2b8c0da8b1f036d1cde0f3841c85832a6c4048989144a0b02392cae10e7221fc428403595ce089c29e8035119907b60f68a2a8e43026446646fb95ea2bbc1a886fb15d51b9e5da861c8d77034457783d508150ff6572862711e50c9e0a188cc810f2bbc16c834a810b0c9c042808707f919ee573870f135a1f5c33e467795d6105c15989ae8ce32bd4292842b0cf5081e1a38aec82732bcc29f842b0271018e031820687d72bd41f585148a0f050c0a085ae8a0b2bb428281a50a0d134e1a384d28c8b188450a45d595d2175430f4047808e2ba2312c5310c4909e646e827915c118162e7884f0d250fe642c884b046d0a2e1458d3501760bc46878d0d169634da0e1cae315c2070c3d7434395da0d0c48d432795da0c9c1fc457d8afa2ba22b4c56915dd07360e68aec89a3134457745e7859219da187c30f0c09061632281848b3f04742f3455d8ce22b820edc1db15c1128e2b7855c8863049425143a196de0e8208cc1190b3d02c605886e685a710c4221842b05a6137a027c04f15c5084e4db86ba83f307e410944eb922a13aa1c6c38d15e913de27b8aec86fb0df4577439190ca0e4238fc4f315dd131e4898aa0869b2bd4263850e81070d3404146db85ba1b6a255cae7095619f224bc269092d1c7616d880a86ab24541aa463d922a18f218cc00f06311c36571815d11b51c2e5418740824f0b5416d81e105aa1e6449981268307060c5704585844e1612382c859109e08ea15ec979134e0af2257cae114ea173c25746e98f9a1f2450a459f95c2167c53a86e88e070f9c1ef89988afb0a344e9857d0b8a22342aa868a89cf2bac16c84e68b172b8c131858a89cf139c4cf46e98dd2237a37dcaef0aea1bea37fc40f00ae068a37dc2d90d8d17565c385d48dcf234c1b889a487b32bbc20783d88d5f1abc52d46e5968a06ba36fc84b0d161a342e586270e451ae608686b88107020c03f46db856a0c7236ccaf506a22c92154caf30d6e0aa421946d795ce1ca43d985e88d9f0cec52346c7946e2bba2b3ca6d0acd1af6113850e8d772264483451d95de03140cd448f95e6123c148413795c61ac41488137120904fe09f8af0820b041428e467b8cf62bd2357cbc314b11a0657a853d0d6e144a128c25104fa194217fc68112020bfa083cae50cea041c2e443a390b2091c344406b80d6018c1d143699ace23d46c1884686c70d8c1b446a985ba0f52353c0d108c10c9e4ce83268d472b0457844d387d2134a0e2c40f019e272a0d2c1a5038a10b2348c6ed103918a604988ac8bcf047c2e58a3e88e70244593418983122b820eac6290cf1073e221842b08e5072669a8d3703aa2b842fd8ae3039e072224bc0990d5203da1e9c84b15c9092e57381350bcd044e1e98aee809f06fc02780328097125c125804b04b2044c07d468595de0b6440b45118a222bc2340c72912060bfa33dc53f0891123e24b82a9091d19e64cd85cf0d0d08c62e7855a83b72ba44cd85cf03b6225c11841db8cda213c39b82a103b6182a118c2310c0d))))) (q (q (q (ReplayFast.packedGroup 6 0x103c084874d10c62bcc5438711015a185c5778ae911b606b4207802515ea02e40cd8aed017a204c55882f50bc60544013864d056a139c02182dd0fe62eec36d845b07e60d7c30684f109ba06a40cf83f11146064c40c80fb15e202640718475005a07d44a389f082131e44330821702de05e43ce852b15c2009c2c182851602161c18e819b15da2bcc5438ae915de161c246810910e2228c326896715e211d40c584731039010e3a68a87035a2bbc2078b2d09be29745788ae109ae010c23a80ab013212e407b8131033a06540c4404395de11cc0c581f6804f291451882b0804b2ba45778af50c2e1d9401288411336081a012caef11b602b43b28ae90b961d344318af3150e1c4405e801f05ea04240128153004e19b441384b90d0e1f54572402795d2172c3478ae4804b185c5628aef15d2236c056801f15e61c443a68863150e1e4410b811b023e198455880bd0b9604242c18285091a0a742038ac30086009c3a5802480872bc457987110236047c54388630cc22b843a6879102f2185c5628aef15d2236c056801f042e172c05e848d053a101c08e82f515ea2b0c142802715da0d9429283d50d5222cc2eb88910d6628c409f82af0972010c1e987d50d0d04265228a310bad009e3ce8b0102f21d344318af3150e1c4405e8813023a2ac417a835510e228a414689a712ce256415b8475004e11cc3cc864e817b055c0be401f95e62ac43888a8710c61d342c78801003e026420781ad0ebd02b65778af506a202f414c8aef15ea103c10a874d10c62bcc5438711035a2ba44698617017a18cc5968af115de02e43ee83f11082103c46d8af515862b1432180ad0a6607ec100853b11ba040c320801f0ce617943f88ae50d720afc26140ad95e61c4443184ab08ea1bf404c86170c8627645768aef0172100c57488d305322bcc5588711150e2bd45618ac501fe2444084810d01be02b41e3833b110a2b9415f848705fe1ca440185a50c5e259c4ad864d0a0a28c420a41ad80b2140205ecae911a602f446d8af315621c4454382f510c62bbc57a874d0c2e06b4150873f094201642078ae508de2bb4067834707aa1d2c3f08af1130e190c221838111bb07ec10080f691b71ecc57247c58f8a2b9246cc86300690e7e1cf8b6d0749233e146837113592326577856d010d230613189308a270cec54d8512917315c4443445f8d9a189c343405f85ae017c1fc845e8b3338cc2cc476b86760faa33ac6750b1a1dac50a48ad835618dc2d748a793622ba42de8aea81df03bc57542f986360be2450c23f1016343a2e9c2a3063738fc723404d881e0132029c0530635143657a85430db10e1e5708a7d0a190c861a88af480eb13bc54380750641011e2e98046847f0e1c582823f13560dba443c0cf04c608d21d4c3a915c515fe321850f15e2110c2bf487f8676145219cc3390ba908ae571805704c601d20cbc4070592065a0dfc26b045506ee0df81bb011d140602b850081c314f415980e0909f20cc41d85ae909b215439d419387c6064a17ec2fd15e503ce0798b05047e26ac1e045df95da228c54d85df02951d063a08ae88e6b0e3439a42a39cc60a8a15dce6305750be673182f8905325bc72646dd92be1b72145c28b1ad9002e145800a817702ec6b643938176002a13cc2791ad10e1e1c3839286030e1c18040f381e60e4a3f3cabf15e507361f481cc8d7f048435f454595ea1514577454f8022153c57a413d96862bac186813d0f31078600681e08227044c577454b95de152c57a41af950e06ba335c66b15d915862b08af28f430b64427479f90522b8a136c4f104d910f621e8ae888932a1c3cf441f8682107a1a9ca97109907b621c81ec806b150c01a401386a6004a0dbc44915e9046656287a081eb23440db40b181ea02c208bc117023107e60fc8ae689d71edc27546bf90fe1bbc3b7465d95d60b241864029882e00a217ec14105f900865738d730b721f9a00fc6411562197200ec01f004200741138ab1091d16ce5778571019e16ca015c02b05210b0654282c10d7d0e8e4cd85c5074521f643e8af28b43249c49585a091032b8457481c7095e1fdc14b460f8c1e2b82239c40f08e50ba619e8b20835f0ba42778ae3035e2d143cf417f95de0b240bf48798ae21472239c05708e5157e54282fe891b123457444e595de157c1f383d6827f2bc416d8799128e04fa20dc3f507ad086e10d8aee85e7139420d82f2854f0084153407780ae2ada014cae7012e097403b80288fdb110c1f045478a8e0bca080c0b704ba0402372cae309da0504176826b00ae1b92335ca9b1511170e748866a8ac314f42b0459b94f22bd2270c7ed15cd10ce57485cb02161a1a0e3c5cf038d0bbe57387b310ca1c9a02dc91f15e500ae015805b09c101ae046806b11590b0e1618e3f0b350bb6571805709da170a0c1c2ed05de060a156caf3055a10ca43ac8e3153a2bd41888ae690db226414643cb9dfe3c1446486170795004e00a801315a91a3e453868e90af102c07e47f988460a443fc83a683c307841cc485386c20e2a428cae913361fda1d4c6e505d50a9e00e82a70751213e16e82c90ace2ba218ec9a70c5d01f62778a8705d200cc18e8ae3005e01f4358430d95d6101c18648478d5e2bca422c33b0c61202e5718d210bf6202a3e5cae302ba1f2a109c8d10425) (q (ReplayFast.packedGroup 6 0xa82003c9b514da2044155855510961f4c08486e9142a1d5c4d189970c261f1c0aa8006805f0bcc2218347050a2bcc007817914da204417e80bd01a219a4337820d10820b74164802f049a2b9c0bd8ab10252164a05ecaf3050a29b44088347001e212c02c87650a3a1f74420819d050e05e4425815d14da0d1c0f2825b05020b8c121887f0a7614cc05e428795ce2ac414342fd8ef21e1424e842885e70d1c1428af3001e05e453689b510220bcc06886690cde083442082dd059209340178ae702f61f140948296805f09ac01742f3936a29b4408884b0eca1474420819d05c61b3c2c282878f620a1a171c8111432189c3ab42bf907620dc357412382461f4a100c15d0bea0714131809902a30c9c2244113850a2bcc007884b15c2045c2578a750e86274c0a88af5057e2bd42928347148e10dc21c8aeb02260b2416d826f0cd214741004113868e205c08981df04010afe5738ab10f620a5c57589d3068e077c3b288410fed08063b282008563055c4b8424d82ae0932155c11d02421d5a140c1e505010a1657a8aef0ae20a12151c26b10bd0a6e0908637096d01d61358074852b0344334807685270b243e1834a850b2bbc5748aeb05921f0c1a54007800e12fa0efc2c90ae21f0c0ef428184b61d941204279844e21fa007c82b001d09be3008473051108ce1a385250f25085e14e829b0ba9081e57888a30949030e061819a82532b9c55882c70e1218fc27f4109936a29b4408884b033a1a2c3c381090dbe04a414b8609062e21b2100c841110100be57a834705b611cc3cc802f02762bc40a3c1af0e9504d65758afd158e0ccc0a3402f95ea14941da402b89de06bc2d3802f026a00aa0bfc40f02fd07de14b8005026d070e29b841304dd065609d81ae823f133c08f41939c6207da0c4cad3069e09e20a8c15502a2156a06ec63d025d010e1db81f7099e38c471e817f1c4d0106579854905f900fe18b8296801f003c577857115e9003e4168043008229b402c82690f02003c4328ae702f22bac06e8af3136a00fc5768aef080e062457a8765010d06264198a590eca1aa2087caef080e0cf41f48b19021e231a06ec14109da0ea2020c00f10ca2b9c577850d15e1003e416805904d21e0401f8aed0086003c0bc804115de102c2388af501ba2bac536833d10661abc16e86c682c31d8c0ca410f82761e8c56d404195d62bd4577840b08e20cf40b0804113c20624464879f021e0aac06681930aa505e657086f50869003e577805904d2102c238803f15da2bc457a8aeb020e01d42b4800f075e088a0a3c1b105c904463b28460820f10dc14a40dd95d60444579407588162b9c1c4860110bd010e01f8aed15d2264c575403f909618b401f8b9d0d362194021899b142a181457a8ae115ce155c577404395ea00fc34d8b9d0c5a212c021868d15de0d445748aef0eca05e449a404395de0d44574820515d500fe100878104d2212c02c8207133620c40a98075136a2a6c451828510ce2bd406e846f068a17cc2c4814704d22bbc0fa843110b6070c316884b15362bd406e8a1510ce26d4570899b081611c41668a190fd21fac083823315860a4c36a8489042e0334140803f128e19ac0d7804300e2118a021cae315d60d4402182d50d8d08ce13481f508161fac3f4839d0eca0a4a0a3c98b011a126203acaf5106601d2046cac3073901d6100828515de0d4402c8781040e20c44cd815304d2037423783450be609d42c4807506762a640fa840b011a110c52385850eca0a4a046caef06762a64134862d1096037450a886703ea2b843b28aef06a2102c238814708d60cfc36a870b096a08cc171808d0aa50a4e316884b142a219c42d8269028e125c07386d5058e070c14b810792060a4a046c071075101d61348aef081618b442580dd142a0234433885b03ea2b8450c858d03fe070c06082b70ea6270c03a8ac3020e0a4c36a8aeb15de2bd41a88617056e010c16a80cf069501d6577840b08e2033c0ae84a300ea051a149ca671506284c32c428580b22bbc2058ae7012e1d7a03ac0750bdd09c629e842b0d05085e31687e5103d081e57481a115e90806316878104d2016457982011336081c5ce869b10ca18145738ae102820ea42768aea840f2bcc577826900b2102c2388af515d6044633b83490f310236046811101f108065778ae90f9a2b2a0fdc21b15e907de41485d2804b266c01241f58b9e266c3b6802501720d6206ec0dd0935067e0cf8ae0835314f4149859a833f1bd41c3415382a6054401240e78d9a1e1a06ec0dd01cd06760a985e0832b14d4304410f8a4606f40e0810f139e18942b182f2821f0234087840501f1064e038828883130584241417d8132205203acaeb0f3201d20bcc2c915d505be22181630976295a09fc34707ca0f72015c1a30055047e1db88d7054501a62e6812c80c701a403141099096191205ec3df07ce1c0c57f84dd084102b60108d5f06d1010657582d9008102ae3e1894080872bbc203861b0c0218a43cc402795c221443b9402590961a4a00fc8db015a00945798aef15ea185c00f8031004e0794055401f95e62a1c3888aef003e2ac413887ef15c9009e22189b500622bc41aa898715d9009630b8ac515de2ba446d801f15e62ac43888a8710c62bd4561874d023a046c08f8813017a009405c819b15da) (ReplayFast.packedGroup 6 0x2bac0cd8841011206745788297136a29b440840898a4a00241a3827080e7077c575402f95da2bbc1a380090a7e00bc2818af10e6e110c32b87bd00be05e417e8aeb0dc9017e004853f15da0d1c0f383eb0a3e148c39b847b0f660fdc0a0805915d22bac164871308020c8c206832b065e0cc41968257041601941078290805f0d1c004853f005e140c578826b01a2050402f8179089606bc56d868515d5017e0688ae902fe2baa017c0090a7e0d1c42581e5097a1d940178af10ed6017c0ef8aea80bf2ba453682430fba2baa017c42b0465002657a80090ae22bba004caf500122bcc142802f001e016402f806395d619b43378af10e5a2a6c4518aef0cd203444cd808d14da262c103800111a223240fd803300ea2b6c04b87b313ca27a433e405f8df600243348aef01a20164575840f00be0adc23585fd0f31017e0048aef0cd22bac207805f15e60a140178ae700c619b43378031011a1ecc068899b0c5a003c42580590542274c4108897011207ec23582b105b602942f9827500e617f44a3407395ce2bbc1a88aeb15c21ecc039809714da03042bb85850401025e530855f0c3d01ce16680c10d29018e336866f0b9e29d421288d1043610f202fc00915de19a4068805900650096577866901a200ca004c00915ea15c45774009850a017c573802f15e6018c57a8aeb0f66003c3e1833f15de0d44177899b02a62abc04685bf05261f7459c87490a7214c4232889d10a22294570815d001200942ff804700de091c58b40098d821a5c34e86d7158a2a14004406395ea2bac577841700be2b9c3d98285005e266c0a98af3001e01640e287c304c6250404c81f50bd22b844038aaf02ba098c1e687c3064216fc4b98b39104a090404f8531006a092449c405f95ea017c2b88aee80bf2bd40178aeb00be2bbc579828500c6155c570405f95e60a14017899b02a6212c02f8733155e2bd4577854303ca2ce2031c76d00e61442017c02f15e9017e57587c300ed00ce20582a2805f2bac01787b315ce0a54019805f0ada2bba02fc02f15da0d043a38443050a2bac019805f15e6079c3d98ae7140a150c0db8af10676016453688110556018c2aa86e3021100ce019857115dd01d65738074806700bc3dd82850f7a274c3d98ae70a86079c5758aed06822bcc007805903ae190c25e833b0a3e148c578817914da2b6c17e82ab09de2a140318007012e00cc38081c1037a2bbc102819b021e101c13683e901b6036412b8383084e0a7419c409782b62bbc0cd80bf0079018e57385430c46025c20b826b049603e415380e700c6242c3e740718eae20443eb887e805f2bac01787c31191017e3e88aee80ab09345da82b0805f00bc2b88aee805f2bac5768341050a2bcc007884b00b200bc15786210cda1f0c19f8aef080e017c573884100aa2bc453689b5102201c431d859f104501c6573805902fa04fc2f4824d0fdd0156157810711ee149420387c30cda18841a0884b014e2b8402a843903da01c42b94055880e0abc144800d0f321c7402a8621008e1144344405f880e212c3e1834103ca150c15187ed00be101c3e183410d5a1aac3cc81dd1176222c521405f95e205e4536887f0aae204433a402f95d62bb41a0828515e6003c5778407005e0344334866f05d2106c19f807700622b9c02f811314da2b6c17e817b049a028415085f70c920d0c39588bd13ea27e43254113805e19a45758aef15da1aec16d805915e2101c2fe85bf0445022608e829b0bf20292040cae710962b842578a750b9e1fdc12687ef052e17a431381a70d0d017e57580d10cd201dc5738aed05d20a14579800f02522ac43d8808114da2b6c0bd824d150a2a0c15082971132084c2ea89651202017c36b408195d62bb4579866f00620344334807715ce003c5588af10402044a02fcac306a5007e579801f140500be5758aef080e2bb41a0828515e6003c42580590f860cfc017805f02f229b44da8adb02ba0bf4277837d0b52210412681bb15ce0b14579805915d605740dd8ae702f60d043e187dd07be101c2728841069616fc2d4837d0e921d1404082ef0afa11943918005116a19540a181ed05d606cc3cc82530e020704358862501120a7a040caeb00b202042fc8264858b204408487ef0bd21a5c0be41bb8a8606ec019405f95d62bbc142884b001e1f0c2038aed06822bcc57885250b5216fc420819d12d21434573874900be1df43c2838080bf01645768aeb15de212c007802f15e21f0c1a58285067e101c2d4834110820df40ce88810a1a16fc642887305b63af47808e911c7e39f46918301072635cc57385b90d96389c6958b050176008418a8af30e921d1479883b31e223d6c11185fd05de119449e88a70fee1b8468784d906de1bac569833700bd0b0e6ae8ad084cb057420385fd115a26340a181ec80bf35f4152827f058900be576802f050a212c00787c3067e101c576834115e60164292811302ba16a42df834b0fba2104272819d12d21cf416d850d15ce04a43d88297116e252c02f83df06821cf40ae88bd12ca2ce446685390a62050c38181b3036a1374132405f9672088c1cd89430bfa017c10c842e805f00bc5784287832a1e62140c2c31d09029e2e780a710821a22121c3f507d20674171415581220dd430c412995ce2ac43a240bd936a29b418b8a0f101a))) (q (ReplayFast.packedGroup 6 0x5c5768af50a862bac3e58033005a2bac12d8ae10f961f0c03b8af503ca005c57683410a862bbc0cb84070db2155c2b8808f15d22bc443f84bd1082000c01c86a914da0aac3a0403395e6180c27688890d6e013c04a8032807319a40908122802f00b4575804115ea2bbc1a88039005a150c5708aeb03ca1b642ab857105261fb4578887f15d229b44258669002d010657980410049005e408801680e33a440384039805a2bac3e18076805b2bac0168af300e600b45798aeb00720092039caed00d72bd45778351080e14f415987c30ae216fc3ee836307d5010e4dd850a804b2bc454d8af515de0d4429e88b1080e1f0c2b882930fba11842a28ae906da0b742218a6d1146009201ccaf5005a2bcc575842b15de15c42df838c805b01ac5758af50f8600e457889b500862bbc2df840706a215c414985a9108211845748aed05ba29b43c4802c808700e457889b515d61f0c0358af5109619a457785bf06a215c4149884115d217ac536802c80732b840ae8aeb0f862bd457785bf080e0d442b88b3907ae14c429c8039048e01bc1f1899901d6063201cc06b05de2b9c43287b315ea2bbc2b88aeb0b7e1d243a288a7167214f41498e2715d21f0c1a88841080e3af468782f1072616e46b986cb1e623a44642884b0cd208fc2f580bb08ca008418a80891afa09fc36e80391a1e0bc41c98ae70b7235cc3658aeb15ea2bbc2b882931c4e321411f80bb00420c540448d7d04fe1b743d9806b10ca16fc3a4866915d21f0c1a88841109617ac23282ef127a1d144538b390a7a3c44203846105b60b741eb8ebd1eb63cc474885ff121a14b444e8047114a010c04682c115b5010e780804315ea15c459c85390a621d241a88ae102ba1f0c292870306f2088c0c683c70b6208740a187b4808739ec26c86eb066e0a9448e896d1d663a741db8e3f13bd00e65768e7d0766149426c89690dd601cc6918081092a010c74e8eb312da0eec57683b31cfa3a4471881931d3a3acc4b68039117e2bf2044cd0f190a08fc6ae8d668103343c642836f15c221cc16140718b6a01c474e40759d221be43758e9d076639ec0c94073950e0efa038c31b057501ae5758af500ae105c3e18815012601d4575841700ae1f0c40a809904c6068c570815d01562b9c57a807315da0d0457785bf034201c42728571104a2ba457883cd00d60cfc56d809f09de2a1c2c5822b127214c43fc407595e60d2457785bf0ae21e642a7407384c62b840ae8aeb0f862b9c3d98af500e62bc454d89b515de16fc0d083510ae216b4574884110b20cfc53682ab0f12176c455407395d6105c02b87c3102a026457080ab15ce01c6131815d0f86015c57a8aef0b7e0d442b88b390b5a20943ee83cd0a622364124809f127100ee6b98ae7158e2bf409a82e5024200ea036c62501e101ae205897680c715c4363405f8da61a3a02ac74d0951006e08d811d114d006600c801b01dd012e0948497058d00ee47081ea80733d6c57685c308320ee416587e5079500ce1a08423053d00be4b68f5b05f500b657382ef0f66219403840258f4e2104458865b11861d02007c0650371001e0168007001e01640198063005a19a4003802f006619b433780d115de0024007805915d6009401c882102f613b40e1840f0f6600c43168821156203d43a9870f0cf6233c2d78131013203dc12c8037085614941a387dd06e602a201ccaeb09da070c207842b01c214f41a88271056604f435087dd00d61484248809d009500de4b28957085900ce016821b15d100be016866901a22bbc02c803315cd00b657780070012212c29e8351007201cc4cd815300761ecc016802f045a088401b8af107fa2aba01dcae703ca05040f9403995de0d44004805915d200b40f383f70cb900de4cd853d0c5a10ac24f8271067616342e48131113a282c13d8184805f0e3459c84c907d6110c578833b15b627ac351402d95de0d44004853d000e18b44258059006e00bc11681ef044208bc1678a6f005a1a0435b830f067606a414e858d0e4a04c40c180b4805f0024577835100b20fdc32e402d859e00ec0168ae1008e00e43b4400795de2bb41a080090a7a003c02c802f03ce1ecc32b851b083e0fac0088ae708822bc419d80750cd2017c0398adb15d62a140618006805f2bb41a080090a7a12f4577805900da2bc401780d10cd2086c508803315d2102c57380bd14da106c40880550f8a0a5a017c06d15e22bb40178341001214f425e8aef001e016401b808115de0a4c575408195d229b40398081087611e423d8adb15d60c344fb89fb0d8a16c43cc408195e20024425838d0a2608bc121875907ad01ce3ec8aea80db2bb4004841f0b7e2baa01bc06d063100be039866d0cde0344017800f15ce1ecc55887b102522bb45778347001200c4044844b01362bbc0398aed068e0224017800f15ce1ecc55887b102520024215850308ee12042428aed01a219a404b8525068e112c336866f15ce1ecc425805915d6066c420840f01020c7c2a8803702f629b43e4403795da00dc14e8217056218744478a71014a19fc23685f3026216442bb86650506199a04dcaf102f629b4146881111320a5c304815713d6175404d8ada812f05fc575408980e62bb4577834716422ba2039c02f001e2b9c3d98ab10f6204a45768aef068e212c3b2807315d2) (q (ReplayFast.packedGroup 6 0x29b404b800f136a008c0158097004609ac02b8ae915de103c536800f136a054c576834715ca058c3a981570002022c03e82dd00c500ae35785ef05ba1d94015402395d229b40078aef008e2ba4007809715ca058c3348a6d136a054c5768aef068e103c02b826b00021b0c06781030ae21b1c048874b00461e62023c6af05ba15c43e1834a804704ec224400184d61d4c4258a1505ae18841b8824f0002112409d86010732011a007c09715d22bbc5728af309da14fc0a0800f15da2bbc04b8af30e9a0142007c40f00ae09ac3728043001e019416d815f019a008c2d380ea8087212c25481590085014629f84ed068e096c2b887c30e1a202408480510fb9025e5748a6d15da2bbc1a38ae510962b9c3e287b301fa058c5738aed15de0d1c5728097156205445738ab10f6611a42b882630d8e050c0a341518ae220b413181c50d8e02640a8874a81fb0e443b2840f04c6250437f857102ba112c42086af14b2296c5798443137626f4277876b0d7a0a8444a80fd004a07da04bcaf315de058c576874d09da025c02b83470ae2098c4b983eb09f601461ef89ce808f1e6450a8621051a000414483d900a20fd4023868e82af034433686ff13a601f207dcae70f6603ec02580e7004a0a5a046c9b50119054e3aa88d314b101f60468ae304d6298452c81af02c604ec020840f00f9006e225841d0192033435b401981b6006c73d8aed1d22036c0c98018827f0b743058aea8087010c150413d95d61f0c42040e595c2046c45c82dd02d61fdc3b940dd86ba0d7c47b88b880e33a140388e991e222bcc7808af112da281c38d80e501b904c657380f5027a2082013cae115d2266c22587050262009a09ec93f043104d657488d10879009e5748ae114ea2a3401341318d9a0752094cae706aa2bcc55885c50b962084018870f0701047e7908f2315fa12b408f406b95d210d4570806b0eb614a41a386a9014a157444040cb8ae229d4067817102da05cc208844a80a7032c0294123806217c208fca1f0571046e067840f07a90466207860107a9044e13481ac817f06c418440879e022bc45768e7b010e3a1405f8e99066e03044b680c3140e23ec38d80e59d4a3a9c1e180a91322039418340d589660be42de88d4805f3bfc01740d381a60354111410f86022282086c2630dfd00b60168af4821310342b58546820f2ba453a85a081fb03f43bf87830e42071207ec77f09c1037637888fb066e3c1438d8f171e56037207cc6b10f5500b6016857115dd006600c83bd005d00b6575802d15de2bdc06283510fc21a7c07687dc81ef3cc41e440f38e1e2332078c52508cd03be3b58612808b110c02240db899e38c403a8e47066e2bf438b807101b5030e78080c28173043442b404d81720132075c6b10c6a0a42072c0a7066a248206ec0a901b9030e78280c2805f1bac4078337005d037606e830681b702a44b680db060d03761e480a681b7248c05340c39e022bc4061887b0792029c18384f9018f1c6c063847f1e21036678280c2818f247438c40c3923a3c6a060ce9f1d6902fe74e86f8817b0e4c36540b587261b22005c00b0d9102a67ad84d4814f3d6c26040a587ea15e41eb404f809e2bb2050c031119d003600684ca813b049435f40338ade00ca04dc0f30311025e2b281c2812b031c0f0408f82ca07b2043c11f15d500b60168af480d708c4570402d810e2bc4016850d15dd00b65758097000600b4573864110ca1ecc0478aef010e2bc457088490e8615c4062809b15d229d40358af308560254575819b09da0d4457c856104e22104283833b0aba258c204409595c22b9c37788050c1e07c4262406b95d229d43a1884915ce190443287b30c7a046410c85e901ea01ac06e89d31586025204dc09b15de15c40438af106a21ffc59c409b95de0fb400180c50ae22bbc1a8839707ad025e577871d081e098c0ae824709a100b65778aeb017200b204ac2ff0b8d012e5738ab10095023e5758aed10f22bba046ca870e9a297a015c26b081e015c0154089936a29945418a60810f2bd4577857115de03140438ae907da2bac164840708b5021e57780c500062bd42ef819b15d502063d388aa80ef1364378407382be0142035c9a10405017e06f80fc809f25d431584f70cd6245c420400f80ae2b9c1358af3001e2b9c0a0835a801f0aa45738af3009e050429f84ed02b607a4007404f95e61adc156828880830b5416d826e804b172c02f4003800600945758aef0f860b6420387cd08c100ce3e18086804b000c2ba8aee800f026436b400395d6000c579800700d60094576400795ea2bcc3e1842b15de15c42a24003800e2bd457585bf15de15c40c3800715ea2bac3e185bf00062bbc11c8ae9080e0d442b887a915da14443a183d105ba29d435788330a1a0afc32182270e8a00b417788411092009a016caef06a2101c2b883d105b60b543ee88c1038a098c072809311ee1342003caeb0f86000c3a1884915ea2bbc2df840706a215c4149800708c2210457480b105ba1fdc53a85cf0d5e175c30388430eba1db40e3868915da0a5c310806b062e1bbc018828d0ede226410f81f104222bc43288017844e190a001caeb002e2bb4019800315d61f0c00b8aed15ea00b42a18a8715de065c20386d90ae22ba457886a915b500ce0358af280072b840ae802d04b6) (ReplayFast.packedGroup 6 0x11e5728ae90eda2b845718aef02ba221a00ecaef15d20004572804708de00743a6806715ce0d540918af300562bc4215838c808f2b9400e80d10002019c0158af115d201e45738aef15d21e942a6804700e901e65708a750e7201e4579833f0d5d01e6577842b0719009e5748ae515c219e4207826301ba009c4a0407595e62bbc215838c808f098c55880f50e222a1c4bf863f161a270c2ca401d80ce2b9c0008ae515d201d41aa804700ea19a4577800100ce2b9c1aa8ae515d211bc068802b003a2bc2023cae10e8629d40ed804680e32bbc0158af108560e3200ecae70f662b8c41881c5021a02640388ae302ba098c02b84ed085604dc3e0801d0a0d01c60388af280eb2b8c0688aef00022b94574807515c603443d2826280eb2b8433c840f1172098c06e894102d6009a038cab101e604ba033caef0ae22b9c0008ae515d201d43b68ae100c60154577835100562bc4321853d15e600045748ae500ea1db45708063150e2b9c38885390a62089c2038ebd0a9a00d404c89730d8e033c16e82db05aa01e473d806715e62a1c57387110eda2b844cd862d1152150434c863b0062048c50a838102c60452033c07102c624cc0b781ad002615cc4be852100ce027c042405590960152031cae515c6000c031407595de0d440158af10c8614f4579840700022b9457480d10d4e1f7416d807508de000c336803114062b8a03acae901a20cfc577835115e2190c29e8af300ea0344577835115e2190c29e8af30a7214c475e8ae715ca2ba43d2826900c600d404c819104c601e473d807102c6048c0a487fa80eb2b8453a86af02d61ce44438ae280e335cc642830115ca2b9c2dc80bd1c4e367c18187a504c6043c05d80ad160e1b7412a8f311e0208f41248d5d064a359c23e8e3110520be403a8337032601c457e8e3f1c8d01c6748807080f314941bc83c680c72bbc571815d117100ae0158aef06a201e2015caef15d215c401580cf15de0cfc031402b95ca00045738aef0ae22ba4451899b15c601ec068808d01a22b940008aef0ae22ba42ef83470fba0ddc1c583eb08862bcc07a808b00550236001833f0ee22b843d2826280f72b94571800115de2ba43b68ae100f6000c0ae88b8811705ec150407b95ca2b9c5718ae900021db4570899b1146022c577808d11462a6c4cd862d08de10c41ff894900f60f3a046c15d117100060008aee81172ba42e5810b0d1d01f657485cb0f5a1d74373407985b215b43634065909a2b82000c00115da15b416c811a80b72bc457989b50eea09e402d405186e20e42011cae10b9e21542868af108ae067c571816b11710006574802315c22b9442a8aed0682000439d873915e214943fa8af30be225a42268aee80032bbc5718ae900462bb4000857100a22bc44c380d3088600aa028cae315ca2b8442a8ae9033e05ac45c402395de00042b8865300a200042b88aed00ca2bc429280230682107c579896915d22a1c2f787391a1e058c7888f01080e0ecc7488f3115ca2b9c2a687110e92193446682b501321b141cf853907560ec41d681c91cfa367c7138c85060208fc05d80b5060602b458386dd09b21bac5728ae70b7235cc2b88aed15d2034c11b80790492357427e8d6708fa38c40c9880f072a1c5c0548313014e0f247948a07078a3a6474283670ba22b441b7802b1a4101960288aed15d215c41a0806305ba1b1a031c567028a26d41c68af280a32bbc0008ae302ba22e2011caef000215c4576834700462bc42928ae901a6261c1f5844315e601440118af10a1a2bb41a380010ae2008c578852507d62bcc3218227130e110c0698ae515d22b9c031800102ea22e2031cae30ea22eb438882f5046a2c3422740518be22b8c015404795c2045c53a87ae805715c413188b90f4a032c570402395de008c574804700022b9457480230055011e571804715e626d42f840478ae22bb41a38aed15c62ba4067844b028a0d32021c77b15c100ae2b882631172033c0ae878f033d008e000802315c6010c0158aee80872bbc0118ae315da0d1c2b88043000215c4576834700462b945738ae30e9e1d44574876b0ae20d1c53680cf089608d41fc81450d6a1af415787b70c4218fc4bf898d149a1632021caf3136a1e84363402b8e722b84188402395de00040ba88b880371adc3df400195da2b94574800100060d04571800f15e214943a6884b0bba2bcc50184431386270435282a109522b9a007c00315c61d345368043011a2b9c43e400195da2ba4577834715ca003c5768ae915ca0004570817915e214945748a750e862bbc1a387650ae20fac2258846801f2b8c0078ae700460d1c536808d15e615c43df801b0289008e578867115e6280c22186a4801f1d345748aef008615c45788987088610ac00f400195de0004578850d001e2bb40008af10a4a2ba4577834715ca2b9c5588023081e015c015802300ae2ba4577840f001e2b9c5588aed068e2b940b1874d0ae21f0c41681c5021a20fc131884101f6026400280f9119900ae3b28263102a1bfc04c82d10ae205744208969089617bc3c684ef028608ac2c588cd052220c400280fa80472b940078ae715621ecc576800115e21494577834705c2057423485710f8625440a187dd0a7214c438182630369003e576800115e2149457783470bba2bca000cae915de)))) (q (q (ReplayFast.packedGroup 6 0x72003cae9002200045d78ae515ce1ecc1a385290a4a145411389870856110c4178055087210dc300844b15e62b14561840f131a015c00382d70019001e57485cb109605dc36886870bae1b4c533800701fd005e57387b300062ce4113853d00a900160088ae515ce1ecc000884b0a522ba44198843005e0014221898715da18b44cd846f0bfe29fc00b80470f621af43b083610299005e2218003167215cc1c68ae3029a2bcc01a819900610016008802f0eca00045728529002e261c2928347085610e4404822715d621045748baf15ce1ecc4198055001202c400187b115e6210c425801f081e1aa41ea8799055e010c0ae800310662b14561800500b62b9c3d98ae90432190415e828d0dae224c452405b838a043413180990d621eac4274043852e010c01280aa802f2bac1a88001002220cc421802f0eca2ba4572852915da266c2ff884b0c5a29fc00b833b081e24342378ae70f66190c230844b07160fac11382d505b610e45798289055e016c3d88777122604a441082971252028451681d904a2187a023caed07fe266c3168777052e011c429405595e60154571405b95e600445728ae70f6600045d7800300c6015654385ba802f2bb44cd862d15ce1ecc02a87ef052e074c0d386310cc6156400b405595da266c3168277141615645de82610c86000c40d8ae2805f00bc5748af114da0004008884315ca2b9c425852906762a6c576834707160fac2218af3102204f43e1844b00fa1f1414b402f95e20004294802f088626d41c68af2805f2ba45788a6d000200444218ae715ca212c294803b068e2bac3e18841089601f43e2802e808717ac232403b95e2212c576862d13361a8c2ff866b14fe1152017caf115d21cc414b889f04f900ae27a8080804f00d459c40239482016a008c01115de033c4648aea80332bbc20387dd05660d8a008caef00322ba40088ae500450066574801115c22b94000852900320d1c0158ae915d600042948019068e009c069884100222b8453a85cf15ca215420788b902ea07f4072862708be226c4a0402b95c60194578898701a60b4c225402780222b945748af1008605d445c40199b3e389c64283010022343411f80bb016a0c0c5728021160e1b7457385b91ae62ba45708a750b9e215471f8aeb1e6200042948aed1cf6266c33c802701ae136475e8c9b15c6348403285fb061604b41b78f010a5a026c23e8e310326391c378803b066e3a141bd896d018623ec2ce833f111a357405f401180562bc4286802b15e200445798aeb000214a45728ae7081e033c3d2826904c62b8c3888019068e261c292811b0c8625cc22182db044e252c46682b501320f1c1b5896b073d00665728ae7000214a406787a504c600445798ae30e222a1c1348ae915da18b44cd801915620bd446686390c7e0bdc1048443006d00666cf8e271ae632141808ae515ce16e405e8303000214a406787a504c6043c05d8021160e1b7473d84d91d7a00ac0088f1115e63cc400c847d1aba359a00cce911e022bc471f8aeb1c4e2ba47188019010e391c08f402b862200ac1a38ebd00222bcc29789b515d229b47888e3f15d63cc46cf80010a522b947138c8506022b9c6b985b9017a0c0c017854d081e033c08d89730f4a112c27282db07be098c133825511ca043c3a780bb1aba00846b38b0708fa1b744ef80d500aa018477f874901e2252c37b8093056a0dac1d240619c7e2bac06d8e5312760c14036405595e62b9c3888a87136a0bd43cd8ab110ea12c4249402f95c6057445c402b86222b945748aed133618b4335814b0bbe3a4454d88a31cf63af40088af30a5e29b47888aeb1e62367c00085291c4e32141808ae71ae616e405e83030056033c2d9833f04c61e2447285d5021e058c3a7827b01760fe46ae80210b9215dc6b38b0710ea1bcc23e86dd0326089429684d90e9200ba015cae302ba22e2008c0010a520044578842b07190046000852915ca2bac015834707d60e34008854f088213cc3cc87dd06ea004a015cae914da14a4574802b15da177c0a5862d1336228c54d83610cd6101c159838d0a7a153c1d3844305ba26443d388fc80a30cec0ff400180022baa023c33b141500fe18b8820806f15cc4b28957108900ae2158571071900765748ae10b9e045c53a8135051900065778001003a15c4462400f81ea11bc425899b0c5a167c01c803f0c8d00065778ae900022bc4572803708de212c007804715d22bc45728001003a00dc00785df068e15c4015404795e62ba457888a31536266c3168a6d01ea10cc4da8609040e2454253400f86a200cc007403795de00dc574800115ca15c400e88c515c22bc4288806500862bcc0b582ec806f2bbc00e831080571efc21f83eb08821c7c1bb87dc804f15c45748ae515c21db4068802702d622e200ec02b15de15c400e402b95de0b64577856d09c500765738ae5003a011c02a8ae515ce011c5748001003a1db4570806709d62bbc0158af10c5a033c3d28075156203d43888a87161a25fc2218031130e0e8c11e816507420e2c19d8036808f2ba40008ae5003a2b9c03384eb073a2bbc0158af1133618b45718047109611bc3d985ff14fe0144207807115e603d41228a83150a1b54055405195ce1ecc4cd862d10ca1904098805115e6225c489842b00c2261c28b85ed07dd) (q (ReplayFast.packedGroup 6 0x228c54d80290886073c35b802b0dda2b6200acaed15e229b445188c30055002e577802d15c605640e6400780fe024402f4003805a2b84571800700062bbc0628ae902ce2baa003cae115de03140168ae315d600bc543801715ea0d4411c8ae914ea0cfc0198aed0a220b4c46483291082137c2b9833b003a00d400e802d15c62b84575802f002e2bd4577823915d2031419f8a8700662bb428882d306520e3478888c909be270439c8b2d1e020d442bf87df10823af47138d211a1a0bc4405800b0516143401083150b7235cc6ae87db04fe1b7453a801f0a5a39ec38884070bf6275454e87150bb209cc0838193193601dc1e0833715a2174400c80071d220b9c1fd8015017100d643b84c7113a09cc3dc8031030215ea00ec02d15c62b84575802f002e2bd4577823915d2031419f803315da144416983290ae60cec39c835110821f7453a801d039606943d9802704d203b411d4033880e03142d44017805a2b8c0178a8715d62b8439c8aef018a2b9c00b8af504722ba453a833f0dc62972017caeb15c22bbc0628af3005e2bd41a8853d00662bb41948b3907d60114287403395de101c06285a8805f2bac57780c502ce2ba2014c1e508390076574802f1069006e576862b12ea15ea008cae302ca00ca004cae70a86079400d83570051001e7808af115c62a1c74c80c112da002450388fb0e363a94753800713220c1c00e80108067023c0958143031e1e5c32f4029816e00a2017cae10b9a1e543fe8ae10b9a1842012c1050226232a011c5d90061007e0348ae0803b2b8c19a838f119604143ca82690709002e145800a8037097402940198b320a0200bc9b50a1a2bc200acaf504ba2b9c3888ab112fe00dc4b58443085627fa004caf11e020022006cae710de1c9c4e681e70e91002606c80c7000e0c1c0538009001a11fc788886080230024053400f89d2097c084400d9e5603da004cf2901ed001e79880a8800b005404a400195ea06845758af500022bbc3f08b5309c5000e2e7885514ea1ce404e400195ea001c0028ae5002200040018aef0a520d443a38987001e2bb2001c00500062bbc0038011000214a45728443175e002446284868013231400e400395de001c0028ae5002200045748ae3001a005c00181250a5212bc18b898715da11bc01f80f515ce238c0c5800f06ba0024575401795de003457980010a520e32007c051071500360038aef000214a40088ae5000a2b8c215843708722314579800315ce1ecc575840f00ae180402540098006212c31680f5001e0a84137804114a601ca003cae915e22b9400685df000a0044000852915de0d1c0048017000d00265748af115ca00342ef8aef068e001400880010a52001c5758ae915e22b9400480010a522bbc16c8447088a00342ef8118802f121c57885df08861e6c577852915d6005a003caf1024204741c5833b0eea2bcc3df80068013110c5718ae915ca00345778005002200040048baf0a5220e44178aeb15e229b42ef8aef068e03442258a5d095e1bcc20780570032012c0fc80ef15e500265758ae915e229b40088001158a2b0c002844315c62b9400685df068e1bcc090811d109614a400d8a0f062e1dd430a8a930ed6226400480b1051a188450a876301122ccc22e840f0155006e572800515e2110c5748a6d0022000400685df068e212c2948af30ed616043d98ae7003d00365758aef000a2b94008800100362bbc1a88ae50022000c0028ae315d22bc4090811d000214a4221800d15de0d4429480d1107a083446482dd05b62cb457980e10d6d0036006843b15e61c1c011401b8a520d443a38af10b82000c571884b06fe1cd2006c35100062b8c57886f30a522ebc5618ac5154a00ec5768af3001a1dac003c72f15cd00165778aeb006600042948005118a001c1a38005000214a4578801b088626d43c5401b95d62b940008011000a001c00d8ae915e229b40bc8347158a2b0c5d78529004a000400280070a52005a012caf3102200945788a6d15e6204442580390aaa0a5c50a88a90c420fd4420803515c6114c5964025881e00ec5718043005e0fd402b8ae9004a015c57480e7037d009614b8025037d010e135840f08e61aa44c6819514b900ee5788a6d10962cb424e89d30c42058450a403595e22bcc0bc802f84d604cc06482870e95005e3df843f08820d1c30081190fba0b6c00b401f95ca2ba40088af102f21b9200dcae915e229b40bc8347175e14a4068844b14ba2bac00cc34701a219a422588170fba0b6c00b8af3165a2b8c020826b0329005e1f58155003500365788a6d068e2ebc425852900060f842a181d715c6110c2938aeb002e034450880190019005e00b8af310222cb4543849d11a6234409f842911c6188453f8a18802f101c2a18347056611041b1848b0f320f6a006cb2d15e5001e00280010a5223145748aed13362b94316800500220004425852915e229b42ef814b1536228c335855908660f842218aa500762bac376814f080e22ac4c8805c800b00440008ae510962ba40028ae102f2173c53a8af1001a2bb4575801f068e000429480110a4a14541138baf15d2261c575843708862b9457387b301a220bc334866d1082005c3d88597111a001c14b401f975e103c3b2806a803b2b9c00185ab002d00365748ae10b9e212c4cd846f08b2) (ReplayFast.packedGroup 4 0x16fc58c82b30a7a007400a83a6800f2bd45758aef018a066a002c00d15ea2bac001824715de03140168ae304d2218c4348ae7115e103c0e88165082200144f680070fb900160168ae315ea2bbc5758003001a21a4457886315ce091c0e881650bce2ba420887f30e9a05a4134883303ca0314004801b0032003c5438aed02de142443586af14ce217453885a5081e10b416b80050f320442003c0070f31003e03788af048e07440b28411081e013408080c515e604e429f800f0856123c148804909b602bc04880a3024e0a3a00dc08309a5003657a8aeb15de0314194801b15de2bd41a88aeb080e000c12380c5005a2b8c3b388e9047609a400f8ae70fba00f4157800d15d62bbc57a835111060b542a5801a801b2bcc54387490ff61c4402c88cd0132186406f80b3001a176401887e6803f2bbc062800311d22bd41a88aeb0fba00f407481e280372bbc57a8aeb018a0ca45758af515de08e45748af106a22c642038003018a00b457187670a322cb457982b30a7a1dac00e8567014a007c5778af506a22bac20380c515e208e4574802d15c62c643b38b2d15e600742b380a50ed629b400d8af515d62bbc062819a80372bb4451801a803f0e9c0cd80148037006c015401d88860e3200ccaed15e22ba45968af31082013c00bcaf114da))) (q (ReplayFast.packedGroup 3 0x1c4402a80590cbe06ac0048025122203fc2db822901c6037c3f8818d00261334008803c80132b8c5738711150e1d3416f8022800f2bbc575800d15ea2bcc003842b0b7e0e32003caf315de2bac06287dd07da2ba4420800715da003457a8af1153600245778aeb018a1f741f68ae9000e2bb457888a314da2a6c5798841005a2b8c0068af5009e002c5788aef018a2bac3ee83ed15d2001c0278aed1536210457a81e5001e244c5de85a3002e19ac0e782990d21003e0038aed15e22a6c5778aeb018a1f741f68ae915ea00a422181cf0fc61bb40e6400b95ce121c0ac800b079e0a64469802b081e085400e4009880e) (q (ReplayFast.packedGroup 1 0x140168ae3001a1d3457a8aeb0006091c57780c50fba0fc40038a87080e16fc44182d50e962bc4462854b0c86009c57382270a6214e404c87b30ff6) (ReplayFast.packedGroup 0 0xae500022bbc001857115e9000e5778af506a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080004004000000000002000000000000000008000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080004004000000000002000000000000000008000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080004004000000000002000000000000000008000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 87, 157, 206, 218, 235, 242] 0x4080004004000000000002000000000000000008000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc458123c)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11ee36270)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xf15db256)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x157ea854e)) (leaf 0x78070)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xdbdb024a)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x134e624c2)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x108609264)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2b9)) (leaf 0x1822fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xd259d244)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13c848)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xfb5ef3dc)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x151872)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe5dc4250)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x144858)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11361f26a)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1962ac4788b) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 5 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 4 (by decide))⟩,(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xcbd90240)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x124e42274)) (leaf 0x1c23746c861))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12d8aa)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14d8ea)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13de744e6)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x10ce12266)) (leaf 0x1b235469895)) (.fork (leaf 0x3105209411821441004) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x124898)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13065927a)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1015fb260)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1558fa)) (leaf 0x1fe37c3f85f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x12a824)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x15069928c)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x118e2a26c)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 7 7 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 40 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xc8589310)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12163b272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf3de03be)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14b8e6)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12681c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x140850)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10a60d418)) (leaf 0x1ae35469853)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd4da2246)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12d6534a4)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x12f8ae)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x1538f6)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x129822)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x14be9028a)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x11562326a)) (leaf 0x1c236464899)) (.fork (leaf 0x1a626c4a893) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 32 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 44 4 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xcf597242)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x128649276)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf8dea25a)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14f8ee)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe25bd24e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x14267d284)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x10fe18268)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14e25c47887) (leaf 0xb65652c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd95ab354)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x132e5e27c)) (leaf 0x3d03e0780e91cc39054068))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x104e02262)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x18c7112ae)) (leaf 0x16a2944a885)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xeedd63aa)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1546a128e)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11c63126e)) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744a885) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 8 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 41 6 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 37 3 (by decide))⟩,(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 24 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc6585308)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11fe38270)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12c828)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14a8e4)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xdcdb224a)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x136e6627e)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x10960b414)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x63e)) (leaf 0x1c2374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x123816)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12c6514a0)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xfc5f13e0)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1528f4)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe75c7250)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14968b288)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11462126a)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x13a2344280d) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 6 3 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 38 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(finish h)⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 35 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 43 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xcd593242)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x126645274)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf7de825a)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14e8ec)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xe0dba372)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x142854)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10e615266)) (leaf 0x1ea35469895)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd85a9350)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13165b27a)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1035ff260)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1887092ac)) (leaf 0xf21d434865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xecdd23a2)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x152e9e28e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a62d26e)) (leaf 0x1be36c6989b)) (.fork (leaf 0x16a25449885) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 17 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 46 4 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xc9d8c240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x12363f272)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14c8e8)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdedb636a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13ae6e280)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1338b6)) (leaf 0x1b634c49853)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd5da4246)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x13d8ca)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xff5f725e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1816fb2a8)) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14685c)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x116e2626c)) (leaf 0x1c23644c859)) (.fork (leaf 0x1a62cc4b893) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0xd0d9a244)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12964b276)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x150870)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xe45c124e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x144e82286)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x111e1c268)) (leaf 0x1be35c69897)) (.fork (leaf 0x19222442809) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x12589a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x133e604be)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x18ff182b0)) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf05d9256)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x156ea654a)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11de34270)) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2d44a885) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 9 3 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 42 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 47 5 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xc4d82302)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11f637270)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x15b6af55c)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xdc5b124a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x13f8ce)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x108e0a412)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x2bd)) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd2d9e244)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12be50278)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xfbdf03de)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1776e72a2)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe65c5250)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x148689288)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x113e2026a)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a27446885) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 12 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(start h 6 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 9 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 43 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x121892)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x125643274)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf75e725a)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1696cb29a)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xe05b9370)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ee764ea)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x10d613266)) (leaf 0x1ba35469895)) (.fork (leaf 0x3105208c11021441004) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd7da8248)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130e5a27a)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1025fd260)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1857032aa)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xec5d1254)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14785e)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1378be)) (leaf 0x1be36c698cb)) (.fork (leaf 0x13a25449885) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 33 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 40 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 17 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x120890)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12263d272)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf45e13c0)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd296)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xde5b524c)) (leaf 0x3603c0588ae1582a048030)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x139e6c280)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x10ae0e41a)) (leaf 0x1b635c69853)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd55a3246)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12de544a6)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xfe5f525e)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x17e6f52a6)) (leaf 0xf21a42c849)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xe8dca252)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14ce9228a)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x13683c)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a62cc4a893) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 13 2 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 39 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 16 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 44 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x122894)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x128e4a276)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf95eb3d4)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1706d929e)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe35bf24e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x143856)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x110e1a268)) (leaf 0x1be35c698c7)) (.fork (leaf 0x19226444885) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd9dac356)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13365f4bc)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x105603404)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x102a03) (leaf 0x158880)) (leaf 0x1722d44c895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12b8a6)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xd219424829) (leaf 0x148860)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1388c0)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a25442815) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 11 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xc758730c)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x139842)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xf35df258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15eeb6294)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdd5b324a)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x137e6827e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x109e0c416)) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1c237c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd3da0246)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12ce524a2)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xfcdf23e2)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x17aeee2a4)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe7dc8250)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x14585a)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x114e2226a)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 6 5 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 49 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 10 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 35 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xce595242)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13b846)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf85e925a)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x16ced229c)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x12789e)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14167b284)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x134838)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18e23c44887) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd8daa352)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13e84c)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x131832)) (leaf 0x1a23346588d)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x15787e)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xeddd4254)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x153ea028e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11b62f26e)) (leaf 0x1f636c6989b)) (.fork (leaf 0x16a2644a885) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 41 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xcad8e240)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x102145) (leaf 0x13a8c4)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xf5de4258)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x165ec4298)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdf5b736c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13be70280)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x10c611266)) (leaf 0x1b2354698c5)) (.fork (leaf 0x14a23444885) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd65a5246)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12fe5827a)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1005f925e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x181efc5f6)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14f69728c)) (leaf 0x1161fb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x117e2826c)) (leaf 0x1f236464859)) (.fork (leaf 0x1a62cc4d893) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 39 7 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 10 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd1d9c244)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x129e4c496)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xfadee3da)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x173ee02a0)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1288a0)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x145e84286)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1358ba)) (leaf 0x1ee35c69897)) (.fork (leaf 0x15626c4788b) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xdb5af24a)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1346614c0)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x107607262)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x2b5)) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1576a754c)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11e635270)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 9 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 42 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(start h 2 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xc4581300)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11ee3646a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xf15db3b4)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x15aeae55a)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdbdb035e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13f84e)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x108e0a264)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x2bb)) (leaf 0x1c2364688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xd259d338)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13c8c8)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xfbdf025c)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe5dc4386)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x1448d8)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11361f43c)) (leaf 0x1c23646b899)) (.fork (leaf 0x19a23445885) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 5 6 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 31 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 12 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(start h 5 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 9 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x121812)) (leaf 0x11519b)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x124e42482)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xf6de625a)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x168eca29a)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xe05b924c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13e6754e8)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x10ce12422)) (leaf 0x1ba354698c5)) (.fork (leaf 0x3105209411021441004) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xd75a7248)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1306594b0)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x101dfc260)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x184f022aa)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12a8a4)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x150e9a28c)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13783e)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x16a2644a893) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 33 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 40 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x120810)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x121e3c272)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf45e1258)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x161ebc296)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12689c)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1408d0)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10ae0e264)) (leaf 0x1aa34c49853)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xd4da2342)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12de54278)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xfddf425e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x17def42a6)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1298a2)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x14c69128a)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x115623444)) (leaf 0x1c236464859)) (.fork (leaf 0x1a625449883) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 50 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 10 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 44 5 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x122814)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x128649490)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf8dea3d2)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x16fed829e)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe2dbe24e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x142e7e284)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x110619268)) (leaf 0x1b235c69897)) (.fork (leaf 0x19222443885) (leaf 0xb6d662ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd9dac248)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13365f27c)) (leaf 0x1181e9))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x105603262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x10117b) (leaf 0x18c711620)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12b826)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1546a1540)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x138840)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a885) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 34 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 20 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 37 4 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(bitC h 60 0 0 (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc6d8630a)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11fe3846e)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12c8a8)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x15e6b5294)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xdcdb2362)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13766727e)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x109e0c264)) (leaf 0x1e2384688cd)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1e23b4688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x123896)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12ce52278)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xfcdf225c)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x17a6ed2a4)) (leaf 0x16a2cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x149e8c288)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x114621440)) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b446885) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 6 4 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 49 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 43 7 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xcdd94242)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x126e46274)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xf7de83ce)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x16c6d129c)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12781e)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x1428d4)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12e23c44887) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd8daa248)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x13165b4b4)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x103e00260)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x188f0a2ac)) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xed5d3254)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11ae2e26e)) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2744c895) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 36 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xca58d240)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x13a844)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xf55e3258)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x1656c3298)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xdf5b724c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13b66f280)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10be10266)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x12621441803) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd5da4346)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12f65727a)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xffdf825e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x181efc2a8)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1468dc)) (leaf 0x3f43f87e0fb1e43a86d07a))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11762726c)) (leaf 0x1f236464899)) (.fork (leaf 0x1a626c49883) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 19 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 39 6 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xd159b244)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12964b494)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfadee25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1736df2a0)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x128820)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x145683286)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13583a)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x11e23445883) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xdadae24a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13466127c)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x106e06262)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x2b3)) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf05d93b0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1576a7290)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11de34466)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e2644b893) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 9 4 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 42 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(start h 1 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 47 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc5d84306)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x1821041f821) (leaf 0x11f63746c)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xf25dd3b8)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x14a864)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdc5b1360)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13666527e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10960b264)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2bf)) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd2d9e33a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12c651278)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfc5f125c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x152874)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe6dc6250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x148e8a288)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x113e2043e)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a27446885) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 6 2 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 31 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 38 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(start h 7 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 9 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 43 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xccd92242)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x125e44274)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xf75e73cc)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14e86c)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe0dba24c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13f6774ec)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x10de14266)) (leaf 0x1aa34c62895)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd85a9248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x130e5a4b2)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x102dfe260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1568fc)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xecdd2254)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1478de)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x119e2c26e)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16a2744a893) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 8 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 40 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 23 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xc958b240)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x122e3e272)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14c868)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xdedb624c)) (leaf 0x1171b1)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a66d280)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x133836)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd55a3344)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13d84a)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xfedf625e)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1548f8)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xd219431825) (leaf 0x14d69328a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11662526c)) (leaf 0x1f23846c859)) (.fork (leaf 0x1a626c4b893) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 7 2 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 5 (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 10 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd0599244)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x128e4a492)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x12e8ac)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1706d95b0)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xe3dc024e)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1438d6)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11161b268)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13222442809) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x12581a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x133e6027c)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x105e04262)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x158900)) (leaf 0x1822e450899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xefdd8256)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x156ea6290)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11d633270)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 9 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 18 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xc7d8830e)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x120e3a272)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xf3de0258)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14b866)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xdd5b3364)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13866927e)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x10a60d264)) (leaf 0x1e238468851)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd45a1246)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12d653278)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12f82e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x153876)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe7dc838e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1458da)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x114e22442)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1a625c4a893) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 32 2 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 38 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xced96242)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13b8c6)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf85e93d0)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x14f86e)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe1dbc24e)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x141e7c284)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x10f617268)) (leaf 0x1b235c698c7)) (.fork (leaf 0x18e23c43883) (leaf 0xb5d642c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd95ab248)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x13e8cc)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1318b2)) (leaf 0x1ba3346588d)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1578fe)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xee5d5254)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x153ea053e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11be3026e)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 41 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xcb58f240)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x124641274)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x12d82a)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14d86a)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xdfdb824c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13be704de)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x10c611420)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3105209411822042804) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd65a5348)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12fe584ae)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x130830)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15587a)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xeb5cf252)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14fe9828c)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11862926c)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 39 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xd1d9c336)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0x12a64d498)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfb5ef25c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x173ee05be)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe55c3250)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x146685286)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x112e1e26a)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19626c4788b) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xdb5af35c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf216424819) (leaf 0x134e6227c)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x132834)) (leaf 0x1be33c6388f)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2b7)) (leaf 0x1f23d45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xf0dda3b2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x157ea8290)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11e635468)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x16e25c49817) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 9 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(prev h 34 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 42 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 12 3 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(start h 3 (by decide))⟩,(cycle h [90, 92, 122, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 31 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20cc41a80cd084a1bba688c87910ee22f445d87f10fe6033c21386ee9a3b339468e88b899cb22ac67288ac9a3b347468b8d1b114e22a444888931a2220f442d8b8b1112345643b874510f12e2e5c5886e9a23224c44888330e7e20d268dcd171a36210a68bcd17171e20b268bcd1719c6207268bcd131a2e203268ecd0f1a39344e6878d130ff5343e6878ce10fcd343e6878cdf1a161f443e987c90f961eec3d387a10e3a1e8a68ecd1d1a26345c68d8b8f19c6223c5c5886f111a21e443b87fb101a2074416884310b620f441f8833106a20ac40d880b0ff21fc43f980d308521bba5c5cd1b1a1e33846898d1719c62e3c6108b8b1a1a21043e888590fce21c43fd8855101a20f440e882c9a37346c5c7882e9a37346c671881e9a37345c68d880e9a2f344c68b87fe9a27344c67087e89a27343c68987d69a1f337c68787bc99bf1ed466f87b69a1b34344304d1d9a3a2e3c6718d1b1a2e3384689887310ea2184610885917162104417881f101e1ffc3f487d51a1b1f2439387ca97172184419873d1069308643088490e82212a68ecd1d1a2e346c5c78ce319c2343c42e885f1092212c61087e90ffe203c40f882f1082210c419882d103a20343fd87e717161ef43e880990f912e2e3da8b8b0f6d30866898d0f0faa1f5c3e587bd18421eda68ecd1d171e338c68d8d1719c2344c6878d0b108a211c419882f103e203c3fe87ff0fe21fa43ea87d70f921efc00987a10f4d345e6708d170fd533863ef8ce10fc134765c78d1d10612e3e4118ceb104934766718d1d1041338e4098ce31029347668d8d1d1021346e68d8d171002200c3f887eb0fbe2e3c3f04d1d9a3a346c4024d1d9a3a34343f74d1d9a3a34443ee4d1d9a3a34543e34d1d9a3a34643d94d1d970e2e143cf4d1b9a1a345c3f64d0d9a2234343ed4d119a2a34443e24d159a3234543d84d19970a2e0c3ce4d179a1a344c3ec4d0d9a2234343e14d119a2a34443d74d1597062e043cd4d139a1a343c3e04d0d9a2234343d64d1197022dfc3cc4d0f9a1a342c3d54d0d96fe2df43cb4d0b96fa2dec3ca4d079a0e2d12684cb431a0f1c0c5a04cfb99f62862682ccfb142d340e67d8a149a0333ec5094cff99f6284267eca0f19f71be45064cf980121d9c0054cf780121d940054cf580121d8c0054cf3800a1d7c0034cf1800a1d740034cef800a1d6c0034ced80121d240054ceb800a1ce40034ce980021cd40014ce780021ccc0014ce580021cc40014ce380021cbc0014ce180021cac0014cdf80021c8c0014cdd8e0a1bec38a4cdb8e061be43894cd98df61c143884cd78df21c0c3874cd58d06002a669c6810015334633f800a999f19f40054ccd8cf6002a665c6790015332633b800a998f19d40054cc58cba002a661c65b0015330632c800a997f195c0054cbd8caa002a65dc653001532e6328800a996f193c0054cb58c96002a659c649001532c6323800a995f19140054cad8c86002a655c641001532a631f800a994f18f40054ca5801618ec0044ca3801618e40044ca1801618dc0044c9f801618d40044c9d801618cc0044c9b801618c40044c998bda001a64bc5eb000d32562f480069927179c0034c918bca001a647c5e3000d32362f080069917177c0034c898b7a001a643c5bb000d32162dc8006990716dc0034c818b6a001a63fc5b3000d31f62d8800698f716bc0034c798b5a001a63bc5a9000d31d62d3800698e716940034c718b46001a637c5a1000d31b62cf800698d716740034c698b36001a633c0070b320012632c0070b2e0012631c0070b2a0012630c0070b26001262fc0070b22001262ec5830005316e2c0800298b315fc0014c578afa000a62ac57b0005314e246800298a3122c0014c4f8912000a626c45f0015312e22e800a9893116c0054c4788b2002a622c4570015310e224800298830f7c0034c3f87ba001a61ec3db000d30ee1ec800698730f5c0034c3787aa001a61ac3d3000d30ce1e8800698630f3c0034c2f8782000a616c3bf000530ae1de800298530eec0014c278762000a612c3af0005308e1d6800298430eac0014c1f8616002260ec3090011306e183800898330c140044c178606002260ac3010011304e17f800898230bf40044c0f85f60022606c2ed0011302e175800898130ba40044c0785ce0022602c2e50011300e171800898030b840044bff85be00225fec2db00112fee16c800897f30b5c0044bf785aa00225fac00905a6002a5f9c00905a2002a5f8c009059e002a5f7c009059a002a5f6c0090596002a5f5c0090592002a5f4c29100092f9e147800497cb0a340024be3851600125f0c28900092f7e143800497bb09a40024bdb84ce00125ecc26500092f5e131800497ab09840024bd384be00125e8c25b00092f3e12c8004979b095c0024bcb84aa00125e4c00504a6001a5e3c00504a2001a5e2c005049e001a5e1c005049a001a5e0c24700012efe0c28000977b045c0044bbb822a00225dcc11300112ede0888008976b043c0044bb3821a00225d8c10b00112ebe0848008975b041c0044bab820a00225d4c0ef00012e9e0308004974b017c0024ba380ba00125d0c05b00092e7e02c8004973b015c0024b9b80aa00125ccc05300092e5e0288004972b013c0024b93809a00025c8c04b00012e3e0188000971b00bc0004b8b803e) (q (ReplayFast.packedGroup 6 0x10c72686fe9d7f01e466b4ebd9d7a0dbc3844ebd8db21c1c1b686f49d770c9c1aa4eb981d61bba75bc6f31d6212940ca86f49d6b3a147358d8e9d6702c438c80b49d6306fc3794eaf8a16141c37986f5032a06fa756c3590ed20d5a755c6f317362e540df4ea98932127c753c1df0de9378e6f187069d4b048c0bb4ea389221bc409181769d430aac14f82a70c463a7e2c586fe9d3b124429c4e9b8e121ae428586e89d331c240f883351b153a5e2e385bf19b13a5637784410eda10fa749c17703022ecc60a8cda9d23038c3774bab829e04945d54e8f80e6019466b4e8d88c612842684e8b8de6126428a84da9d131bbc220877308893a1e18c83829d0b1a4c3478cdc9d07188c31285f70c063362740c3290656131273fc1bd0de539f620784150e1939ee3778e2919b210442204e798e0e0ca41c24e778dee12442984e758e0e0ca41c34e738dda0f1c738c53f073d39be38383631cdb0e1c3ac83849cd71a543488cdc9cd31c1c14a83610709399e3368e5e9ccb1bcc1028e549cc7049c3784e5d82423972730c1f703d638ac24c86f49cbf05443784e5d8246049c37683f10989396e0d386ad098939662ee8e5785061bf272ac1bb0de5394e37687211c9d39461c487069c9f00643764e4d8dde17e4227843a9c83390455d4e4b9c822ae271fce3f162539267208abc9c8f390455f4e459c7e2c52721c6ef0be2105c21f4e41956a33c455b4e3f961e33dc5884d3f83d607c469f4e3d8e0e0dac1c24e3b9c52336424e84ce9bdb11d46f64e039c062b4a71cce0315a138de7018ad49c6b380c56b4e3395ca0aec5734e318a06141c28486f30e120cd40dd4e2f86c20e0a716ccf505b938ae27e86f49c530f9c1fb8cd89c4f070c3794e258bfa1c1c15486fe9c47054c3784e218832032c37a4e1f8dee11342984e1d8d5a386e1bf87069c330d8c1c14e178dee113c2984e15889e17e42c386229c27107420f8cd89c2308a437e4e0f84ea09bc66b4e0d8a0614da705c27304da335a704c70917a62f541c94e07870a1c1a702c6ad07021c1a69fc6f50de612a469f4e03959a33cc5674d8d88f23632700c1f1042137fe37b8101041137f66078c1b02fd37ee6088c1d02fd37e617c86f09bef1bb403b812d002937d609381a7098937ce3038cd89be317cc2fd8cd898bb1bc408e81331a55314e38486e90dce314c62e870c9bdf1b9c3844ded88e63372699c4990dea07ac6994deb893213326f4cd2707da0fac6f3c0e31bcb00fc3764bd18e0e2f446f1c32706fd376667a86891bb1378638486e319261ba25d5c6f1029e05445d58ddf980e336a6eec3c70ae1376e2e685c519b137662a6864c9baf1bc46eac2f71ba700ac0a74dd18d421c026e7c7090de631fc63c84d5197e1b8a6e6cc851b9730c466c4dc98de6136c26a849d1b8f321466c4dc58936311c26d4dc38bfe33626e0c6f3093611bc26d4dbf9a4e049c0d284c49b7b336424e83fb09b136ee1ff84d89b7313ac27186f703ca1bca6dbc1e503fe34e26dac3a70dd936ce2ff85f10c5136c615582a70c4636be2c386fe9b5b1c04337858d0d3d36ae154837e9b530a7c14e86ef1b4f0f3437f4da588ce118466e4da384fa0a143124da18d2e1c026cfc3650db21c226cec17f1b3705740b28cda9b33034c0e481809b2f175c2ea85cf015e365601586fc9b27349c03884c89b23011c37f4d8f872a1c226c6c47b02c2337467b8cda9b170e4c3844d8987da13126c3c6f701ee14c26c2c0f901f6360e29886f69b032de45c44ce999d22a3a6bfcce9151935f66748a8a9af733a45444d7999d22a1a673cce712b935de673895a9aeb339c4ac4d7399ce255a6b8cce712a935be67389529a3b34744784d119a2223726b6cd1111b535ae68888d89ad3344446b4d679a222352672cce5116d359667288b49ac733944594d6199ca22c26afcce5115d346e68d88a49abb346c4514d179a2e221a6adcd171109344e68988529ab3344c4284d299a5220e26abcd29106d2e3e5c788289aab2e3c4134ce399c620626a9cce3102d343e68788089a47348c3fb4d519a461fd2670cce10fc9353e67087e299bf337c3dd4d4d99be1ee2685cd0b0f51352e68587a69a932dec3c94d478e0a1b6a6a2c7050d61350e38183709a831be410d4d3f8e06067269ecc730bde336269dc6230c4a31cc3c68cd89a7314dc37b4d37803a1bb269ac4991a620cd43794d338dea0d8c0ae819b03c134c624c84a51a5f07043794d2d83e207ac37986f50932132a695c1570de1349637e858b0b1e1bfc109822497171c042c5868d0d3d33a65418ce91509339e4a78ce712a1346e68b888b1a362e2a68bcd131a2e349268dcd171a36216a689cd291a2620ea68bcd131a2e20fa694c833106a349e03a86ef07ea01ec3764d2590ae21ac4368c2110a1344e6898b8f1055344e6898ce31035344e6878d131015343e6918d0f0ff1348e3f887f31a33012437783c9008a1bb268ecd111a3a237a688c8d119da234a68ecd1d1a36345c46688bb1a423444437885910b6212441e8097106534466728d1d1a1e344c6718d17171e233469088cf116e347c45188891a221fe44058d19103620ac41f4d21917a22ec3a188609a3f22f445d88910e8e224a68ccd0f1a26338c5c788bd11762224445887710f221ac42b8d110ff2202c40d882b1076) (ReplayFast.packedGroup 6 0x135c3795061887a1bba82fc5770dfd417667583e0a0b70e44384505983b61bd282bc3970e1141562ba86fea0a715e437f50518ace1bf2827ccf50c99413610786f6a097082437b5049841a1bda823c3870e0d411621f86eea08710ec377504188861bba81fc3a90dd940f61d286eca077039c377503981d21bba81bc2410dfd40d6677825ca067091437f503181ca1bba817c0150dd940b62b286fca057158437e50298ac61bf2813c55f0df93e766688f9c9b1b05ac6c65025825a05da5fcc17b02ee05940ae8bf919b5408e37b844f0a6940862b886fe9b3f00940574ebd9d7a367c37a501f8106023466b501d99de16aa80dc33506b13e7665f8f9c9eff0cdc7bf4fa388763b246348c8f1f45406638084910d1636b266fccdf0f9d405e4af8960a02b257c4b1501392be2592808c9ad1361403e4d689b2a01b26b44d7500b93aa2762804c9d513b5401e4ea89d69f1b3e344f450059f1a27aa801cf8d13cd3e2e7c58aaea0033e2c5564f899f122b7a7ffcf8915b93e1e7c38b0a9f0b3e1458d4f839f062c8a7accf5916953d867b08b529f033e045b14ffd92be259a7fdc95f12d13fe64d689b49fef26b44db4ff5935a26e27f9c9d513b93fc64ea89de9fdf27544f04fed9f1a27b27f5cf8d13dd3fa67c58ab09fcf3e2c5594fe59f122b827f1cf8915c53f867c38b0c9fbf3e1458e4fdd9f062c927edc95f12d53f667c689f09faf3e045b24d119a2223ba7eacf5916993f4e7b08b549a3b34744834fd185de04fc0aa4faf9f5e13141fc8cd89f9f2f745ea80b49f9b0c841918cda9f971514345864c9f9300ac016855e9f8f011c18c81769f8b3c1c0ef4fc38dde0a6406080e89f83174c3c38df906a93efe69383f1015e3ef601186ec9f771c2463c8c7d0dcd3ee6236846319b93ede23684671f6b3c3c3764fb380de02ba7d8c69f0e013ebe2668c3709893eb627582089f573464023843a9f5332fc66e4fa783e21c227d2c07d19ad3e8e61f8cd89f43189c21d843f192a38a27cfc1e503da1c2437986b90dcd3e766238cdc9f37126c2644f998e120d8c37a4f97986e38aa7cacc39187638aa7c9c071015d3e4624c84ce9dab0e343848ed51a361b9a5cfcb9f19ad3e3e208841719b135761d186ec9a3707cc28c86f29a970bdc1aa4d0b86c20e4a610c4cf0efe131a690c4e3099e131424d86a91d0933962c5870099c337e40a786f09a47031466b4d1f9e161c22686cd0d10cd347668e8d119a22347c6898d29171e338c6878d2319c2337c3e787c919ca232445d8d59013a212268fcd1f1a2e33944648d2110cd347e67288cb1aca232468f889e9a1b34346108d5910d134366868cdf0f9e33846918d0f19c62e3c6948c21109d337e66f8d0b1a921e443c78d4b0f421c5c3d14ce599ca346c6ad887910ee3574448874511253e367c686f51f1e1bdc4f281ed13c53e367c6870913ca145c4f14f8f93ca3bdc4f14f8d93ca3bc44f14f8b955233bc5554f898e0e3e243778ad905562b6a7c4cadb1c4a2b627c3cb0719ea2c227c2cb191bf22c5a7c1cb1f19f22c827c0cf810dea1c1c5b08d9f16bd3e065b08ebd16bd3d667ac87069ec32d3c5a88f611eff3b543844f4d808e3d327bec32b06fd3dee380866b0d4d3de60a1813b0e153dde50d854114393dd65168a2f0aba15543864f738046053a7b8c08701121c2a7b7cf011cbd3db626c86f29ed71bd420e8f69894638aa7b3c6ff0a7e0f2c2ba4f5b8dea140c7ad4f658dfe0f1c29f85749ec7127c0ca86f29ec32d3c19b8b509ebf2dbc5b84f5d866a0d6a7adc4991c553d665a3832b16913ce63848e9b1e721bdc28c820a9eaf12647814f5584fa0d5a7a9c1e10de93d465d28cd69e7b01c479e4f4f826a04c43854f4d863205ea7a5cf0102a93d2626584cd1a4e1dc46f34f47826e051466d4f45862a336a79ccf390e113d0e613870c9e830604396817e9e1f3c3c0bf4f29808e3ca279fcdf91e613cf601580ae9e770e7c3764f398d723cba79bc7091daa3cba79acce11a453cce13e83589e631a943804f2f8dd21c22796ca1b0a9e2872795ca2d145e087c111870a9e531bfc68c803f0aea3c9e29f86ec9d973b2c3804f239e463c72792c3fb07fa3362791c6ff0ede15e2790c47b02ce1bd278fc6a30e013c762b986fe9e371b943844f198dde01b4777c0bd01d13bde77b8eee9e2f1c1c14a837e9e2b0ca43834f138b1a188a788c6ff04821c841224f0f8e3e05ea786c5070a161bd40c386f29e170abc1598cd69e1300fc08f81769dfb3bf404680b09e0f02ec0608cd69e0b1a342c586a29e071bcc28184df09b53c0609f813319b53bfe1c187069dfb3acc05787371d7d3bee26f827d0de63be619a83569def07fc28486f49deb1bfc6458c910af13bce37b84e9089a14d2778c1f7040a1bdc777c50d0de53bb602380e29dd7020c03380b89dd3154c2ab8e7c9c43031c7108cd69dcf189c63c86229dcb144428586f3026606447134ee3827204f43854ee18a0e14d276fc1df0de93b761f484a3098d3b6e37780e50e76039a76cc6ed07521dac1d04ed78046019c0594ed5867e1b0c3794ed38d4e1dec3504ed18de606540e04ecf8e023a1435086a30cbe3b363438cdc9d971a943c286a29d9311143774ec784ee335a762c08d0106335c193827706b13b0e18e83191d3e1a7a760cd19007e))) (q (q (ReplayFast.packedGroup 6 0x3de466d50a58dea3af47cc90a4a17714fc37e4d918a7e364285cc6f5216f36348344bcd979a335a858ca3d1476355485850b59b1a4292859c03f008e1bfc37686851f7142c65278a4b14ca29848028fed15362a646a7901515f63f6a857c33d06ad3e66281850b1f31428e85186f0a15b0d7c1b490ab8e12141c37a50a9890605da853c50f0a0a3e62852c49920d1428e780906ea143408482a8c691a1f323466c4fd586c61c247428f2e9e6b16248134f598de234ac394906e9fbb01ac0408cd69ad30cf41ac4c258dfa0ecc8168c251ab9332e82f8ccb20413e0e3128c831a7535e66bc8a949fc7291452f4fe5948a296a7c4ca21146134065108a36a007400c6804cfda00633f2807c983201d40364c1900c9fbf3f7c4b95017a02e25ca71ac90f1249391e487892a9aa7239c47c4d6791ce23fa6afcd5f1acd3f667ec8d531c8e38d47c48fe51fc63f7e7ef8f831ad23f727a4cf490ddd35a66b48f589f433b9c7d04d699ad23cd47ea4fcb8cce3f2a79acd0d1e69337e66f8d0e9ab3337c6ac4d1399be344a6a4ccdf1a913f6666f8fd89aa7337c6a94e4799be391a71accdf1c693e2666f8f889fcb337c7f24fe399be3f8a7efccdf1fbd3e0e66f8f829fbb337c7ee4f5999be3d626b4ccdf1ad13f5666f8fd49e6b337c79a4d0d99be343284fc51b0ce54276308860ea1371844211509986ea0dca68bc375033d344e6898d169a93344c4404d599ab23522687cd0f10f9352668788829a1b343c6864fd79fae2daa7fecffd16d5341e59a8d069ff72cdc7fd4d6f966a3fea7f0cfe116593f6e7ed8b2c9fcf3f9c6b75007a00e35ba6a7cfe715e135468038af099d329ac6744ce394d233a27c6ca6b1f1935565348f8c971f28fc5294fef947e295267dccfb1455392e7258a2a9feb3fd47f74e399fea38e27ffcfff1c713d864be89929acb25f44ca4ce7926a339a71fc9351c7d347668e891c9ab7356c6b24d179a2e3d82687cd0f10c9355e5b68b709a9b1e846a64d298f4635327e9c7a11fa5404e3d18fd29f0f3e1c5954fe99fd2404a6b7cfe915e540567f48aec9f173e2c57550139f162bba800d00115d1343e687884e9a27343c6894fd796ba3f5a7fecb5b1fad3e065ac8f809a0f2cfc6834ffb967a341a684cb3b1a113f865808fe09fb72bfc7f04fe7953e3f9a803ca9d1fcd33a65408ce89f1b29fc6744d7f94fa35fa802ca7b1afd35f653c8d7c9fdb29dc6be4d7b94ea35ea7f5ca731af535e65388d789fb33f645194d539aa6288a7eccd53143d33ee5058cfa9c97282467d4d05940e3412720ca051a09340e5018d029c9328046814d0193fe340267fc9fd1a01391e7238cfe99fb27e467f4d539aa633f2723cd5313f53fbe4e98fee9c7327447f74ff1939e3fc2701c9cd1fe13fce4e58ff29c6f27247f95009938e4022805c9c5201138d671a900aa00727048054d539aa6400a71acd5313853fd64d58ff49fff26a47fa4ff7934e3fda7fcc9a51ff1403e4d1900ea02326848074f899f124042806c99d2021354e6a9900c9f13267c6a9cd5313013f964c28d539aa625c27f1cd5312e9339e4a58ce69c7f25346734d77929235da722c9471aed35d64a28d749f0b250c6ba4d73928235ca6b8c93f1ae53f7e7ef8d70a02f24ec6b84d539aa6405a7efc93d1aa7354c4914f83924e354e6a9890c9fbb24446a9cd5311ed3d6647d8d539aa623926b4cd5311d135b64638d6c9ad723146b54fd59faa35a26b3c8c11ad1354e6a98d669fab354c4614d65914235927b0c89f1ac9358e44e8d629ac3226c6b14f359e6a35826afc8971ac1354e6a98d5e9e6b22646a9cd5310f534366a9887e9a27344c6864d599ab234326a9c8631aa6213266fccdf1e6936065ba8d809a9b1e3c6a64fd38f223532683cd071fa534266848f609a0f341c7ea4d099a123d627f0cfe11fb93e1e7c38f829fc33f847ef4f879f0e3e127f0cfe11c893e1e7c38e3e9fc32c147f04f8796063e1a7f3cfe71fc53fa67f48fe49f173e2c7c45001a0023ffa7f3cfe71c693fa67f48e369f173e2c7015001a00238e27f3cfe715953fa67f48ac89f173e2c5635001a0022b127f3cfe71c8d3fa67f48e489f173e2c7205001a002392a7f3caa71fcd3fa65528fe89f172a8c7c550019542400267ec9f719f93fbe7f78fd89fe33fc47f54ff39fe63fb2804d0092009402e8058f8ca007400c4df9006a01b266c8064ce799ce3f6a6bbcd771ff535d66ba8ffc9ae735cc8094d719ae2405280bd017127235ba6b3c8bf1acd357e44a8d5e9a1f343c6944d539aa6355a687cd0f171d354e6a98d549a1f343c6714d539aa6201c6a887cd1a9d35366a68d490f49425e2e986fca12b0cac383509396e62ddc6c04fa19f421bba7e5c46b1f952eae5d586f09df713ac77d4e839b663a0a6e7cc7d1b9d36c614f8db09fa33f443784fbf87d63efa7cfc1eb1f3d3b8677086f69e0b3c143804eaf9dee3aba848c2090ded34962c68d24a11f37e43384ed39da61c02729ce531a6d42366798292a11733ac031508999f20c32843c1dd0de9421628086f4a10714d437b50818d4e1c0283fc5330ded41f627d86f4a0f7090c37f5079844e1bf283bc6e30e1141d622086eea0e7006c3765071802e1bb2837c1550de141b60a786f0a0d71354379506989fe1bd2833c4dd0de5419626d86f2a0c7) (ReplayFast.packedGroup 6 0x34568d18fe49b5f0a9c6d74d1d9a22242c68e4d13a1fa344c44988911a2a356a8d1ca6d234629ba902cac1240a1bf41408ac2a40b2b042e98ac2a4072ca484c8b269a2334448ccc8e11cc6238a87ed0fd0de1356e6a48d5aa237446c8cc86fc98e731cc6388f3aa2fb34648be52018652386a8ffd06f0e5234aa8fec5070a7147ee3aa835aa3f31c1c75e82a71dfd43ce42490f3109547de3838ebd208d47d650d821714393f167e286f4a3e709fc1aa51f18e0e0a9c70d51ef9e0e421a8f6c5030a7147ae05780b917ae2e8466b51e9973a3ac28f3c213205d345e1528cd6986b40f461a8f3aa3bf477c38090991a2e1c1c1948d43209534fe22986229a871c1c70d84531d41426618e87069a2f1c1c19485d50bb217441aa86fd05ee1bc2866d0cd0e11350683e8c3f20d138b661e8c411c55409637e858721c547663848c3b229d477e383831d23be0ca48ec8700a3bf084468d8707063a1bc403891df204a048437f86ed02fe1c043c5868922e60ca473a86fd0352386c75e8dfb039614fc3a58bb905320a94834918d0dea36348878e2d0cc2350410e8d172132350c1c68d3f06b62e846cb8fc9017137b66f686f4a3cb3f3c13883569bdb37b483451e3a27a41928f0c27119ad477e0908fc6a3b31a348ec51dd99d6476e2ff8e96a3b3386c15386fe9a373bc468d51d785320a9480f51d59b621bf2776c2a71dd9474e19d8d2ea3a3128c26551cf8b0a182431651cd84fe352a8c6c2f32319472e189816502f5462e093918b1cb9472661e8db4a38f0bcc1778d9ca38b189c3c18628a387410c6199044a3831bbc1e28e95208632548a451bf99ae33ac74b51bd8dde0f141f890429f9b3f346c74d4f89ea131a88fc6f50322447a8d3ca3d149e3e348a98af51476469c5258a5914ae299c118900519b62a6c8768d4ea377189c36f9080a373367437a51b79662368459751a795ea469a8dac1651ea546ce5178753145946c650d82191439445637b81f12091353e51a8d4f148e3f6c5319114a35f21e420c8876a35b08bc84451ab95ca2b9c8d4c2c1057e335a8d3d15321614696424808f1095468e52c875714ad46866e18626a33f1c2466e8e850d7e3cba8cec163006e05ea7e9cfd3073635328cdc6ff079644ea8ccca1b0a8e28728cbc70119ba3a143309080a32b199c2a2904e97b71bf417b802b01622f6c708d0790ea238428c9cdc31d2e18b28c8ca5914ae08cc116870aa31f008c091902ea31b0bbc66d5173805645ca8c1d1830e11462e3be84c6a313462478d50d3a1a61bd28c4ccbb1bdd461e19e8eb0a30b15448275183a30242dc6e18f1aa3031bd43498e85221e12848344e8b99763a2a85bc6f5094642da8bfd00b153233fc7f68a2514c628d4523517d88723a428bdcbff22f3306c66d51779e0e41628bac27f0df945ce13f80aea2e307ac3845123893a448a8b7c08519ad45b668c9042a2d7407c05c516994b208c452b5167a03e02d28b2c51322c71ae48324bcf979e3c1a8b0c6f3203e3ac41a08cd6a2b7106c8ad515f805641b469582f505e23a4c3968d9ca2771bfc2c3913aa04b00fc812515d88ca1bb28adce21082633c466c51598cbe42027e5ccf51f953dce0948f72a2af00ac70780aea2ab00dc01e870aa2a72b943058ae69e7b383c79e51518122335a8a7cdc31bdd33867108ea69a37346c384513d88e244f26cac1210cd63654670514d9bf241ba8a5c0711d2145261f283f319b1451e15e908ca26f1c2420891371f1d451689b8cd8a28723d47a388f29b8f32546e3514195ca2b9c15882b519ad44fe01590c920d944f62378cdca27714fc810513984f63cf289bcdc30d6e37ba89ac5c10b923e3a899cb311f9a2cba898ce5d1d2144be1f886eca25b1bbc66c8f8f07ca3b22895c5cf1e2544a605a87250171449e61f9074a24b106c2098cd8a2470fa42644de787d2379a890c6ed004a084c0218df6a23f05747a94c3ba0d630ec832511d9ade3ff288dca1b042a287288cc92102ce247a88bcc9519b1321637986bd190a41aa781c6f30dea429424c8f9d1e0544567f68afb15324052768cd311da21bd2889c6ef1e0e40e26f4cde907d61bba888c12502323c048648e5ea21f11ec23c8cdca21b1aac2fa854b2039442e6e18f30a21338948214d3b990a34ea757ceb71d5e441e77887089edf1c6c0958f6ea20b2e545ee8cd6a2071bbc7c78ec8a2031bbc7c78e88a1ff162c7c14de587d60fb46f286eea1fb1f2401687caa1f725b47b1896ea1f311b46ec50f7966239ac59750f591ea05044794dc38c06370a879c0950126335a878c879018621da877ca590ad6295a876ca2f044228b2798c6290f121892861d0c31e61371e61c8dc6a1d70c6c70d50e99e0239fa873cf011ca940fe3768d5d0ede40fa872c6b91ed942a668c90a8a1c71bf41da90e18a7e409a86fc6630cd2337286ecf991a71436e35486690a7a413a86cce852101435e38486850d1233747428dd119723cba86ac68519b9433e68c8047007e433a738ce710dd9434e66e84a108e641a2868c12102ed433e79d853f0dfd433666e8e850d6a3cba738c3b51ce1432e09081a8a1930bd41788cdaa18f2cc434b8b2ea18b1aa43328dd8a1871e2c6e850c18a463cda85fc5890dfd42f67428f1e9ef33a1478d4f358dfa176c37e853f0cd60ed479a4f4f9e9e)) (q (ReplayFast.packedGroup 6 0x34642408176a2730cbc8cd86f708a64af438386ab0d52130c26084b3097e113c377829f1c3a381c18c86ff22721bc2967d211078e04b437652cba5961bca966d26b06321bfa855c36106d642aa78cc6f1062a04840d4906d1a563dae6018bb519b544e637780711d22346481c8be922723dac37e8f391c1702bc05c80831c153ce691180231e4e3cea7b5c6ef00e240e45f48ebd0dee1bcc7cc8f6b06c63ce27b5c6f30dde01c481c86f51eb63dac20f8f1919b2382c35e80b5259710047b64f398de63af479c81d3024206a2964cccd1bdd38163778707053240e45f48e04a2c7051409f9162a58f008c9494f3d80e244a45d08f3ca5273c9c7e4519ba336040c8254e598b9e396437e802b016136562198e90a337466c038844f0ddd466e229852f0206113c37787071dda466c05786f102420d4c836519b8e0e466c84c87010de236540158fb1248a1bf28cdc4c11e061bb426192231c3a4afc8ef92bb0dfa466c867929302ed4b163358fb0a58749147d8523386321bfa7fdc0b917ae49b2781c0230de13ce63848f390d723c0a7c3cf871ff53446688891a9a27344c91952c1832a061c26352bf85561c1a95ec0f70dde114408186f6a2bf457c37850d78f16435a90fd21f0e11444688886f0a31704848c54f6f9ede1bc289fd13f0de1309661286eca17b42f43804fa39f461bba935c02324d54a7694e86eea50701c494152bb80561bc28b2d1650de544362e4910ca3ff47fc37850a99cc642a2861d0c30e01431623690c4a5730fdc355901ca56f0d9c1c552b59ec63d4a959c33d19ad4ac637a81eb06c63d4a957c33b19b54ab637683c71e754aae25084c6a1ab1a2486a52a98d123a1293fca47149249fc52152a7852a0a6c80f52a59d7a3f628bfc507251149ae911802b1ce61bf291ac27d203537762c48ddc9ad735246b08d6b246a1bcc4cc91a51ff2337c71b8d5f1c92359c9358a27125228e46b88a4b12ee299c4c39005202245fc7ed52a18de6140c9504c7ba05231ec81352a3a0b61d3c82b52a18932322294fc2f704f20d526f9c6011be54a761f883c720854a6e09186ec9eef46c47bb86fea2033e3c88090450be638a294cc6ff252f113c2fc8622995b32bc6568f3a9ba71bc40908dd2a52b028473f529382421bc2948c6f708a64a3e37b850321054a3637b845309de360a945c4e50a714a263848ef11b154a1e37b84e50a16420a942c04302f93dce7b986f097af02bc5eb80b8a1cf439c3794dcb9912372c83352839a4e01bc8ae84c4a5033abc265527f948246cc7c4527d856e1c2a8f4cba523d1458e8b186f29f2f30cc7cb527b817a348a60bcc171832423293ccd7f1fb62a6493bcfed1afa468c52e5275866a0d72872d0e50de549ce6758cd69b1311946c45229a4520d52938c27d06a9377637f853f1bb949be380858d1f6149b65ce8cd6998332f46608f2ea4d7244c48a890921ea354a644d0651912419a6eac6f10b8e31b437e8e5d1ba9308e8138c2320a1301e6058c071b1d49a680f8e0f016138f638382991c79499e3778e911d720a947834fe7a44602c25eac35517aa0d6a90dc6ef01e6486a6aacd5514ca401454d8a611fda2a647f38a5d1fd62a5c7f48fe115f62bf457a8e331f15499643c8877235e388437a526395ee404e7c38b329a531bb469480112025498642480851095497e6b59234a4bb0864376525b924211dc48f4fdb95363f9c80a8fdaa4b328bc2ad8a2c9843128461052578b82172466c52559f1e1bd288dc46507e2494c3be84c4a36346c488d86ec9fb72bec7ed4fbd88d211947de906c9f67008c7d9525388ca0fc426350338ba6173c1ab50fb92da25bc87d84a50de940de24d84cc9e233c4481b90331a323cec2a386eca4a30cec1ad524f8b1a1c02926c3191c35492e5d08d2ea49328bc2ac8a2ca48f1bcc24c9066a48b0c6485f8700a48707941085241853a0c64900523f9d7a38aa91dc5030a0e48ea91ec58f0e0148ee384901b0de548e6384850b0de548de37a92258a06141c37983350e113d161888f44a45b410c9168ec89a7737c48224c31986234ec3124ddf9766377a896ce430dde452489685f72085470e82291c32449482e905862c9ddf3bbc3774d6d8e121c1c1af8d8f181e411a673c70706be0c3c7284fd9870a1c1a87ec70706be0c4472851a78e0e3e64703520389221c02918c181246205da902d2052406469a858d203240a42c27f4d2051fd140069029000a333466487e8fd89a3b34746734e3f9a3a38fa66fd0fd19bd356687e8d589a1b43f46864d67a332359a689cd131ad9352687e8d48a00f48148034fe7a40a3f9a7f0d2031fc1354e8cc8d529fb7480c7ed4f87a4063e1a6a8d2051aa1405690290149f1748147c54fdfa1fa46647ef5235a33223aa919d19911d934466888904a4633054917cbb919b548b661c8c8f19b148ae37f83c7227548a61409096a44f1bc42df8dd50df948963118ee70c4e172488b5223805a1bc26dbcef10e12142c28386f31b6e1bd2910c32b1d7a381a90fcdc319b21b5c6f74dbb9b761bca90ec6ef1f1e41d290dc071207148660218ea4a403480438352178b161c0290ac0b306ce407a909c7090d7241da6efcc1b1bbd484668c83cd02ed483e8cd86eca41b085c2a086fca417324482f52098232049466d52078a7640726adcfeb1af6) (ReplayFast.packedGroup 6 0x261c8088ff31c92289c37a89bd21e2402c66f8cff1abe28946a98a3b1c6a292c80b8a67201a33a467e8d01148e49e653192789a471bd405d8ea697471d841cc4d0d9a1a337c6a6887910ee49945d18d230ddd384670886fc9c7f344471f91b10dea347492d8936a363344488c8e3e9a23344c4858d109eef3ddc37e91b11e5a1bfa71fc9311c7d4d7e233935d8d5213129add06d18ba46329acc6cf0ba60d6270cce190e0d4d5e124824b0e15344e68991f5917a4af445d4f2d9e5a47d43765355853e03b29a9d095208d4d466698ccf1e5d4d3e37a84991f1e38aa9a6c0f9053e37a29a5cae51be62b9a8d9ca3d149e294452091b31471498e80a8f8b15f6498a9a4c3331b1549369268706a68f0c648f85345862e366a9a1c17702f64d0660e9208a67f14fc850533da67a1c1a85fc70121320c3c85f8fb09f9b3f34384525d8a8e497299ecdfb0622411a99dd11d0e012f36549923d15213aae7558bcca26f3dfc35c8356a5734ae489b533385ee4cca99cc5870df94cde84c91f6a6674ccc3804c3b878e48ca642cc851876336299ac6f120da1c0417b93338b1a1bf2998cf7f1bf21b241ad4de78dde349c6f3532f8de6407c873532d8dee420c94785091a5d4cae601817717ee3a4a994d19b0a714c9e33586fd00561bc2992c49120954c8e51a8fed149a2982990cdf90d9a0d5298fc5071d39395e2e98e56a63b124429c4deb89be37aa882c0af220a02c298dc27f1c294c661a381b50169469e37785f9234d4c5e2518cd8a62b0dac77f53139d7a0d8c71553118be238a2987d3030df94c3695e858b0c454c2e18883691dfd33362e786fc99a333446669068a2031bbc9509100a2b71bd48ad9058a613488c01192f10dda119473953078de6389c3a78e7ea60b058466d5107973a3a9a66ac6f50a0612647ad8cd5210949b65f28bd924d94bce27592ef25e6441a981c6f11e0247fa980c44f20714bfe1888d9ca5fb05c482c52fb819e416297cc1ff1de21bcc28c8708a2731bc40139138a5ef008c05752f581e6361a979c207257a13ac77092ef0dea14640ff86f2a5cf4b9c7a352f187e2008c37652efa57a081c84152ed9dc21bd293ac27d24e9483e011802b241d469e1e69042a41f483c37e4e1585ee0d5a884c02b01654afe33592c2a23b1c246ab90c722394b0e84c92c2a48349043834e819d021c1a712ce25257e1bba875c11b031a06a2973ccf9227936de3788e5f1a56046c8c652cd9e023d1c83252e58de2048425f919b25be4b9436686cf0d520cbc96692031b6e2e2c37f4db7a40614e46db86f124061c1c8368d2b0e020d2c17982f705de4b9c37e8cdb1e0243ac67686f31d963e6475a52cda3364b7c38392e50de2130c260832f004649ac37686ff078a4b3470e91f122114b9696f86f12336130c26084b3097e0cbc09086cf0de21c04972802b24d61bf437f92d71c294b9637887070d8e41b469582f305de3a4c68c92e51c3a0c447808f470de6469c8324e158e0e3c4c70a8e250dfe0c6470e52e19a324b92875c70721d64b847128f12a5d7140c37952e99f323d4a973c707215a35b482385071e1a30547a952dfa5be4b9c8cd832f0ba609f49748f130e014ba63838e250bf21bfc18c8e1aa5cf4b7c13f86fc9e33010c37f51e3a3c61bca96fc6f125be04841978355098613043838f191a324b9a78cc6f105de0bcc0bb8e93063234ac93586fea5cf1bc496f832f06aa1c1c09082f70dfa466c26184c125ca3f6470d8dfb06321bfc97380df007e3c6437683b91ce54b9e383832f0986466c9728e1b0632393437f52e59c4a038482152e39b3606026d4cda9053e410a96fc32f0de20d5490182f70dfa1c048cd84bf1d3a48ec96f86f4a5c3426434692d50dfd4b7e3808df91b5a16345c590991da61bfc70d92d51cde38948e286e10e114b760a58e7ea297290c8d98a40a5a73ec465b8f1ea3370cbc8cd86ff25a61bbc023914aa5b742648f8514b8dde4af438391f10eb2452a96bd2d70e0d4b5696a8706a5b342648fb52d3889e4b4a96bc31925ab0a7470d52d3a57a412a968cd1b20912e561358d6898b31bc41da83b70dfa44e617b906c982309dc8f5519ba336130c260832f1822386c89c86f09fcf488c7f38c59172a02ba62cd2231fce02bc5ee8fa498233044378503f86660d6279cceb90dde499c66b80bd1c5530468cd84c309820cbc89c8e0718221c1c7818453089e1bbc95e807122e63a4437e8d191e723c6289cc70702423c0c229844f22721bbc68c92bd00e20a641528e0523d606a2781c6f70206412a89cc70708a6113c37792bd00e20a641528eb903522e9466b8f3d9f9e09c41ac519b89861304197870723361bdc22992bd089e1bbc0388f3d0dfe44e4703904705320a947818d190de238148f5817303513c0e37780711d720a9414c8ffb0de2488c6cb80230056381437686fd0ede36bc813866b0e013cf63778707063247c289cc32f23361bdc22786ef00e21c1c95e84c309821bc489c8c1106f63a4468c8f191c0b00ac79c86fca27344e4197919b0dee114c22786ef00e21bc495e8d970e0e115422584c3098212fc70d8e05257e0a9479e8d391f32429c379901f017244a49118f030dfa40fc3768daf1e7214fc3168c29205a309462c870c9e7b113c37782a50de24af4038812103523cf437e91eb1e72)))) (q (q (ReplayFast.packedGroup 6 0x4e7690492e2a3531dac92e902e990f321c375509da13a46a4306539ba252020c8ab539981e61bda9cbc6f70a16137c8414e559caa1d3473f53958de2008409e8e5ea36346c46b753939b5e4e46712829f0c593aee9c78ebb1e0d4cfe37f83e9267d4e3e13882771e0d4e3697b802304ee3fea9c5d1ab19d64d2a9c4c6f503fa4dea9c3d0991c353d3e7a7906ea5df33f4977900ca70b46bc66f5293a5ee4a4c0574fed9fda4cb26a9cd5f1aa54e0e0138d249bcb4af4229904aa56b4ad437a537fa6fe0fb43768de50dfe01041f58d270e0e0a9c0798e90a6931c241b19348a7034ccc9a64bcb86b62f2c1ab52878dee114c94350b1a1621c029bfcde50dfe1c1c1f686ed0eea1bc437b845326fe39dc380537f82463f1a9b9ca6f0dfe2fd48b4913326e54df634c8f36a6e324840b0891e9bcb3794380537b8dea4dec7e24cff9c6a33fc80b8d33201a28ec67e9370a6f7064c66b5179a2f21bd29bccc0b06b54dde8438bb91d4d47be19883331b3647ba9bac29f1c314dce7ed8d6ea6e3294493c503799ba369481b52799a0229347bb8a6719d249e29b7ccf519b53d865d98bb51ea53fae7f58c0499873db466192469c9339248244f2d9242443c48f4f758dfa29047ba8a4b1e5949f615c927c9ae335c491b4de99c9233fc8248de8a16b1bd428190b49ad7478c695527f97ca2fa49444d3d866a0d5a950cf472541398667f8d329bd334cc7ed5009a01640244dd900d22324bbe71a9016a69b37e47d84edf98461c327c3cd01149a3ddc530927714ba4cb47f59015180a2bec7c58af716723e1a6f2cde51dbe4d343834edf9bca3b7c383829f0dee3bdc3ba92ef1bd14d9e0c081230de137966f29366979b17bc316925f99223c729b3c58b1dbe1dd41f583ef07c6349c9b387091de2497c0f581f10dea1bcc24c8bcd257a10242018e911d723db4712862d1906336420f8c931cc12f360f586f503e21bcc24c8ef10b161dd41f783e3179a34f42e183fd24fd2f360f886f326da189c77391171cc1497e37b8453210549fe87f8f6c9eef3ddc93f51f5a3ea497a87dd0fb23ea3ddc5e68d6a9aab2f346aa5205979a48128ccd0fb23ea3ddc8cc4d79979a35e26afd1f51abd33ee7bb8cfa9f133ddc7c45007979a401a680cf771a0135465e68d509c973ddc7254fdfa3ea43ec7ef5017a1f6405a71fce3f21f63d826b2d0fb1c7e359291bd0fb12ed34ce7bb8a24980b2f3454b4d119a2224c2689cd131205416e6888932a22b43ec4bc503fa1f625ea824cf77144d30c67bb8a28a65b2f3454c4d85979a2a6a948cd13120140c684a832909993b7e6f28edea1632ce488e4edf9dbe349c1f58707053e3a4407c86f7257a42c41f686ed0eea39dc818870906be0d8c37a92910de6361419a8ea30de20c540918f011fa248c499650318eea349c1f58e91257a39dc81883ed0dda3b8437a81d50de2048c0c053678b16349c9b38c311c4a4af47484edf9bca3b7a925c6f3064a0c9c8738f012496335a76fcd2707d63b7c74892bd21621dd41f783e318621c2438383630dea41240799290a09342c41f183ef1a4e0fac76f8e91257a30c438483ed0dda1bcc383835f0de2048c011935aa3f747ec1ac4edf9dbe1bcc712858b21620fbc1f193670e12412495e862726da3b9c66c8c95209a1c1c79cc3631eb541261f183ef1c4a162c9b3870921620fac693904908a634fc3838f390baa17641bc903e9dbf42c476f80f3216238942c583ef07c64d9c38491151a7e1c1c2ea85d906f2406a76fce250b160fbc1f186f708a634fc61887070baa176438483792035351684a8d449e73499c74886f51c4a0a9414c850309324db479c4c318b16468469e85c322153e0e7ac932b20d942c682683e32162389469e87071f064d34678870708a61dd41f58d271bca3a4481882c51fb20c9c78386f51dc2420c9128d8a9f070f8c8588d3d0b8633c43838e25209a114c2c583ed0dda1dd41f583ef1a4e442c7988f8318621c246f98edf1dfe381c9918d8b20b6303c6028cdb1d320c9c379803f1a6640c47b68f07246d3b7e384870708a61dd41f58d271bca40c47ec8d8b064e0cd478386f3251e1bd2784c12320d942c68588707269a413438384530b160fb4376877507d60fbc1f18d270c4e3b9c69f91a11be633642e884050e12362c82d86fd06620ccc19a8f7f1e123b7a8bcc325064e3c1c66b8ea7210e06648bc4edf8dda00fc76f536d8c4e3b9c6498cd8a16341342c583eb1a4e37948588707053e3a441628de50eea0fb437683ef07c6114c73b8d8321061bc47518123062a44e40c086fd0ba218bc6e187091b160cc49b5d22526d3366c37a50b1a09a162c2058d3e9dbf324c64a86f31eb6499c76f8fd9216240c276fcc93192a1bcc7ad8cf30dda034415382a51d523bd466b8f6d042e140c76f9087174e366c09790709e13426434690471e1e3c241929178a6cf370c8d084090c594d962e885d91a961bf2991ce0717f63bfa858c3271e0d437686e86f69f4b01a47d24fdb979a28f451d8a5114ca40146748fdb21622a648a593229ccf4c9c73353639bc23362766c68b1d994d8657a915324f13cb651a8a4724f32f3493c525b808e05ea68ec44f0a71356e7f18d5aa363344c8fa90fb1eee2f344808917125a3e144bc898b1ff235646b0925f11fa244c4948d7112ee) (q (ReplayFast.packedGroup 6 0x1bb47e892e2a8773a1484094399bf2428a9b5c33b26d54bf697e903aa86f370c74b86249f7b3ef437854359cc6048426254339a4e01c42625431a1be4b1a763c49d07d2133a775c0231dd63b1c7d9513d9e8e33d489e52819a4e0264940542fa412428aa16cf53256a06842664d9f84fe367aa03ceb7280e3ac2a15c2af0e11500e9128d8ea2ef1bd419d91771b36500aa14c36321492fb63848f5f27162fb47fe5427814239528f0d09723c150967808e54a3c309f4789527f9fa23a4e749906ea3d31a4c8154bcb9dee48942838357179647a493f91e0a8474e5c384542185de0d5aa0fd3fd20d950768b98dbf1bad4b8e01f92e2a837126c23184cea68b011c8e59209268940d67d986ed00e64a4c05786ff1f920a8c2a39034a833053405754179cc6048426754159cc604847c84f798e1212842518f789d2705dc18a8e92a8273a3c8b354119a4e4dfc3b892f70dd9503e75a8ced1f9944e63788123227150360a4932aa81716247bd5409806a02fc0765345808e06049a28176a80f068c26654058de213a401593f922113e4626f8f90a8071d348435187a30e1bcaa00d3b90df93d5e7ab86f29b7b36f43794d91997a40a29fdc6f305e60bbc03786ed0dfa0cf404680b127f636449ffcdf900de1bb469386fd24464fec8148f29197a433a9fed32b1a554fee04c814b029a48c473f53f989be397c0dc86f2a7ef398c83653f5889e18ba9f9c4a7098d414682886fca7e348948bf50ef9a323ca461a8cbd997a43ba9f7c66b0dfa45cc37853ed9ec61bd29f5c6010bfe362c0fe8708a7d342ac5f4902320714f9e6f391d0a79f140c24c93cf1e914f9624c84ca9eeb1af424e8cd8a1df333c7dc4f4f9e9e1bc27edcdfb214530061aa8c0106b146ce37e91b31f1a290451d8fdb149643bc5338f749bfb37f495151778dea0cec19e8d9b22ed4f8e18a8e1aa7c310b49b953dfa44237ba9eecffd1ebd36060e8817ea40b48146c050b1a162360299dd33b1b01447688e8d809ebf3d7c6c04d579aae36029edcc411ab94f663808cdd1d0a456261acc3521414dbe9b7910e9a2f4f5468b8e06a7af24b482d4bd391fa344a5f2cbe524da2f4c66b53d585320d8470351ada35a1bfa761cec30e014f4e188836907154f4692d86fea3ab425c3aa91d4a567062c95952b786224ada9ccd32509224e6296dd2db0d1a1bfa7a8ce911d720a641528f50a2a315b42b78622a4c32124425926122a14f3e37b844f21052f765ec8bdd25114f3684c8e1aa797360c29c8d1b1c89455e993906ca62b407c8eb9314a3eb2fa477f4e2f853238ba88ac35f06c24cba81fd0ad21564cba870c02321c13dde6808f76a093114c27790829863480c9c050f39a92356443c8877018a43ca996ca59047a295a902c709240a42c26c2cddf20b134ce2b48f229c8b03cc10851efa3de1bd29dfc6f7257a4efc97a4d159fd634546bd4d779cc605fa84bc281212d30169118407011602e25e7ceb9179e3a427f0c277065a0d628f3d1e70dd9400684a8df90d9a0d6a5e9cbd3016935e66bc9000a00f401c7f04d519aa23f826bdcd7b1809416e82d8d769a2334447224d139a2624626b3cd13122d4a4694889169abf357c6b35003a00634ca6bfcd7f1b0935f66be932c9a0b34146184d039a0641226bbcd77207d3916722903e9aeb35d488a4f859f0a44526b1cd6323e94dce377927b20712fb65f69372a2c345843794bc79e261c027c1c4911f05435e86b87009cb3175472c51a3a3461c0299cc27d26714ebe9d786f6a6cf12449b35359a12a4d625d1cba31b1d4ca625f93289bcf0f9c6f3530ba6161c1a72dce631cb537d684a8df49cab395437953bba7761bda9bad3750e0d4a8e9518708a64342549904eed9dda1bba886c3f922193df67128f7ca5b3425496c51a38cca1a247d85269a2121bf29cdc92102d6247a9e2c6f1092200b462c906d1a561bb401f932aa363242c37890f7276e46c291bca4f2366290a6b9cd73246d3de66e18f78a2df45bc13793c4a5931c2435c92c9242540168028d849c8339046184f6f82ee0c549184fd39fa61bb2962c7010b1a4b129adcc5d26b646347b7526389c23e426adc6fd278f4f249e351d38de63c048e98cdaa4ef49dc6ad9262a30f02348c34bc5978a00ac9cd806524d133a6039901e9f1b3e3467491a314c92f165e28bc700e6455a9e4c7010b1a199c7d853c78e023a147655263a65a301493152ab9b4a4aaa9e2c091016d33266638cc91d3540ae380858d20554efe3c0907e99ff17bc2fa8cd8a1ef44cc67690f69e5b1bd44dd8f2d201633fa8bece2522f92f0e5e193bea7873eec66c53399cae09fc99c862ca78305840bf51e7804a479a5f2cbdf17ca40e29dfc27122cd4ef68ab86fca77734e43bb907ea773174478953b791ea4b9c479502b8cc237426b0cd6123e94146828876b205546ae8d58cef26954ed695e907e986f30cc61b9084a767051c73f514f8e123e5c8a751618dea07f47538d23018245829d8c2351ee1438687086eca75f139c94750e18056488c99390e10df94eb601f8ea2a7571bdc2758d38979b2f3437f53a9807e4e9a8dac36923694e9e378812300463c249958d2a9e131bc40118f08a74b4af40799082a6cf00fc9b351a98dfa40ac8d49050a74748247808d2aa7431bc472f906d024a3c029cfc2ef05e6) (ReplayFast.packedGroup 6 0x38aa612cc21184a1bcc26f8d392852124438054299842309437984df210611542258d3920464e948f886ff0e0e386c14c829f1c4a47dc82394290de24ea43768c2b06d251841ad835517aa3cdc13f8e8f24ce1bf468c913b0d321c02615c7090de61bd47ad90a51856313c6298f7f26620d648fd835b212e1bf499991cf0a7e3b7a629c6f30932137c6298f57184e3db2a14c6f3208e1c1c1b1835f28521bd43788f21231a04649e04f218de21bcc1ad8f7f06623d5c904906f02fe3c8489e4c25a3e21bfc3838e1b054a0a6471291f71842475c6128c2909221c02614cc2123ee386c712870705320a948f886ff23ae30946148f7f067a0cd47978def1d1e335c3848ceb0bfe370c3788c5109d214a43808ea1212e3a5c9344c51a7521bb41fc854b0de231449d2908308a6115430c861d225202e480e86fd258e32a434d8cb7211e125484f8496985347c437f87071c360a64712835923f60d6c84b827126721bf46fc91d51d1e187495e845301724b1c3784c258e0e34e483f93bb257a112c22784550de251d45e2909704e24ce437e8e8f1dd6335c30e80b90dda33ac91192c70a7e37e49988f5d0e12370c1fc9207096e12bc6128d5d1c0a30a468c8c5324ce41a2610cc211e9e12443804f4f8e0e3d3c193909518423bdc6c584df0a063e6428593bf1b064a0c77f8453089e0a647e2903108ca1bc43768023271a47ac7534fc58dea0c9c24f8ea91f8a348c5f293489b171c1c7a78327064a308477b86f31b163bfc14c82a723ae1bfc718937b04e20cf41ab8df9171538c677b8507244a38c47588bb51f9a3c126c5c6f30e0e0c9c1928ef7215642b480f8d8b0dea0d8c384943f0de1362e38390ab215a3bdc912932f0de151b69c7827128d93d3e6108e1b23e2411c37f87071c4a3d3c37a83630e122e2c7828df90dc24ce41aa4f4fa44a0d6c6fc8b8a98433bdc3838c210a463d3c2818f990a163bfc384829f05320a94823832522ee363c6c5870128a23a8437882c1212e50848bc4f4f9842148c28e8ef70e0e1bcc7a79095064a0c9ca3886f5262a1c049ba86f1287e2fc41b48165236636727a7cc211e9e1bd429187011dca1bc27a7c5230e0e489470d835923aa0d6a610cef70e0e308426f85031f32142c77f87091c4a0a6415382a50dfe411c19291772512363c5e087010b164efc6c1844f0de23d3c1ab8df927023744344940e9e9f1c1c19286f5069a4e3c13893391d4e421c74782c31ea205b40b1816500763d3a610cef70e0e1bcc61086f5214e0c9419393151abe13a428f86f10e024dd4a1f83692616059414c8ea1210e425c0688d1381aa459a9bac6f50e0e1c24717833506c64dd49c492891dfe0b04a284d5f93e630844de8999126e1bd488c8d110e0e429c194897f131e3fdc7018e410de60c9c98a83251aca3ffc72590f11a92469477b8b5716ce4bd46c18453089e21844498cdf1ac2357c689892d1f0a262c7fc8e371c9228f47f786f1121643d44898d53125238d46b89017130e403c806900b19fa39847bb8d01147629345288a671f1a3abc38490b1287e4d8414f930a9d5f1bd438386f3064e4c5419490951dee38bc19a836327123abca0382712822132a8d9ce632859429e61086f50de6429c28f86f11dca1c02939d09704e209dc9398e829dcb1c1c70d904723ae3a841b190ad212e1c241aa8ee52319429e61086f513e626644de8937223234446b28fff1c9643c46a486f3234a2d5c97a8d8308a6112c227845510c2224c66f8d611abe344c4968f8513223fdc7018e410de2242c87a89131aa624a471a8d71202e26344c48ff9202238dc8058e491cc228f47f78b670e0e386c8f89047053e0a6437f8a6d06c6429c57a8bc50e1242c48a991b2a8eb0d64a39c33d282530863798ef70e0e141c91287091c5e3b147328eb1176a3084192832728e2147c378931b222a1bf477f8fcd1b5e36c46e88df9206551c63838327064a0ca484a92250a0e1c243798e2f1d8a399477b8eaf2062132c73187710dda00fc0bc8ddf1b1e44543784c21976a35b41ad918d0de145ae2c687009d573bdc379922519d209dc1388eab22d53f2639d9108994f15146538fc8a0571c1c7628e8f01714ec611d93b09cd71c042c6846108ce39ac8158ecd1e3d51be394946ea337118c746919b184133a60578ce9016151be8889302a8db3a3c81c546b9db607540bd4f4b8de205d41888f4aa8131bc438383150dea5024898906d00523d3a898c1732261511e3798cdb1e02511aa34d0991bf242541a283771d6a11b48274d959a32365291cd0950e0e5114a088deaa85f0ceca1751779dee48948bb91ef2471519e7479112a8cb0f1c2fc9020a8c7035c0bd51838dea460c7bc941702fd518617782f3289d517e67f862ea8bb425419484ca9e733af46e18dc71e721c22a2dc6f120da397c5fe8f00a8b3389477f5457853e5142a2ac6f50a0e3e5490f5453864a0ca484a835f06c63c0437a8d35099545de37a833d1e0e45daa28ce25054e3a7c31353638e12126c24e8e8526c5513e9048d9ca89b3e4424c944ba3361342a24d09506521312a23c197260d511684a832927c9510e3628f6ca8831c1c1928e1aa87f439c77292aea5c71bc438383630e120da47318fc71fb64c0c37f91c7231a1bf42c4909919da4b8aa1ec32909954b8e731943b08da))) (q (q (ReplayFast.packedGroup 6 0x137c86e920328c21bc280cc70706d20d8c1b58ebd250e4c543788bc505de463478086fd0e02513c6768e5518624064343919ea117308494390f30e0e30941938325212a422c712829f05320a9c81686f309be34e49d290230de2507437e8daf275a0d5c7d986ed179e3f3c19c92831b7e36725e7c6ff0dfa14fc88292231efe3a3c66b8bcf016a3464042913b20d63db4624870121aa1a746629028a75b1bc426f86ff0e0e0ca484a909704e24ce47478bcf1a321c0437e86ff275a1bb429f913b24161a74963905127ee32047d7502d8e0e422c14c829f1c4a308494390f3184a0c9c98a90af1d1e335c675902d257a1bc4a338d3d22121c2437e91c523b636c2a33d0971d421c02816c707054e1bfc1bc82991c4a4a1c193909522ce44a405c86f1212e0d1c99c86fd2446008c6d8861d27d61bb429f902d190233641fc901ca50f13a42299082a11743cc3838c251dfe0d8c384836906d60c9c19290951842422c37984df250e4e94811946d28ce0d5c7e783392506513c378508ba1e61c1c6128eff06c61c241b4836b064e0c946109315215e3c1c7478cd70326422c77992bd272e1bc48518f0117624abc72a4ef3a226113c7799397016a1bc41a39424a1e71c0437a8707184a0c9c1928329212a3084879834d068a4eec24893ad0de21bb417b93330dfa30ac693937f0ee20fa41fc8deb27f614a4256923f1c4a0a7ca288ea126da343474b523f8de64dfc69386f105de12443838eff247e48bc762809d06ce313a917c0b30296053473f817f1bf648ba91fd37f1a4e48fa9fdc6f326661c1c9d2916727f64fa69f48efe985743cc9dd86f126661244612834d0e0e0c9c1928c21185613a426f86f3219e3bfc8eb93fb0e76036c8e780b2a7f71c1c14c86f305ee37e49e8916728264fec84050cf89be1bcc27486f105de4eb437684910e0e3af486793a3189e1cec90a4c2ba1e64eec37882f70dfa4eb43768491184a0d3437a8707064e30849d29083289251146fa845321521bcc7e38c2b1dfe38949e8913a98571bd43838c250652425426584a5288a1bcc9dd86f11bea43cc17b86fd05de4ccc9d686ed09220d141928c211d7a37ec7808c4f1cfe30ac7178ec4a7773094879834d0e0e0c9c6108d3920fe4eec26f92bd0de21bcc9c093d11dfe3b7c69384ad247f459c5e4923ea7a31c1c14c82a722ce33a437f80dd029a1a340bb4edfa1e6308469c86f1266637e46e89381198e4eec83f92bd184a0d347d986ed05ee1bf437a8707064a0ca484a8ebd2746406423290d3098e1a4c2528edf0e114e8e3838ebd0de23ecc37682ef09be1bcc8678ce906ce4e8a879c6f50e0e3094194909521e64eb437693d10de6137c6f5877128894f4687993ad0dda124437a8707184a0c9c1928329212a30849e88d2726fe1dc41f483f91bd64ecc712829f05320de415391d70dfe162c6f98529095a51449b68ee7222e38aa6f9d0af0de242549d284cd282602e4252834726724a5473f8dc31be6051c6fe53b3984a425438383290dea43cc9d686ed27a21dc46f583f907d20fc49bf8d27215e1bc42488327064a308477f8ebd1fb64ecc29484ad247e38ac07a927b1db6011c37f90ff1a7a0d5c7bf914ea1ff3af484b80ab21fe4e841af914ea7671c1c1938329212a4e947a493e9282640e4252901f068e4ecc7fd53d18e0e309485793ad0dda0c9c61093d11dfe0a7c14c82a71d1e335c37f8ceb1d1a14a4a288ea1212e34f41ab94050e12476c37e4e8d8b161bc43838327064a42549d290831bea3a34a2484531bae41b4851846d28261bf467c8cdd212e198496353d18e0e309485786f109220c9c1928329212a3f6c7319435282a131c2748529094a3b7c384929506ce307480f8e8f24b605ec37f8d191c0a02e4059827f27a21bf294ac6f11e0250bc9d0929506ad43ce3838c25064e308469c907f2776137c95e86f10de642bc879920f285212b491f520f8e0e389414c82a723ae3a3c37f80b90d1a483aa14cc25184234e4383907f089e0c9c9dd8325285143ce3838c25184234e426f86f3215e1bc483f844f257a4eec19393a90dda43cc69384ad07d20fe477691730dfe1bf42c5853f247e389414c91d7282602e484b9339244640b46408cd91926343664a8e2aa47f349c3838eff27c248fa879cc211a72137c4cc8707184a0ca44bf893712161bcc37890f520fe113c4498327277621848798d6111fa244c8d293a9215e34346a98e471ae2261c80889f313764a44497905b131e3fdc7018e411c7e3ffc7258f8513163fe471b8e49147a3fbc95e8325212a2d5c5b394291c4a0a7c14c82a723ae2bd45e28e8f19ae504c37f86fd017233ac84b93390b164b1c90386670cc24d2c6e18f2d0e123d7c87b8ffd167235baa14c4df0de642bc37892bd0e0e3bfc75e942906ce2fa4a1793a12072029c1ab50af84e242ba76fc4df0de61bc43838e2f06be0cd476290e8a803114ca0051cf829a05da627cc4f0de14f462c684df0de609dc6d191e10156335c30193a119d633fc60e93d0a19f0bdc37e9223029a37ec0bb817f231a433c0b084ab20d1314e7c78e2d20bb128c82e4c4f9e0248246954c2b9bf21c1c911814d1f8e05dc37f90cf258e11b42e391829bdb1bd43808ded21a6128434390bca8531bc495e8707203e3a3c05c8eed1b2a4dcc37f8e050956) (ReplayFast.packedGroup 6 0x4c6c6608f2f19724a3484b83591e2a1bf49ac8707064e16348198ed32102426475685ff1d2e467c37990b7238e4c540a48e54a16f1bd485b8d771db94a3637e858d20a14616742869b23093d8e3798ced09421bd47b1836903ca474a97bcd2726fe0fe497b86ec9a6b126437981f11a69519e61284eb0e0e519c84a8351064a0c9c9469049274a4fa469392831cb649fc7ed80dd1dfd4fa62758707016a459c8eb93e8a51b3094a3383490e0e0c9c192928d09d63bdc2919473280e398c3808fbd1fb605dc3788eff01b639647505407a12a40c42699406a8e71c1c8eb901f21563bfaa33cc250e0e386c8f88e2505320a948eb86ff28ce4af42299473212e09c499c8e8f0c3a02e437890e10e01519e152829928ce0d7419a833d0e12335c67594510bfe495c7508700a8a30a7ca288700a51b3094275928d27564bd47178eaaa8e751cc1ae4e2f89d61c1c84a832906a20c9c1a48e2f0dea4c5405880b51a4e4a0426984ca9c5f1c1c28185070e1238bc674928122cd3aae3788c25275613ac97a928d0e0e386c823829923ae2f1472c86fd1b5e4e4c75586f506c61c2437087010cd63742755cc250e0e386c37884eb25ea475c72c928d05322f1437e8daf2756411c7cc91f10dfe3aac8708700984b30949df8bf71bf242643838d6d212a0ca41be8377069a308c901831906221c0437f858b210240d494386f127520bdc177918d0dda1bf49048ced0a7e51a487786f309be420c9d29023279e3d2437a8f63273e366c82c8d191b3244ec30f9292a1df309438393bf1ada308c90183190dfe1c049d486ed0de20bdc37e853f06220bbc9049035250e37e484c858b21020d141a6832706fa0ca484a8bf7189e3c0491192c7205231ec8779231273e1bd46ca84df27fe39fc04e8c56a1df1bfc376853f21dd315e8b38cf31d2e3b7465e8f291eca3a426cacc250e0e4efc6b68c2324060c6437f87010de20bdc37e8df90b164b1c9d486ed0a7e0bbc81a909921020d141be8329212a2fdc84193a5279e187c9ff8d95227540d63838c25277e35b461192031bf2426438083190dfe162c84083111dee1bc49d482f7231a1bb437e8ced0a7e51a2611d3bf1bf2309476187069adb30949df8bf71bf242643838d6d250e1bc417b933318624e0438086fd2102123c249831906224ea437f86ed243e1bcc26f9083274a408c611939f1a3244ec712861f1c0e40b481a92c706d644141ac4c2388961bcc26f93a90dda309438383190dfe1bc49df82ef0622482417b86fd2666426437a84991846425c30f835922763c8c7bf83c318ae3d5c7a18f6c98471bf49d486ed0a7e1bc46fc92c720a2308c9fe8c5b0e1a3ca46178c2d2109487e37f82f70dfa1bb429f918d19da0bbc61892091bf24ccc8408701189e488c9638c7b212e171c1ac8f7f066a1c24742846d186a34649cf81810dea058490f8c370946357461e90849adb30949df8bf71bf242643838ef71ada1bcc2818f990a16381c38482a7054a1bfc380858b1f62148c8ea91ef06b135b677b8c25277e2fdc6fc90990e0e35b437a86f105ee4ccc1778c310e021bf418c8311189e4e7c9d486ff231a488c68c86ed258e447c29f85bf25c630d26b6cef70e0e140c28392250e1235b49ea8ec51cca3dac75853bfa77e309498086f323264254383832906fa0ddc378832717f6137c61083190e021bfc2c5849122ee4a1c9d2902320323d2424f92fd1d764e3c8f283571b7e034c19c8e92a2ef1c1c18884df1dee140c285852322ee1c241ab8d8f2512368c5d58bc1058602ac0539408a77f309498086f323264254383832906fa0ddc1938bfb09be308469c93bf1b06113c77b84df22ee3d241ab938f1d51464e98086f309be308461290990e0e464c5ea835b24e20d5475d8f7f212e09fc37e924f253230549d286f1205a389414c82a727263a3c37f92671a3240845e6913b0a7a14ec3768dc90046397c8368bfd25cd305661287071dee3e64285908726ee1c2460a8331062a336a980cc21184a1c1c8578ebb26020df45fd8bcb0de20c447808e5f179e420c26f924b284e0d5a5e7d2bd089e40e405393ada4960d5a5e5c707260230945fd8377184242bc75d8ef71796421c7a5817102de49fa816c7071c0e0daca364c218dea30943838c210de6137c28193a52032464a86ec0a726e5406626f909506520df49e75193984a1bcc28184df1a72408c938835b06aa425c13f86fd249e1c0413f86fd1efe1bc428184df274a1264383849127520c5418c83110dda4b3437f8e5f20de4b1c05381732412505434d8e9106620fe41f48de11c4a464c3844c218e021c1c6128c2106224e84925908b81560d5a610cc2518422fec383837d0632492c37f83571eaa162c84b929721e70c449d090a3014e05cc7484c2186b630949258706a6033094383835b24971bc418a8311285d2f2e61287071dee140c283922517961c241ad835706fa0ddc5fd827f27e2363c37e8c0f249e1bc492590e7057e027c04d93011b454a6618c9298a88b137ca224c258e0e30941938c2121e64a1c845834d20324af439d93a520fe137c37892030de6471c98a814d016540661a2834d250e1c1c1938325212a406486e86f309be34e490186f1238e36fca0c50dd8e0e0a64943916701ba1bc4177870117f24f4461850198e0e3bfc1b490190de6)) (q (ReplayFast.packedGroup 6 0x2e6629084eb09be13a49b9852d0de60d543788d3d0e121c1ca2a8327215e0df45cc870123ba1bfc67d8d4ca3bb0a7414b91c51e26477466b4d4d8dde4a742c486ed18a6410c97083cd1d49314e1f38fbf07ee04048d04be9a4963bfaa2ac355064e1bcc69e8357215e3894a2a8be924963bfa5f4c6f1215e0d5419386ef01e6504c712832506ce2fa2a2ace250e123dfc37985f70be2492c77f8ebd1bde180c6e18e2919d6335c1b586f528aa314a82ecf8f20b94dce13f86fd04fa395c3839373249e353494b83190dfd353629684df0de6353438393731c4a1bbc079831521e54dce29684df0de635343838e250de2386c1a393729a9b09fc37e827d1cae3c4c3804b998dfa00ac13f8b990202137c27486f301624a9c3834b998e0e1bf465c86fd04fe14b484a9315064e0c941bc8b6709d6137c2748b5726361bcc4cc833d0e022e6467dc0f30532504a5ccc6fd04fe0bdc0158e250dde2e6469286ed07e23a5467d904297331bbc19a87091c4a189c7738fa10bfe38a483a8cfba1ea242c94891a510c235644488d6111fa244c497905b067a1bbc9328cdf1aa6391c6ba899112fe38fc7fb8ff513163fe47f88cfb066a1bf413f82f70056290c6eb8e5f1cc64a6c09981b9036606b426386ff14de4424670829709ee13cc66b89bb12423b5c5cc8e371c6a1bb46a68d051ae60f147ef8b8f130e24dc807900d2012400c68192049dd7389414f8101053a1bbc7df86ff2086484694d9210a6e714b4275931b06ae1bf49b98eff1c4a4784380537389d213ac98d86fd06ae42bc296852109be0c941938ebd06f23e9c98387090dde03cc9b98f0106d20d9c3808cd71dd63a3c81591e10b1a33ac777917d005a368c6e18e2b095631ca9b9c32709be0de475e84eb06ae42bc29086ef01e6397c92180a1014e1bd473f9373094a38aa8c0c3251e023af41938df905ee0d14177918d0e021bf4676858d269a37447d3870921ae1a4c37f8ecd24123f1c8c086ee9f4f07c488a51818e0246341779461241234ac0bf8177005a008c9788bb91a3232b469791811f4d4c4e274901f1e02137c2758e551efe0cec19e8347068a37bc66d8cd7032233ac76b8e270dda079461286ef289e3ef472f83c5237a00b46398dc2a87f3bdc28390ab215a1bd480f943ea60f3bfc380931509d63d54227931b0dfa0d5c26f8325064e47842c692730e120d8c1af8361222a1bd4780901f1dee4c1c2529313214610ac7319060a4e7113c72b8ebd1d0649cc1f3836b21561bd49d1ce2d1f2a104482e53d18dfe4bc4935503f9dee489481f526f89d6309470087090a4214ac92184e9064a0c9c84a8df9069a4b0c9378fb3016a1c049e886ed1a4e163477f8dd11d7a4e8c3498fcb1bd950661a69418a8cf30941a79466a0c342546f584c7094a4a525f4cf010dde2fa481d90391a32011c69386ff20c2398c9048e0505de397a830c6ef06d61bd45f490391a4e40ec1b087091e02418473481711c3634ac8379445013246345dc8e7ea0c31bbc6128211008e1bfc01f86ed1a323c0419d81b70356336c67690611b6a1c042c5943b1a5611b47025061868a4a52734c0470dfe00fc3768d271a3234ac70280a708ca0d641bb817e9b6b426470d53098e0e0ca4911802300564bc498486ed0dfa49ac38483c70a7e118c2368db525ae39a4712829f253a418461e8ddb24e23ccc3808df91bba3a1499b90c12185376e6ed87009cd31c1c70d9099248a1c04742940b210237e4938530980561bf401186ed0a7e4bc4935922326121c1c19492d71cd2389470d9099248a3d947bd8701197a4c9c8144e69a5e2008c37683c71cd2113c2234e698e0e0ca401586fd25ae4c24911802325e21bb41e3853f1b6a30f43808ddb80561bf401186ed0a7e16246ed90e0a6134bc49358e6300561bf498480230dda14fc9119315246a49c479987010de637e419987070b1231ec98a8e69267a3e948c681a9031e063466b86f519de0a6c28192a5269d4a6e1e3929aa80f0f348104d0b855e342aa39c6ef19b217c490e527f8b9a1bf26edcddb192e417a977c6f5137a44649774e5b8b164a5a743c29d1d0d34ee69d86eea36b46d437a4d819b02411a69dcf8f1a752eee5dd8d369aef35dc09086f0a53f3bdc0da929e9aef35dc38353e9a01640244de93851aa54ace5da918c9e2f4e6c9b8918ca56f42140b59284a53f41fc95e80b09aef35dc26f86f29aef4c546bb84e909d612e425f86f11e6649c45ca9235253e0bcc38487010dfa4adc66d8ced0312432c03b8fa50dda3c5c84c9245232a50ea95bc27d262a0c4495b8fa5035206bc9598f0d016a0a6c95e8101071641fc9018dfaa56f0a5495b4d7784fa4c5419d835d05de1bc28e4d1c91d914c561948706a16f0f1c37652cba59602d2670cce10de9467e080821098ff31fc91653599e02377c60e8d8e9e2b1c048cb86672101320e07f80f10e15321e68c817c98fb31f48288c81190d3ba637e8ee920a1462637a85bf1d2e171c61b921ca8073bdca014c7d98f231f43755237947a48da946c70706220da473a4cb989d647ce17b91f29bbb377437f4ca19946326c65090cd0e121a4c79b931b0dfa16347978cb919824a348198ed3210242648c486130c36171c30c85ff190633dc78a8e7b1f421bd468c8bf89e2b328c64d8ca1219a1c248c486931e6e) (ReplayFast.packedGroup 6 0x35a465c8f5d23f649cc3768023024634ac0dc8ed71d7e02ca939c6fd24e61bfca23929ca4e70c6472891dd9c4a0a848ee54479c4a3f629e6d1fb089e1bba7aec6f109be47ec3778f5d0e12113c9e64f5d8de60cd41b0835f1ad23d741ac8ec505e60bbc13b944719ad4f3638093cd24e647ec378928d02461bb409281191d7a4dcc26f86f324a20d641af90ad06d230741888f7f20fe37bc37a84910c0644b468c817aa79b1c04378933327994a3637891fb0dde137c3798cb90dfa4a3438093cd05e62fcc999927306b2493c26f86f3066a3dfc75e86f109d247ec9b98d2b1e0206e48568c1d016641fc6f78d270922185c8b6817ca49f137c37986f123f61bbc65c86fd249e1c049e6933324e60d6419a8f7f05e62fcc75e8d2b1e0242b41b48def0dea32542088e97274549ce8fd86ef04fa49ca9e6c6f119721bf48fd93cd0ddd2fce8fd86ef0de232e437e8bf305e64f3693883550b1a49ca5f9d37317e642b483f84911bf52fce3788cb90dfa163426f86f30de249445f98ced00461bb48fd86ef19721bf49468ebd279a1194255846d1d0a48d428e944f217205fa91ac6f109be1bcc9b99234a79b47ec37784df0de61bc465c924f0dfa4a3401680230dda49446768bf3279a3af49b98cad1d0a31f491ad07f1ba250fc6fc827706a931f626f86f30de249445f980230dda47ec37792f1005a32e437e851d09221a74a278c7d0dea10447c785431e76409c21785d324b60d6491a8f36995b1bc401186ed23f61bbc978802d09be1bcc65c86fd251a4dcc3458545195a329c6ae8d19085e174c61e925b06b248d4914937d20fd4f3637e86f1279a50ec3338545232a3ec463d86af0922513c92a5251a31a494466d528d8de242641888319062a491478086ff0e024a34695802324d61bb49e6c46308da50ea946d2f11a55493e37884df0de647ec377924f24e20bcc177928d06220c6437f8c4f25e23a22946c4e9249e09f41ac86f109be1bcc8fd86ef251a34647648d2725e202cc0dc8d2aa51b1bc492784df0de649c4380928d05e64dcc90f851d287e4d3414d93cca43f41fc2488176a51b4ccc3785229a6d605e2927c6f119721bf4927858d0e01493e3788cb90dfa47ec3778701249e1bfc914907507ce496a914c3191b55493e37785f90b163a2477386270bfe38a2967c5c71e2543462e38dd70df93c3624887009caf137c6bb91fb0dde113c98a93730de6395c25e86f119721bf4786907f0e0e434471285f91c360c6437f50d1a62a35a437887070dde113c82191c51a32434496785ff0c06493c31187012452171c24882f31cf64e9c37a928d0632487a967c707089e4c5470d92cf0dfe0a848ee8700a1a3346484c847f21a13c3628e93150de232e437e84bd1ad235dc8fd86ef0e0e3c347128e1b1c0e4264927938124e60d52786cf0d0a0e1bbc227907521963bdc03e8fa52156338272bc6f3262a35dc8fd86ef0e120cd472b51fba6e6309272bc3591cae47ec37e8701089e396c78986ff1c4a49326b4c2711ad14e1e7128ebd1c0d4c3e18892bf261d4dce29685210a5613ac26f84e90de61bc49b982f70dfa4e1c66381011aee3acc3778707173602349378b949d67040437882f70dfa4e1c379870726664d3484c8b9b011a0cf45ca80b11d6642540a5814d0dda395473f8eeb0dea129477f918124a637ea5cdc70702021bc43798b9b1c4a0a7414a829b19f61bfa5cdc6f10e0e4ccc9a690990de6386c77f8de3068a46041b38ec519ae459c0588b9b25b9331e27586f126e60bdc37e852b1b5a37e49998dd1198e426429684e9270e1c0417984df0de614843838c8b0b7e171ca2a91c52036496c8f493f30dde03cc7d991df0dda3ee45d18e1b1dfe460484a83691dba1bd25d1c4eb09d21bc417b86fd09be1bcc14c91d7054a49bca3a501b8e0e1bcc3848335203607c419391151dfe2e8c74c8bdf06424cba9f9c2f70dfa47143838dad1bf24ccc6e88cc721324e1c38082ef24b6314c8f486df1c5a41741b490471dfe425498a92e117f236949f98ecca0bb426438082ef05e6336c6768ecd28c138b637a8e2d1f2a4172a2ac6f126e60bdc37e85c70b7e1c1c2958dad2132137c37985211c4a386c77f8de31d7a46041b38369203e1bd4a2a85f11f1e3da474b5455a6e61bc417b86fd09be51543794c8b8e0e1bc49b982f70dfa14ac6d69099266614b438082f309be1bcc2908f130c4a38946458e1b1dfe378c1a28ebd23020d9c7d38369203e1c249d194558dde03cc93753a38c4a180c37a8e831c524e8a9c3c70104fa395c1a68f131b5a38949c34d3d85ee1bf4380868d0b124d329b9c4e909be1bcc275852d0a424dcc857835506ae34f484a8f7f0e121c1c193832528aa2e645f48ebd06ee3cdc6f78d4d0dfe470437e87010de21bcc349868f0b1a43cc0d98f0106ce335c675919f24b73c4c2e391a0a1e73af437886f31cbe008c37690f3285e307492d817b0dde314c7d550f39f9646f486980f324854706378802b1cbe06e4780910906ce30746938e8f19ae410c76b8d190c061bb48e0817a9a9b13ac9b983570a42137c37986f11a7a14ac29684e906aa1c2438390af064e0c94a2a8b9917d23af479b833b19f60d9c7808cdb19da1c046a686fd0056397a6a6c6930b1a3a1486a86671f6133ee80f8cd71dae1bb494e80f32825))))) (q (q (q (ReplayFast.packedGroup 6 0x304c37f8b91234e05f25f3c36b17ce3b4a785d40f279a0c9c26f86f3203e0dac07f93b11da705941889088981f1c046fc8697181e4ccc7698d9c9cd71c0417b86fd1bf209f4379836303fa39ac04492a70106021c80f8f0b1a160e6434b8e191a5e052409c8f011bbe305c607831f01923b8c6419333058e3b4c5c8817c9c3306448c68c0f1c3139ae37981fd06c639548738eb10292052c0c980b31e16349c1cc92c1181e367438084911cd5353e37783f11d2a410c8548d4ea81f47ec3778b67281e1bfc8a086ed07e20f1c7264d578e12355c8db8ffd2026341a8a0d14123f6113c377514189be1bcc378827d281e1bfc9b986f50e02450424892ab0e1234f477c514196721c049e683271cae13a426f86f30de209f476b91410046503c53686ff26e627cc4cc897f121643d494891fb112221848d28d591ac223f4489892f20b6263c7fb89bb1c06390471f8ff51c961bbc37a91af19be354c7238d7513163fe471b8e49147a3fbc91b8f8d255e0c945ab893726e2048c6b88e35130e405c808900d201633f47308f771a0228ec5268a6714c640147f690151e120d1417b86fd148240fc83f848f0926313c6958c5d027204f49968a5d1fd63e2c57e92a3200e42c2951ca67200a45045318fed202a29747f58f8b15fa1bd43778f0b06be44cc9518d551ade3ff48498b691f0234248098af9288e35e2996ca5914ae4cb411f823919063bf2951cf5f25463ff460c8d6f14ae355281fc507207e347c8bf4ed781063b5aa07d37313e6395c26f899912fe242c37886f321ea4a448fd889109d221848d28d591ac223f4489892f20b6263c7fb89bb1c06390437786f5235e337c6a98e471aea262c7fc8e371c9248dc9e692af064e0c94380940f126e35c44c390112016398451d93711c6a405c8068cfd1eee34045268a6714c635fc227942f1c663c0466d92091dd241fc77b8507207e45fca15932e9dd33d549998df904fa3854377844f06320a74379848f092634ac014802300424bc43768ee902fa056c0af8bb91cfe027476280871ee24d5c15682c69dd31bbc68c8fab1d9244b43108ee89c674f3472b84e904fa1bc4a07937313e626ec26f899912fe242c37990f523f6224443091a51ab2358447e89130dde1bd48d78cdf1aa6391c49b8d71130e40448058e61064a4dc471a9017201a33f47bb9291125e35d44c58ff91c6e392451d8d01149a298c82d898f1fee380c720923714ce35fca178e1514821bf47aa93330e02113c18c8b391c7e3fd47258a3d1fde3e34193909516ae2fd48b48a5d1afa2f8c719835f226640548f08f5f1ffa35bc6aa900714de2bf42fc8f8b253a35ec3768fe5024646646948f0b2546306c94251e1a6e627cc72b84df133225fc48586f10de643d494891fb112213a443091a51ab2358447e8913125e416c4c78ff71376380c72086ef0dea46bc66f8d531c8e35d44c58ff91c6e392491b89371ae2261c808900b1cc228ec71a9017201a33f46808a4d14ce3ddc5318d7f22d229746be9015089e38fc7fa8e4b147a3fbc5ab850720fe123c24992731ade3ff48498b691f0234248f08a6f1fd63e2c57e901315f235e47f28f89233228bc51692490aaa157473e8fd31eba4ade37790750bee51ca7e9c6f51fa6128c09192b6a3c347ec377844f0dea141c37885f9253a1bb4091928502d6478420884171d2e4fd43018dc31c52481a939ca6714c635fc8b48a5d1afa40547c686f50dde35548038a6f15fa17e47c5929d1af61bb47f28123250a3e240b58a2f145a15542ae8e7d23c12f8e9b989f31376395c26f899912fe242c37886f321ea47ec44884e910c246946ac8d6111fa244c37786f5235e337c6a98e47126e35c44c39011201639847bb9291125e35d44c58ff91c6e392451d8d01149a298c8b48a5d1afa1c04227905b131e3fdc7018e41246e299c6bf8e3f1fea392c51e8fef1f1a2d5c38490b10a0e454c83f9015091e124c8038afd1f163fac6bd8a6f1fca17e47c4929d145e28b437685550aba048c9428e7d02d6478674484ad210950be8fd86ef26e627cc72b84df133225fc48586f10de643d4948889109d221848d28d591ac223f4489892f20b6263c7fb89bb1c06390471f8ff51c961bd48d78cdf1aa6391c6ba898b1ff238dc7248a3d1fde48dc7c693cd064a2d5c1a283350e1242c48a9942f1e1245a43768a5d07e235f480a900715fa3e2c7f58a6f078e3932957c2ef06763d529b8cf1727364dc49578f54a88f3f947c48a2f145a49242aa855d1cfa3a247aec4ad1c521b5c715540f8e021bd48fd86ef26e61244a078f55244a113c83f540f8de24ccca0752ab8a0e41faa07c70109224d346fc93731cae1bc48fd86ef0dea1c04248827d279a42546e8940f0a0e4aac83f92bd1f7d503e378937309be47ec37786f50e021a2c9e6834509220c9c192844f20fe3bdc81f940ea5571a2c343869325563a129e6c4df0de64f3438483351eba0d6265ccb6721613b2e3808491090a41fc3708ecaa79b4f347aecf5d0e0247ec377844f0de232e437e944723c14f368fd86ef089e4f3437883550e020d641798df919721bf426f86f309d235a47ae91fb26e62f8c93986ed0046048c9ad8d2b062206e40598d271ca21bbc9708ea297c741fc9618ef70a0e4dac1c58be3210d4f369e686f10e020d6426f86f309d2) (q (ReplayFast.packedGroup 6 0x33b48558eb4a6d72e5c9b991fb0dde4abc227907f279a0c945fa90ad1f9a141c37086f5238a389498552599f7a2e5c9b991fb0dde113c83f84df0de647ec37793cd096a398c957844f064a428c1889259178e410c8198d1926d605f292cd0ad0622389477f4b97a3f61bbc957844f279a0c9437884df0de62e5c98d86fd24b2398c25a8fd11c8640cc8518bc7062238949834e438dde113c379933324061c049e88e4306ee0c647a286ff223e17e49424e43a666398c1938325238e390c37a51038dea1bbc8818f8f1a3242140be816b26094a16773921ca7a317dc9674e439cc61bbc22790a902ee3b248218e4325c210442fb94371dfe44543845259972e4f3419290950de2137c37991fb0dde4964177920327a24a1497f91c7029234ba9e8c31106324f446275285a4b21bc438092af266614748fd86ef089e4dcc94286ff0bf23e8468c929b243d4a1672b86f124b2480c9579333279a0d342748b9726361bf41938325212a137c37991fb0dde4a142638b6717c54a162278d2707ce0fc41fb92f101661bb480f812319e634ac942943726b12f8e9b989f31cae137c4cc897f240624dc48586f10de643d48fd889109d221848d28d591ac223f44898f17125235c44c390111376402c73086ef0dea46bc66f8d531c6a405c8068cfd1eee4f345cb931b14824a444978f8513163fe47f98e491476292c82d898f1fee3fc472092371c7e3fd47258b8f0e02124c2478b3926661bf428e844f064a42545ab84a31da23adc0998f0101062f8c8d5913324e635bc8f093dca4b34f343788b9726361bf48fd86ef255e113c26f86f320662f1c71285f90dfe0c649834b978a3a47ec37793cd064a425472b86f109be1bcc1a28b9700464bc4376926524b24b0495b86f3236a4a5292cc33b1cc611946cd924b02fd49969b989f31cae137c4cc897f12161bc437990f5252247ec44884e910c246946ac8d6111fa244c497905b131e3fdc37793cd064e0cf49328cdf1aa6391c6ba898b1ff23fc47208e3f1fea392c0158a41171e008c37686fd255e0cd43849153068a147457a8325212a2d5c37a89bb1c6e392491b92b71cc611942368463214624dc9cd8cf91ae238d466e8987202e4964808900d1472402c67e8a4b1cc23ddc93c8f8914ce298c7f18d151afe35f47f48f8b15f62bdc5b38d56a56f1bc401186ed00561bf437792f1066a1c2422784c71dba128495b8701232b3a1434c9194972f4dcc4f98e5709be26644bf890b0de21bcc87a929123f622442748861234a35646b088fd122624bc82d898f1fee1bbc9e68327067a499466f8d531c8e35d44c58ff91fe2390495783350e120d141a3851d089e0c9484a8e3f1fea392c5ab906d1cbe398c09981ad03723c040598d27098e2e5c37a89bb0942128c71b8e49147a3fbc9cd8f091c6a1bb46b989872022402c73092b70e023a1434c869b232a376437e8a430dfe29bc5b39204a56f1c247bf90771e6e180c27a92b6972f0cd419d833d068a1bbc2278327064a2e5a957d3cd064e0c9484a8e570de213a426f86f323f61bbc13e92af281e3ac477d8f55215e388c294851d272a389c8368e5f1cc606b40dc8f010166349c2638b979a4e0da43848d9b249646d40f184f909ee2e5c79b8e8919ae36848d64e278de60c949ca86f100461bb4713906f21464a9c2328e54a54f4bc493586ff053a4c2a713d2f1064a42543798e63028e4b049358e270dfe4a9c18c870109224c2ca275395a72a1bc40fc81fb036641bc72f8e63005a00ac978926b0dfa1bfc14e83190e021244a2791cb233a45549ab822b1e21388e37884e91d623d5413e84df0de64dcc7118023253e4f3419284e904fa137c37986f1255e503c7588f551df61c2485f8e23004642bc1938ed719ae0dac27493731b364fe47a980b10a0e4ed2711d0bf0de24f347588efb0e12137c379940f255e0c948fd86ef26e6388c6cd920906d23a1c7a98507089e41fa743d1fb0dde4dcc77b844f20fd38867108ec89c4742fc37893cd1d623bec38484e909be1bcc7aa827d064a4dcc7118e8703663c0473580b1257a41fc28391b49cd71bb473584df0de61bc49e683251e02503c8fd86ef07e249ac37f829d26153a1e758906e9c4747ec37786ed07e24f3473584df0de63ac43788f55281e0c9c80f81b906d6388c9358e870dfd39ae37893cd1d62503c26f86f3255e0c94731846520de39560998f451b3942fe37884e9279a3ac47aa84df0de6503c13e909523f61bbc0d681af217e4bc49608e6320dd42fe71180b31cc6349c9604eb1a81e137c37986f1279a4abc192909523f61bbc7588191231a0da497f90bf1a7a3a1c37f50bf85ee1bf46fc86f30322463497f90bf1b36395297fc1912406366c7a28e5582fe3c3c73186ed07e24b02758d1fb0dde4dcc7588ef7089e41fc901940f09be1bcc37893cd255e0c948fd86ef1caa513c627939f06324bc468c8e4d0dfd3956a0784df0de63ac477b8e55254e4c2a72ad3cd068a503c26f86f309d21bc4957827d064a4dcc72a814902963c0405892bd20fe480c97f4eb189be1bc49e68325064e1bcca0783451d6234bc80f814902723c041b58e6b24da05940f14e6ba81e13a49e6832709be1bcc80f836b254e47ec3789095064a4abc1a28e6b0e1209f43778c0f1e163efc163844f17ce42341178c1f2762) (ReplayFast.packedGroup 6 0x42cc0bb516fa2de02da666c02b199a43827acc7071cc61bd437986f70e023fcc7e386ff0de2140c6128fbd09323d6437e866b0b9e43846b58f7b283e1bf401f8f290dda32f48284d6b8de6398c84c8caf0d0a05dc85986bb1ad53d6638086f70dea1bcc70686f1005630942818fbd0932398c7ac8f83275241b43768df905ea11b423192e71eae1aec8598cdd19a242027decfbd0e0d3a7e1538e9e9f7b1c047de858b0dfd3ef67de86f0a747163437e4fbd9cc63f1c9998fbca707119437886ed05ee4e0a91cd315247131861f38c60a89b3fcca2651e9a3d21c0270fd2e91c3d412682486f6a3db395c8f6505b8dee4f342298d829f6703cc7d986f09a8f1c1c75e8d469c8f391c82d4db39b664e8a7d3cfa70de53d8e24d8f62a473395c91c541da83a1bc2880cff32201461634c918498c33184716546fa8de1bc268bcd170e0d3f767ee86ee9e970c547a553e19a4e4f827a8cf510ddd500e2839402a7cb3fcc9f2540ba8161c029b2c5d526c94f569ea8706a3db4ba48f6531d9fe64c725e1d09523ed2f265e48bc2984b309437b4e5789ce395a706c6f71fe63832745c27f06a932fe65f8e8aa4071c1c7038fc127253e6e9bf8f9aa0ff04047df50af9cc641b29b7c16b26dd3c0e2268f02a4b337e46e951579bf2455a622c4c5188a132a5cbc6fd005644429bfc3eb26fe1bba81dd10d0dfd3e6e2708f9aa55f4abc3114fdda4ce02047ee8f07053240ea957c5cb234145762e78bc69c3f4f3470f536f82c24dba883cba1220d4ba62488700a5433fcc78092a0a0c73fcc8318f5720d6127c77b92e8a3931c1c14f8e1aa29317cc3768df1229247228e1c6ef0bf2470a7d9cfb322b94f362778e56a8631bfc66594309b8b371437951fb9f7e13126f4c6d11cad4fa67128e1a9fe713ac72b4ff18e0e0ca49264d75987635d28a2d1450e1135d668c83c502ed4e16194897e9caf395c3834e479ab2358447e89131252391c88c8d53270a1bd282dd2911ab2358447e8913125e416c4c78ff71aea262c7fc8ff11c8235c44c390111fe64fa46f4514b949a292c8a58a349caf395c37891fb0dde4dcc9e69095064a4abc2278b971dee496437e90af05de4ccc38093d120fe480c6bf8709234a1bd46cd93131f42449c68c8e6303014c4e5cb8ef723f61bbc22786f1234a1bd46bf8709279a0c9c19284df0de63894819930b06ee3af41b59312a34b4dcc4f98e5709be26644bf890b0de21bcc87a929123f622442748861234a35646b088fd122624bc8578b971dee1bbc957844f0e0241fc90189371f0a262c7fc8f17125235c44c390111fe639249f48e61147635fc384915320b6263c7fb8ff11c8248dc92c8a411c7e3fd47258b8f0dfa4f4499993cd068a2bd45ab91af19be354c71a9017201a4fac4dd8cfd24f232e29f5c6ef089e073c81991c51dce4fac73d50339c4a17e49198efe9aff4dcc4f98e5709be26644bf890b0de21bcc87a929123f622442748861234a35646b088fd122624bc82d898f1fee42bc5cb8ef70dde4abc227870120fe480c49b8f8513163fe47f88e411e2e24a46b8898720223fcc724923724b2290471f8ff51c962e3c37e93d116724ccc1778af5279a0c9c192909516ae07f4101820127161bd44dd91af2016337c7308d53147638d4525901714ce403467e8f7714c635fc81985f10bf22d9c37f8319260e2fb4a1b90c723c23194251920922052fb653786ff271648dc51d92791ebe2fb47fe8c4f1f0e00a40109190a60f113c9e88af507ce4bc4a1b8bed189d40ce37a86ef238a3b9c9428e7b1f1e12b46498e2aa15f496437e91fb0dde4abc22793cd0de2137c37990af20662f1c71285f90dfe0c6498350af972e3bdc9b991fb0dde113c72b907f09be1bcc9e690af24b21bf41938325212a1bc419d81ab0366397c837802d00464bc49328e631ce64adc37f83191e1a513c0b283692396416468c8e20a4b32e5c37884df0de64c6c17b802b0366397a5cbd1fb0dde113c9e6832509be1bc43799373172e41fc92c86fd26360bdc01592251f9a46d40d68e5e9f9b1bc437e802b0de63c0472f5259a3f61bbc957844f24b24f443805259972e4dcc8fd86ef255e113c72b907f279a0c9c19290950de2137c37992591f9a34bc8e291270e120cd488a932f057e4a22697c4df0de61bc49e683251f9a3c049b991fb0dde49646978b97089e41fca1f83351df239940508e5ea87f47ec37785f90dfe38949b984df0de21bcc9e68327172e113c83f83250e1250fc18c8efe9f9b4dcc26f86f323f61bbc92c8d2f172e113c83f90ad1f9a0cd491286f506224772893c6ef238a17fc6e186031c52449c26351dda55e1c042c6870917e247ec377844f279a0c94378937323ba1bfc2fc91c51f423b2c6cd8d19253605e28eec7010e12137c37990af23f61bbc22791dd1dfd3f368fd86ef255e496469790330e02163472d86ff061e4abc9e686f12066137c37991fb0dde113c3118e25260d34be5cb937323f61bbc957844f1cae41fc9e68327064a425437884df1bf20d1499993811ba242646978bf5215a3f3437091c51c4a3bfa697c7010de63c048c6932f1da234bc67690ab098e2ebc5de8eb51a4e0fc497886891ca61bfa92ccb9726e647ec377844f20fe4f3419383250de2137c92c8df9068a4ccc9c08dd10e0232bc9b5918d265e))) (q (q (ReplayFast.packedGroup 6 0x425c2ea85c10b9e172472c86fd01320bdc9fb84c9093a495c6798e8f17b61c0437f90c526c5303603786ed0e02484e6fc86f10de61c2435c84e31cce199432f93270cd6370483686fd1d0a337408c812504fe484c6f08cf919b64b9c6068dc91c2240ea6b5cd6b0dee03cc8254d6b8de61c2435c84e31ad61b5498a8df91ee61bb45cf86f100e243ac38386f30e121ae427193470242374c37f81a920de1bf42c3849f22c6370486f8f4526a233247b38d809ad71bc42e786fd05ee374a9aeccdd1f724d72852c03f00de3a42895c6fd0b9e19ac37f858b0a7e44ec813839d09c644ac316944b1dea3dd2a32d4650dfd36de66686fe9fbb00fc7ee525f8dfe33fc66c925f0c4d2e7e5cf92bd0de61bd407993ae973f2e7c7f9904a9b4f34640768eb9054e369a5cfc6f30dea2e7c6db937f214a35ac38084991eb2512c931937f1f7a1c1c9689095268e1bfc3788ba1209604848e68f51251606a437e91ed17aa4f148c793a905de3cec68c8f6e9b6f1c0485287071ad642549a386ff0b162e7c37986f5093230949688f591e7a36dc63b86f12122473437e918f173a38947be9387086e40e418a83111c563a44709927b02e64a8413b8d2b2642488c63d4b9d8de61bd438090a5184a1c1c6b58c77212a3cf496893470dfe162c24c8b9d20be408484c868925b2386c6a290691c563e5c15286b3185e10b464b927b2136336474b84210c0a4e428c7c53f0a821bb401f918e973b1bcc37a8701214a309438390911ad631dc84a8f3d25a24d1c37f858b0932346421a8e911d720a7c152829924f6335c8428e2b19d62e7496c936d016a14bc84b93c925a63d6a6dbd09509323d6479e84cf1b6e2e8696f904a9b6f1264267944b1eb23d469a386ff0e0e1bc48258121035247b47a8933d1a3238146db92b3a56641b27accd2700e2133a6b5cb9f0de61bd424c84cd0de61bd45cf8d6b0e0e429438084990652364c7ac8f3d184a13449688ba11cf23af4715842d27c240e46778fe104ee384c7bf92ca97431bd438392d106521bfc2c584991c4a0a9414c8cd7174244a41f88435085a1bb4715812d1b3e4cdc0d486fd20422e9c2a09070a2531c1c1948f51035204843784ba19a3200fc3768ba1035204843784ba1974244a437e91df22753d665cf86f30dea12647ac50a5973e1bcc37a84e3214a35ac37f8cd522ad35ae24c8d6b0999455e3798b9f214a455c3808c750e0e162c27186f50932364c26684d11eb241a48428329186e3af464c8e0724ae30e462f8c6f0d724fbc36a4c758de61bd424c84e321ca3db435e8701214a455c5cf90850dea12648348c6f8e121c1c2c584e30dea12646c98ebd193213342688329186e10b49c393371c0e3364776829f054a31bc1fc8c750dda4084829803f22a2334c9c88eb91886351c62a80bd213a1b72852d1570de6138c3808707173e1bd424c90950d564d1c37f904b0a06429483490850b16381c64c8c391eda1af43628cd91d4230cca264c399b8e30e492b9390a2af455c3798b9f0dea37dc6f5904a9bef1bcc37a8df719ab140c96886f69bef1b1c6fb4f5b8e0e1bcc37a84991eb633549108cdd2722311c6498dca9bef1bd43798499173e1c042718df722ae1aac8b29095268e1bfc3788dc520ca3db47ce858b1f22412c9ea8f5b19aa4cdc8ac8cdca7ab4dfc6939095268e1bfc2c593d50d5610b46e38eeea2df0a949c890970b9e45ba777c7071dde365c9c84eefa12a4d1c37f8e1d1dde4264a0593bc9f233e4482551658de61c2428986b922ca43947ce92131bc237342675347a68e1c1a8b7d16f0df9455e3798707173e1bd48ab86f1025a00fc03f832909c6126482581a90a06008c994847d283d4ca699493cb09a23d642188bd71ea1455e38086f10242455c380904b0de204846b586ff0b161bcc37a850321b641246668f9306a641b286dc70721b611f4194870120961bc4090933d1ad61bfc2c586f30dea140c6fb91df1c8a1bb437f86f309c62e7c37a8499197a42048878cd11f3a060466e8c891a3233b4626913f0dfa14fc7948ed920420fa41fc8d0ea1b7412c38090db0cd6496437e50db8e0235ac37f858b0de61bd428184e31a72477c7d84df78de6138c5cf86f509321aa48258df709a247b421890da9ad71c1c1538ff09bef1aa437984e3173e1bd424c84d121b60fc49d486eca1b71aa437984e3173e1bd4a198deb0e0219943838eed0dfe431434486ed21b6413c01f86fd042e4aec6fb544ba896133a7dec6f7289a4eba7acc4e126fe1342931d37f24c52e7e37a86f3173e1bdc70692e91eb12e7e3838b9f1f7a1c0473186f30dea12649688d6b1b4a4c94859904b1f8e4ea487090510a5e511437f86ed1f72335466890811ef637e47e0835524e22f548368ea1252e09dc86e4da58e02369485993a91e3e1bb46688fb89b4b1c042308da51d9a334478f4d6b973e35ac7de87010dea41448258e450cc24dcc65f8dd09ad72e7c6b590990de61bd438392d10e021264992904b21c241448ef93730a5e51149f28cc323924cdc70d90471efa3e54a2b92cf1e7135ae7de87010dea0844825905126e619846b54b9f8de61bd495e80f3275f4ebc612514b9476452a69bcd3717ae2e7c05c50518dfa398c6eb52d18a064b4265ec6f309c61c0432f8d6b997e4202870c77127521bb2859ce632132) (ReplayFast.packedGroup 6 0x4fb424e922b25fa3c1c6788cff24b64abca0e86fca45717e46ea91a0a3d34ea437686f117fe329407981e523f2072c0e691e91c3605fc84a8e5d1b7e40e28f4cbff1a36303475e8fbb212e1bfc37880f30de647e4384909906ee47a47df85f91baa0f1c91584470c4e497c37e8dc7093a43948e651e9a132486c81c8edb1a4e34640b9941b1bae434437e925f1f823b1c23690d89e6303cc5ff93991946329437f858b27521bb4825852f181a1c240f286f323f23a843118f311cb617d49c78dc31bce1274a1e8e1b1c0e42640e6921b099e506c265846d26424362651cbff181a1c24651827d04fe1bf49d1827104ee425c079939903ca1bcc8fc9091194a1bfc72d91e91fba1bb429f938f1c4a0a649c88e8f19ae499c6758d191b8640841fc91df283643529c7d38f04e209dc816946d22263b6c1a6836b014e3bfc0b9906c99474e645ff8ca30dfe329615383191e9a072c77f4ca3994632943788bff181a1c240f2858b1ba237e49a692a9218537469cc8bff181a1c2407993a90dda162c37991f91a3644dc6e891a30d124f241aa86fd24ae51226e8c70901e647e474290bd1ba241dc6f091df2642180c7d74ca59cc6328c5ff9399181a1c247e386ff0b164ea4376846d1bae1bf4652866121aa42f2652d3991cc62ffc60687091f8e1bfc9d486ed08da3a148614ca3a732328c6528ead1f724ea43764ead97fe0794379849b19da329464f80f3273247e460687091a361bc49d48ead20ca478c7b68c4b268a397c01586fd211216346db903106a936de1a493471b6d4226379849b20620d729a2c6ed17fe303438480f32732079c0f48df926660bbc17b918d05e637449a28f451b361bf498583690d2e1bfc5fc8e25211214fc68c80dd006a00ec82f8239207a30143854ead893633b47bf86b9226e0d6475682ef212a0ca47a28f9b1b2650646ce51f9a6e6412a9ccc0f327324dcc825539997fe3034384939923f2332413f86fd278e11849d18f1f0d1e4f249698fb11a3636246d381e50dea434c25086df2062480a6d3cbff181a1c249cc91f9199209fc37e93c704e21bcc5cf849b1b4e349c747945d1c79369e6648b9f271e2ffc6068709273247e413f86fd278e1bcc24d93a31f62118468d80f31b4e121c6e2903126613626230827117fe346c0798ebd21a607941b5938f0de63a3c6d3849b090e3714818933099932ffc606870923f24e646649095065236245c5937f257651246228467278e3a1437e93831e3d4aee0799373209536263788d8901e64aec5ff8c0d0e124e648fc938106ae3ecc66490951e7e5124818928324ae4c6437e86f30b1a4f2424d90bc97173ecc664832517fe303438491f9273203cc3788b8b289240c492b8f631ab52e2e079937320953cfe9b980f3209536260798d8926e6412a6c4d37f19920ca484a8bff181a1c248fc9399289231146c484670dda3a1437880231e3e3cfc69252bb99922ffc606870923f24e6496286fd25762e2c9bf84ed06524254a248c4526be4e0c7674b8b97fe30341a790951a3603cc5c582991dfe3d2c6b54b8b99d235aa664d1f9273233241aa93810de133265ff91f9199230349cc8d1b01e64b1437e92bb01622e2c6fc932106ba06d46b54b8ba73247e47d88b8b1d3e1bfc18c8e1a999333248b18e06999303cc8fc8bff181a1c2466493991d3e40dc7d88f1f25a6180c2ff8df926621a3c36f9414a2c703cc8fc8bff181a1c2466493991d7a458c30185ff21be47c470d86ff1d3e2e2c78292d31bf24cc43479415a82a0d52664d3732095437e5ff8c0d0e1217fc3018ebd2732346c86f8f7f1e6e1a4c347941506aa37e47615415981a346c2ea94150daa19946b581e521a5505668d86a90d56505486950df86ba37e47615163a7323b541ae93810de140de74f94570ef24e428fcc0f323f24dcc82551f98d1a1bfc84c91f925b60ca484a86870d164e645ff8c0d1a3640dc3848ca323d21a4c86686fd1e6e09fc70a86f0a06f346c86981e5206e1bca6e9d3a70dd9436686c870097932f248b38cd7212e4e8c13e8ceb1b8618b27b9d03120771dc4a1e4e1f9c3e1bda708c6f703d641325edd11b0dd9345e3838363208d300e8368c031a55518e0ea946299e70bdc6798d16982330440574be18dee3fcc81153698b0e17e4311501d8a921abc80e4c07a49a1bfa5ffc0f30421363e6c78210a56b398c0b792b5099d363e38380f30dde4af4384833106c6363c5ff8c0726d20d5c0558e5ea6d31c1c8cf870906620d8c6c78bff180e1bc472f802b2066457437e531f83ea4132a06cc03281a060c98f9368a69f162c2fc8c532085484e8218fa31efa132a7b0cf010de63bdc7cc850b1ec2484aa32c6ff04fe4e8c37e853f28c950560f28dbca87b4254a1e546f8dea51bca0a91110de551be37a91ff20da0bd4a3792a10de6140c9f286ab269d514e3798ff328a54b7e96f904c9b5338946d453ed894a4fb27eacebd1fa92f460578e1b208e2f445f0910499e709c4199835c97af2f5c93352579a4e4dfc8b94e6d9cda1c1a909cf0119b61bcc7cc8c06a30f461c66b53a384fe4e8a606c1f103d62e7a6b5c6f30e121ae42718d6b181a1b546fc8f090dda484c3804c0d8de21bcc27193a51b2d51ae38382a7008e0c64a358efe9ad71bc46b586f30e121ae42718d270e7601bc3768c0d0daa)) (q (ReplayFast.packedGroup 6 0xa7c15386ff173e475c74f82991c4a328c93d91951ad242541948df523a2375c0bb86fd01ba496c6f291669ad303cc6b48ccd1cb2350c0584d6981e635a46a594012825328e8fc8b9f01e60c6437f858b0de24244651852f203e0a6415291d706fa3a8484b8e5926ca51d280fc31123f22e7c18a86f11e02407c37691f506321bfc8cb80f328ca40e407683f124d605cc695546597fe303438491f90dea465c84c831901e61bfc2c591f5203e1bb4378909128ca4eb4840868f0d264dcc693807128663d64a2492210942128c7038cdd26ba1abc70a8dc31da951969b986ff01e6425c13e827f28ca1bf481c93c71eb14eb607986f1212247e45cf83190dfe162c651852f26e60c541888df9275a492c9d090a3212e40040538ea12261328e378909126e60c4418a8f0121323ec4651934d1cce492c9d090a320020d6c053837d2261407e9cc93a8a3eb4e6418c86ff0b160c54188909923f22e7c5ff8c0d0e1250e49d486eca32f47e45cf939917fe3034384919723ea426418c8311062a1bfc2c5943927521bb2a1cce6308c611b4a1c90d8a3eb465c73191f9173e1bd49cc8bff181a1c2468d91f524f6407c738937302ee1bc49d490e101ae1bb470d8eff08c611b41928f73288a3af46fd8e8527da3cdc8744e7181e6412a93dc2a51bc5465e0799197212e09f413f93a30dfa49ec0548e7120964dfc9b994491a8539c69bf939901e60c6437f904b275239c48be8d3ea4f72ffc6068709232e09f4138827724f609fc37e93a3212e47e437a93991a3603cc9d490910dda4dcc5d28c3506321bfc9e38f731c564e1c99c86230dbe14bc78f53c78942128c9e3852f0c4617d48854c358dea1bc4138827724f6425c5cf91f5186a407c74793ed093251649a38e1b23ee4fa437f80d720fa2f240bb817b07f240740928d8ca8b302e4a2c86f0974b1bc4384827104ee49ec5cf86f5213247d480f8cd71d1e2e9405c8c35094212646509459864a0d341a394491cfe0fe40a38bc91fb65162650d099268e47dc37f8ca121a930d67b991f71c55465e9cc919727521bb28cbd1f9173e03cc8cb86f121224dcc61a937f28924d946a14c35a3ea30d470d82a51a2530d684a83272866459a8fac29923e94656693937f0169465e07983190dfe162c188909923f22e7c37a8bff181a1c24378909126e6328c9d690810d1e465c70a90c527b233b4250918d1ee60d728cbcbff181a1c249cc83190dfe162c84c90810d1e1a4c37893a923f21bd418a8311173e346c925833b05ee46349048c4f0dfa33b4911853f232e4b1c8ca8c7b0d5e30d47098d1903024dbc83e90850dae4c5a70ad0810d1e0d6470a90951ee61bf46ec84a1232d4eb618883150de23c046fc93ac99470c4418a86f11e0242647d8934d275b399c9d651f9a7322ffc60687091a3603cc0f286f323f2328c8258ca5275214bc37f86ed0b163cc414f827d1e5e426462f8e3d26aa07340e48e071cf20c9c7b98f07093612746788f151f5e17fca2f4f15a7521bb43848e6308da375c0c08e8521b21bf478a8df9226e3ca29aace3d273203cc5ff8d1b181a079437991f91946412c9d486ed1e620a7c13e8f2f2132329437f858b0e121bc49aa8e071cf248e47b991fb27da126c731846d25fa375c74290d90dfa3c546fc8f65226f44dc9a85355a13209f414f8ca50dfe162c0e581c706ee4d540b99331286606a48fd533188c611b47ea933121b147eea1991fb207138f662f939901e62ffc68d8c0d03ca1bcc8fc8ca320964ea43768f31053e09f47979099194a1bfc2c587090de2425499092211c7a381c84081cd0d261a3c7dc921b1d8e44147df8d2128360d6486c8ed50d5e370a882c6930d1e3ee437880f320723b6c69380731a3205cc6908e051bae0d648129104a4374b9490d4c5fa73203cc5ff8d1b181a079437991f919464ea43768f31053e09f479790992616329437f858b0e121bc462f8e3d1c0e3af40e581c7039a3eec85093210d9e31b4840835906aa352c349868f1daa4e7c37e8fb91b86346429f933f1e763b1c7388fe6a1430a7c9d486ed0de203cc8fc935502e642846f3849d099601c40d45355a6aa36fc0c04c5f81e62ffc68d8c0d2732079437991f91946412c9d486ed1e620a7c13e8f2f2616329437f858b0e121bc484a8327065248e47b9837727da127430d8c5f26c633c43608dcf1e0e41dc97e868f1f7247ea9b1c49d0dfe1bc438490a1273e44dc83b93630d3643e2850d0990dfe34640b990a11bae42ea62fc37721321bfc62f854b25ee42846fa8d1918763a446cc92fc9e5f4c2c38486f11c363bfca3090951ee63af40e59137093612740bf8def1e5e370c73191849e6303cc5ff93991946329437f858b27521bb4825852f181a1c2437881e50de647e4798909723d23894a2b8ee70bfe507473a81cb06d20de40bd946101ba365c1aa4e75a08e39d484a8f731f5e127473190d1234150765ff8c0d0e12328c079904b0a5e47a4a2b85ff054a0a647128f31212e4e6465286ff0b164ea437686f103ca1bcc68d909906220df47919365283a45cc79e91bf0df9507638480f323f2349c03880dd28364e7c89b835526a243149ec4f3d9b2e3cf28f4cf31212e03cc5ff93991946329437f858b27521bb4825852f181a1c2437881e50de647e48f48e071dfe425419392391ee6) (ReplayFast.packedGroup 6 0x4e643834d379a6e1c0437b90a50e123ed428586f32132519c96d4d378e0e4e6438053ab8dee429438485072755435686a90d89b7b180c2ff8dbca14b1c1c38093990de21bdc3808707214a3a7c61282a70dfe333414f8e251a7e0a6469b8363173e475c9b38ce9017209c47474d378e0e1c048528e9f053e309437b8e251a7e34dc84b85cf0dfa30448848c11184a34dc2e786fd1c1a1bdc3808707214a3a7c14f8e251a7e468c06d91729823309469b85cf0dfa38343838701214a3a7c14f86f71c4a34fc14c873b01ba2f148d14d378dee1c1c852829f054e1bfc3808e5b1d3e3894612930d1c1a333469f82a5053234dc69386f50e0e30440578bd71ff641641a88171208d34de3838701214a3a7c37b829f054e1bfc7128c25261a383469f82991a6e19ac37e8bc5234603748b94d378e0e1c048528e9f0dee0a7c15386ff1c4a30949868e0d1a7e0a6469b93910dfa2f148d180dd22e534de37b8707214a0a7c15386ff0e023a7c7128c25261a333469f82a505321bb4091803f00de34da9c8c7010dee1c1c8528ea11c1a0a947f9939108c6512c9f6849b22c14e4638390a50e023a7c37b9391184a0a9c37f910d0a7e43147508e0d053e38947f993890de650d436a935321323b0c791940b1dea148c6678fa9190950d637f8701221a3fcc36386bb286a43546eb912aa7131c1c85282a70dfe1c0461286f7053e38949868e9f199a34fc152829923ae4e2413880b09c1b1bdc3808707214a3a7c61282a70dfe333414f8e251a7e0a6470691d7274a3bdc2838e0926cf1cec98690970165382605c80b11c123a3a9d2c6f7214a1c1c8eb87011d3e309415386ff199a0a7c7128d3f05323fcc9d280b9016209c47474e0d8e021bdc7f987071d3e0a9c14f8e251a7e1bcc5cf8e0d0a0612649748be1274a4d9c376903b208e42646f58d1901ba44ec8b986fc9bd71c1c3808e9f1c4a0a9c84c8f230dfe44347f986f30a064e9424c8b9f199a0a7c69f82992472060473181211bd63d64763926719e23364648862d22de510a9b3d36703ae3ae28d1d1a30dee4ba43808707214a309415386ff1de243149d486ec9de31bcc8d190a50dee3fcc77881230dda498444980d920460fc477b8ea9282d498638390a5054e29b44f989970dee468c9748937173e4464688890b0e023a7c14f8c251c4a34fc4308299054a49846ac90f119be358c6b3892d1f0a26447fb89bd1c0639043799107276e23f448989291ae226347fc8e371c9248dc5218ef1024225fc4c39011201639848a58a67200a1bfc09186ed221a4e2c73190f71e0e35947fa8e4b171e2bd47f98b3916ce354c8d892ef1eee298c973935302f6366c8768f8924ee34247eb8f5f22e6448c95e9456a5cf1c1c852837d25ce33ca778c6f70e0e1c048528e9f184a0a9c37f8ccd1f05441e3838125062a05da973c6f30dee1c0438390a51d3e309415386ff199a0a7c7128d3f1fe60bdc8b9827f1bae397c059930d024a4b9c88380850d963bc48354f078dee01947f98cf31bae42546df51a38dee1c0438390a51d3e309415386ff199a0a7c7128d3f05323fcc8d18f070e7603540328e8f178a383c3798bd90a161ae417b8cf31cbe02c419292e7012241aa5ecc7010dee1c1c8528e9f053e30947128d3f05322f143798e0d1c1e0a9c37f91a3199a3fcc17b8cf30666397c058832525ce02445ec8bdd20ce415c9f68d849e0f1bdc7f98d870e0e1c048528e9f053e309437b8e251a7e45ca5eec50b17b9429685287071e0e2e7c1b18eff1c0e1bc438086f71fe64af473b86f3275e1c1c5cf836306321bfc2c58c25199a4bec7319239212a50b437b92f318494bee383923917de4bec0c0523982e205bca0f4f0799ee1c046128707062a0c4418c86ff0b161bc46668f011cbe0bbc627513fa22244fa9f1d0c91cbd429661286f70e021c1c37890a527c63c1c7038eff06a20d3c91c831106321bcc37f8f010b16333472f4f078e0e4f8c3788c250e020d8c1af8b9f1e0233dc18c86ff0b16333472f82ef189d33de37b94671c3542963838c250e021bd41b187071c0e0d3c19390951dfe4c8c37a86f10dee4c2c18c86ff0b16333472f8f011ec22f8485286ed218a33dc7838edb25fa05cc5f74cf78e0e0c6437f910d17c21bcc678870706321bfc84c86f10dee3fcc9fb906d02e648247488cf71b26127424d8cff19b234cc66e4d919b2242025f7cc031a562ed47a25109a3ae44227dac6f71fe634e275cc06f007e3ae269cc6f725d234e281dc7070652425481d84cc9f2f1c1c75e84a328963e5c1f481d91f6934fe2ea8d3ea7c71c1c19293e2a24744348918dc2a48703cc921513fa27e2fbc9814d8f9b1e366a752c03f1d493296652904ca73303cc9cc91f9173e465c651927b1c363bfc19286f121224dcc5ff834d1e123f6c37690391be92ffe8fc80f327321bc48488bff181a1c249b98ca324f63bfc75e8e1b064a42549009197173e346c8fd8e631fb6375c7e88dfb1f8e4ea46fc93330dfa1bfc3769439189e14fc8599223198240a281ccd2707e240e293dc6f101e64e648488bff181a1c2414f82a70dfe47e45cf91d71d3e0a647128ca324f6465c9d486ed232a425c13f82711cb634fc37e8e8f1d7214fc05c8bc91a32332c96383f91c0a19847dc5195a3f21bd4079939921224dcc5ff8c0d0e12)))) (q (q (q (ReplayFast.packedGroup 6 0x3edc0c18f19209d450e9cc86f125b61bf437a9143241234ac67a8cdb02661bcc64d906d20ba37e46cd87072522471c7db81832236413c3768f198a7a3c62948d39920da37e418c92450dfe14f48278467283e34642fc9020a2874e643788c0305de048c9d086ed0de60fc48c55119a7321bc496d86a92232300c177812327421bb437983f12315446637a92db0de21aa437e866919ea48246cd8cdb1a5604cc5da86f30e0e138c95887090d72173c36a52db8e0e30949cc92db0de200b452086fd0dea446467a914312164a449eb8d65137a35744bf92f11fe6263c37b89f5212238e45c98e4b1c22413438481e503ce07a46dc86f3132e2d5c2708ff710c2380c01180211bfe027472086ed15ea21245c7854508da454c9568f3b0dfe29bc1e29191126e391c5b390b09abb4e6437884bd024200b401186ed0a8a35d42368f3aa5b71bc437e92db0dfe357438393990de204840168c9b193a008c376854507e235d47dc8f3a9abb4e64978802d0dfa1bd401186ed08da151479d8d5d1a320f143838319098a425435486af1a2e1c246de84cf18824b569cc909506323df496a844f1b8647126ded09101564e7c1aa52dba5b64e64378926b27324bc437852db8de2326c64e8fb900461bb25cfd31506b930968128890a7331bbc812c707204a1c049cc8c24a04b40945cf92db0e0e36f437f82a7063238746b58ca49b7b36f4812904b1ad61aac85287090de6142c9a385cf23ae1ae4271870726160a6415293931b62370c675849d1b76335c95e827101614c2e812904b1ad61aac3549095214a1c24379850b23ae1ae42718b9f0de21c1c98592211c363f648ec8701062a3f547a38ced231a397a6ded025209635ac35590a50e121bcc28593470b9e1ae4271870708a636f46d893dea68f1c1c380934727321bda9a3c6fd0e024b6c8128d6b212a4d1c35490a50e121bcc285858b23ae1ae427186f10e0e333484c83111cb24e1c9d486ed1e464d449ec8ced1b824f8a72cc6f30de235ac3548707062a0c4435590a50e12142c35c84e31d3647647428f4719da432472f4ccd8e0240946b586a9214a1c24379850b23ae2e7c35c84e30de21c1c9a983691faa33b46e090c91cbd35ae85287090de6142c6b551d7a3ae1bfc666858b0e01475e8528709204a1bcc35c84e30e0e0a9c18c8e1d23ae1bf42e786d50cd61c028ebc02b0de133363788ccd0e01409696d86f1214a1c24383904b1fe64094712829f054e475c37f8e5928b63a7c0158023005a1bf43768daf1b624e4c29f910d1a7e4af46e1943107d205dc73193db282d3a7e380904b204a1c1c8eb829f1cb20a9c37f82991c4a3a7c9868d3f19d202e41388e8ea8b71c1c8eb86f1053e396415386ff0532389418887011d3e4c3469f8ccd19d20d4ca2d50258de21c1c812802b0dfa399c37f8d37248a33343804d379a6e412c921852f19ed490e852870920963fcc92186f51dc21c1c9cc8700a487490c67b4e678e0e0c647338e1d25b61c1c7e3904b1fe61bc485287091b7e3974776946b01e64bb2812c6f125b61c1c81286ff06323d347e38eff183a2eb48c693a0a04b40945f08cf71a6e412c7f98707204a2f8470d92db27521bb481d83291c3a03cc92185250dea4f9c25087010e0e40945f08eff1d7a4b6c9d486ed214a1c248628e85219a3c6c67c8dc3227e49fa5f0c707062244fc2e786fca04b1c1c69b904b1fe6409495e852f0a462f8482487011cce1bfc7bc86f526164e841a78fd906d64e3c6744e679a6e412c297852317c24af47f992db0de21c1c18c8fc71dda38746df4f799a6e412c29786f10e0e4b6c9d486ed221a148c5f092bd214a1c247f9858b218a3de484c831506223c047338d2b21b205cc8cd8d271d213de685287071c363bfc81d8ebd1ef1412e37b80f320954096812870725b64ea437690a50e12519c1a793a106224c2c77f86f506ce30748578ee11e9a349c1fc83e901e61bfc705910aa8cf1bc43838e1b062a0c44a2d8f011a5604648c65025a04a519c380502589da4b6c9d486ed214a1c2477086f526164e8489f8df9069e40949a386fe9a6f34dc37887071d423bfc99183110e024afc5cb930e9d431c04383829f0de2475c72c82a70dfe0a647128e9f261a3a84666904b08a602c405c82711d1d34de3838d3723ae3a9437b93ab1fe61bd470b8eb91cb31bc484b85cf0baa39647e486fc9d731c1c14f82a70dfe0dec1bc8e251d72518c6a187009d734c3438054638e0e0dec96d946306d2475c37890a50e120a9c37f82a505323ae45e286ed0dfa44349c98dc319d6335ca18817b02ee441c0e581d124123c041a181c4a8631c1c15386ff221a429438493931b860fa429f85871c4a1bc468c80dd0172381423194309d4b34dc38391d70de24294384829f054e1bfc1bd8e251d7a4b6c75292171c8a03cc92186ed1a363eb48258e590dea44348fe862d1b863e5c231846d21ae42f2857c707069e42bca244d378de21c1c69b83110e024afc37e802b227d34de3838cf727321c0296dd2db184a1bdc9748d37214a1c24378905b1fe6361c7da850b0de6141c37a8e170e0e4d9c84a92831f862f1496286fca6cf4b6c37b90a50e123ed428386f50a161bcc974905b1fe6361c6128d370de21c1c96286fd178a0a641b58e069b7b42946de8708a5b71c1c9cc8700a8cf) (ReplayFast.packedGroup 6 0x1bb46f481231e1230c49958d191cad3f569cc90251faa1bc49b993211cba0c6437f91190dda35d47265119a7320c4488c86f126e6397437e92452132008c7848bef1bd237e48c68bb319da3c6486c87089fab40949cc83190dfe3a2437e8c8f082e104474b5321a04a4e6418c86ff1d121bf49228311062a323c3789097212a31b43679321180248247ea8f8f254234ac01680231e4e31ea7ead02527320c443788c8f212e1bf43679095180248241aa918d26423dfc63683190dfe3a249229099233e44647ea922722493f5637a8ced0e023f5486c917126ed48469089398a33f4e6429385251a36323c2e787830b7e467c91d9099063236b438086ff1e1242dc72b523ba732346c8cf8c8f26e6375484b923b1c4a4fa42f890332622378ca1e8cd91f3242ac9f68ceb230d48ee81293990a4e1bc49b98fa11a3242a491d90951d023974978817720da1214618523b8a4e14941aa8c0124760bcc9c086f5090a2fe263fd02518fd3a769cc90250de204849b9844f0b9e170468e8e9d0dfa00ac7c18d1923861bfc8af9121225a1bd28e1d0252385323e8129399191e425437887011c0232bc09186ed266a396c789844f0dfe1bf418c8dab05ee00ac13f91bd1f56397c1ae935302f6302c9a05335a73240943788caf1c024cd437f929b1c9932be64790950e02375c37e8caf1e274e642278f12995f4e643788dd70dfa3804647870126e60404657827d266a346c990858d0dfe4b1c96180b1089a438c3768e9d1d82507a961c6f1191e09f499087011bae1bf42c693350dfe4b1c6958caf1a364dcc0d886f325863ec474e941e9f6340947008d191c994b0e3788c8f04fa4c843808dd70dfa163499a86ff258e41b4179852f1a7a4b0c7d891c702fe2f0c65590b4a66b323c84a92d69e274e6472d8f130dfe38949264e01a732323c84a86f10e020fc49788cb31c021bb472d8123266a1bfc31183191b55323e9cc844f204a4e643788c8f195e346c380937318b2397401186ed1aea38a48218e9d2732346c71286f126e639742fb85f920661bfc75e831924823d04a2084c51a5a072c2369182991f40949cc86f126e6397462c80230dda35d4380802b0dfa38a48218ec9191e389472d85f72066163437f8ebd249a3fc41928e81287a11942368c3f1e8250dc6c78709216a34b4a294e29a5e24e6262cd3990de24dcc72e870120da37e46eb86fd18b2349c1f886ed1c02396c78985f1266a1bfc71486250086320664091a89c034e6413e907e98b340949cc8c590de24dcc72e906d05e6300c69587011c020404657827d1a3602c474e81b1283e1bcc68c92e120864f9418c92470dfe0ffc2008df09c034e6437893731cba41b46eb86fd05e6300c69587011cb63c4c37f8e251c020c649f286f298b34e6437893731cba41b46eb86fd180634ac3808c59081a380437983fd204e3c4c9e885f11e49409e81286f11bae41b46fc9373195e4ccc68d90271d3a507c68c904318e248b2700c6f11bae1bf417981331e8a4e643788f010e024dcc7008f13225e40ca62cd3990e021bc49b98e5d20da375c37e82f3180634ac62c86ed277204cc7808f451c023c4c8198ec1183a060a700d3990de23c043809373020232bc7008d1b0e123a74a068dfb25c23bfa9dcd3990de61bc49b98e5d20da316437684070e02375c37e82f31806491c9f28e2525c24ee46d493a6a48f4e6437986f126e639748368df91bae1bf41798c031a561c0484c831106322fbc7a29245258642047a386ff19da2ecc2929063248e32ec78c911921aa1c229f2ceff24023e649f28e9d237144be6fd90ad1d3938ae81293990dea48747c784b11c553dfe84b90951efe1b141ac4bf9a04a4e645fc8d9d1a321c7c897904299374e646cd8bf91e1e44bc9704caf8202084272bd399204a17e42c58fa09b1f1c240f58d8ea387162c8e14cb3889e4e6267ac58d0e014b6e98a81a8a2334e6488c86f725b61bf43788cf50dea32cc6f48f010de6395c72e8c0320da1c046cd8cdb1bf22edc6578c9b193e32d437f8f411f963b34376904f008649748394cb58a7a1a248274cafa7324b6c37e8cf51cc6300c37886f51b361c048368caf196a119c9cf8f411a321bfc2c485f9204132ce6598cb11956446496d86fd19ea1aa435792e51bd31bc46958e5f05de4822972d3990e0e1bdc37a909525ca37a43788f471e023d843798c6726f21c0471d90551a3234e4a0f4e3ba7321c1c1b18d171fb239b49228e250dfe38ec8105379a41205249bc5119a5b61bf43788cf52232450c84a8cab196232cc35792b1023248248c693791cbd4ac69cc87070dea1bc46018d2b0e02366c66d8f471e022edc5da86f325621c2487592df21223fcc7b08c6725aa415437f8e3b9a320f34a0f4c67a73231946338e3aa0ab4e643848ff30de61c1c84a92d50dfe162482a9021191a4e1c6f886c11b9237ba96fc70725be4e6495e90951742349c25d83e707e2394c08086ff26d233949154ba1a04a4e6468c92bd25c2410c92685f90dfd4b7e9cc941f03060c6492286ff079a17e481050eba7321bc484a90eb097e12cc96f8ba125f24b347bf80a506b1450e37a92db0dfa450c3838cf50de204846018c9b20da41746fc8d9b0e024a442338fcb209e1bb429e92331f6d4a463788121193641b482e929128c13c6695887069f6f)) (q (ReplayFast.packedGroup 6 0xfc48de89371cda398c08c92091e8a4e6c688898f23ee1bd44dd91af28923b746a790431c72352494e8e95231634647258d610dfe29bc379899902f645a40f890f503de3fdc0b48c1f0e122f4c701870122a624b47208f8513163fe471b8e49246e28f45328fef19c6401491e92850c464abc2e485c710c22d5c37e8a431e562ce487d8b67223948f69cc870922a61bfc8b48a6f247a45ac83d86fd14862ce410a8f2b16ce28e45258a611fda405457d8d5126762d5c36992b8a3ef4e64376931d21224af460583f1212a41340f2918b0de539b69cc9025263a424495e83f11aea410a605d39918160c6498e8dff180e48048268d1b21224af473691f7249a1bb409180432432060c0e586f508ee41f46a0841722ba188c74b913523e5457601193331a4a1c02926d399204a39b4926831907e246f48ae92091aea410a8aed399183a4b840bd4c0ba732302c8ae931d1bfe1bfc90b8c072402424495e8fc10dfa0bdc0158e8b0b92170431390470e12370c5d7929b2422318c0ac8bb31e892ebe9cc83e7175d3f0681293991816425c8ae931d1bfe1bfc90b8c072402413468d9091257a3f042e385bf0b9e0d5417990470e12314c8d091bb2422410a8ddd3990e021bfc84c83111e8a46ec8408ced1d0a14f481094071a324e746305047a732409498e904d1a3638440f8838d0dea1bcc82384991f1e0c447a29085208a48240b08c6298174c746ff86ff242e301c84892bd0c45457698e8dff0dfe485c6039091257a457417b86fd1816188a5ddcd191776318a605d0970b9e0d62603cc07273148069cc9201180e4c746ff920105de424495e8c0b22bb0d6c1ae915d22e9302e98e8dff24020bbc5f89091257a302c604870117d6188c5e3923d274641e437e4beba12e0d542e786fd005637a283cc02b20f1301e71285f9180d48069cc931d21224af484a92010dda0fc45f586f51cbe41340f286f3231740949cc9043231635d28ded02523792fae9cc832924021bb41f8909517e22fac98e90911efa398c8c584c70de64fb4780833b1cfe02746f44f7da7320fc41778bf117d63df46058f010de61264a1e8c0309c6422a7bec2ef20dd48061778f089a4b4e8c6924c63a73234641e681809cbf4e6472f86ff263a41340f28d1b1c221c248488c63240217dc7be52018be24e627bec6f3209a0bbc18c8f7d1c4a38449008eff1bc63af40e5836b17b6398c66c8ceb093a335c26482710672138c1ab4cd98e1233646e186c11bdd2f6e9cc818302fe010c5ed4c63a7324af469383f107ee0f9c98886ed18c6048c0218dff23ce1bf48b594369cbf17e49cc4bafa04a410a90cc31924313c3e0118f0f176634aaa03d3990dfe1a34a034bb5976a2ebc6954e1f9d064e629e6c70727324f349bf844d0de24c7470f90831dee397ca1e83251bea4fb469886f5236a3d846f491c720dd34c68128ef70a06141c9128d3109e21bcc78093591d920c446434e5fa7324c7470f93cd089a420c37887011cbe140c28392250de61c24627835d06b649d405693a31a7e4e8471290fc989f4e642838709244a140c77b937f279a113417982ef189e2fd418890ad280645ec873817d25c243f2873d417029234c2627c6f3189e028c8734e5fa7324c7470f93cd089a420c37886f51cbe0bcc17791c719360c447b08de89937326c9e9944e98f74e6481286ed0dfa0f1c94e853f0b1231ec8a451c7a7320bcc1778d9b05ee1bf46fc937f005a053401191c71e8233d4376909918761bfc7b28e050a7e364272fd399263a4f3422690830de21c049bf8f090dda397c01580ad0dfa0d542ed8f351e264b5c37f4e5f9dee1bc472f906d282e04949f691b51ec1339e7128ce6a3e747cc37e531da63a467c89c86f126e6484c90890a90dfe512470d829d273240949b98c8f233e44e498e9213215251243788d4b24221bfc8fb90470e0200ac2278dd50b8236ac90e86f51cde0da4384913f0de63e6474d8e9d1a41484e9cc90251a964c74647919f22724dcc2278e4d0b82410c37f92131c4a3fc26a5cc8f233e44e484b86f126e6352c6fa8dd6a63b323c8cf9139212e1bc49b9931d1a9637d46eb531da732113c9cc902506321bfc1888315191e467c89c86f126e64c7468c817302e2410c8ff930318d217cc7a386f318fe44048318f611eea419a98ed399204a323c8cf913906321bfc98e83110de24dcc7ea90431c4a31a463f802b283e48e472e8121023237d4a0b91111efe4884a3790c91c0e3e8c37983631cbe31e47cc92c9227a418a98ec70106220c548cf86f102ea4c748ff930325d63d827ead3990de230ec94d83cd0dda009ca0f5139a7320fc489c86eca33f4e648128c8f212e1bc49b986fd233e3f5499583f120fe32cc37687830b7e1c049888d1d1f423464751532b9faa1bf43788c8f233e425c9959343244e42543678f7d17860d5460082f318da16fc6188bf91c55489e9cc932b1faa1bf4378919f26e639749138e1b25c205dc9748d1ca44f40949cc86f126e639749958fd5191e50f4a2490a9244e3e8a9a1d399204a4cac7ea8c8f0de24dcc9a18e5d2642386ca1e94492152489c7d15321a732409471292e1208612140bb5343a04a425c84a86cf1efa300482190471a3212149a1532b889e4e627eaccb327320c6437f8701062242643788c8f212e3f541f8907f25e2) (ReplayFast.packedGroup 5 0x4b6e09092db00ee1bb469392410dfe309472653998dee4ba46c14d759aea4e62781cf0327314c269849398a5e34bc49cc52e1a5c24e62935d26b273140968128fa09d1340947444e4da04a393283ad02520e930961e39398a12b113c9cc4c0b87e24e62821d0252085413682687069a374e6409183f10dd941369cc931d209a346c6059095064e0ca41928c251c4a17dc2fc85f10dfe0c6477f8ebd0e0237fc2c686152666457437e8ed50dda00ac98d83f127ee3e7c37a8edd289245142718fa69bff4e646128e25263a37fc2fc86ff06323bfc75e85f10bee302c1948325212a48048268d1b21224af49048f410e1238440f8835f0dea1bcc66d8bdb093205848344f41a73240949008c0b064a0ca498e8dff184a17e437f831921224af48268d1b212a17dc2f88e251dfe482475e838f1e82010c90c81831b361bd46d984771f76350498894729e834e6498e904d184a38946ff85f90dfe0c6477f920118160c941949091257a346c84a85f70be2482437683f11e82375c37e5209a7323af4731812324121bb41af83690e121bd476e93c31d053d069cc90251d7a0c6468d8d751e82366c60e86f519b644b45d9816118ca16fc8348e1f1a6a1c227a0d399204a3d045ed92530de63b2461f81f11d2e387c3844c25a73240946058329064a425498e8dff2122480482692bd184a048c7368e1103ca366c38486f322ba188c84b909903062f6c68c86ff269e1c0284cd02527324c7484892bd1cda38443848dff184a457431190972402302c1928d9b0046048c193909906320ddc7a287010dfe2edc6298c63208240846358bef22b539b661280230e0239b49998d249cdb4e648128c0b06521bd461281231cda008c84a931d1bfe413468d9091257a42a469383e707ee468438481f10de6126498f8319008648648f38bdb08ee1bf4834908519323e3c8c4906d0c5637e4640531fa732409437a8c0b21520c9c1fb931d209a424495e8dff07ce4684384931f1a4e30940918e6d004603f49008ba90dfe2eec9088fa0976f4e6437f931d21224af48268ba9240203f46058327184a048c0118e6d2152349c1f383f71bfe4684384931f17762edc727920d280e3c3a5dbcbb71a552eee81293990dfe42641be83771e8a2eec8228d3b1e3a408420c8cf1241a393c8178b8d001e003466b870b046e451a854d025184a4c7484892bd2086346485486ff234e4e9a854d02527324c7484892bd18160ca483a84112086309409190951bfe413418c90a9098e126437981f10e12188c86891a0984b4e648128c2518164e1471f8329212a4c746ff8af5212203f4900904d1a362ea495e89f50dda))) (q (q (ReplayFast.packedGroup 4 0x4e6419282f320da4bc48218d1902ed410e84a8f992086389470d527d8de2425493e832505e60494784906d1bae1bb49118c2518f6395c9939270a4fb1bc47cc931d1fe642548418ef7273249f46f490ad17e2140c9128ed12806306ca0b92f11a3634aaa0bd43d282e3f64970817ca4fb3e6498e8ff3212a420c77b93991e0242b45f885031dc21bcc384813d02724fc493e8e8909e250f4a0b8fd925c205da93ecc0b1a361bb40bb8d19006600e493e8e5697e32fc437a91b51b3a4fb468d94169e034c747f9909521063c04379928f1ec13e667f9931d212a0c6418883150e021bfc3788de91e021bcc9478f989bd31bc46f4922325e2008c015926b18f6398c8a64f999b063fcc98e90950e021bc418c86ff062a0c448418ef71f323d846f4922325e2008c0158c7b256a453283ad08309e241d26c1cd8325d235dc84a93150e021bc40908dd70dfa16343838d75180e40926bacd191aea374a6c1d0950e0e4c747f98d829aef1bc46bb92410dfe4c2413e9315267a4b6c69e93cd17a134f6974827d1a7a2e7a96dc70726124b6c0908beea67b35dc383930925b6048413e9315267a2ed45f7812117a205dc70d8f0326fe4b825dad30925b609f45cf8bb5231935de98492db024241346bb9315257a4e6499e92b31a554c2692093090dfd) (ReplayFast.packedGroup 2 0x420c77b939920da4bc46958f01215a2fc40bb940327e2140c9128043007a00dc5e08bbf18361bcc3768f7118163adca0b52f1a0da3fcc84a86f11f324c748418ef727324bc468c9043287a4fb469886f5236a5184780906ea0874bc48214d199fe642547cc931d273234640bb506d9fe642543788f99263a)) (q (ReplayFast.packedGroup 1 0x49f437f906d1cc6346c08c81251bea133c9f693990a063b8483a91d319ce1c229ccd3990dea2fc468b942323a541b693e86ff0de23e6498e8ff3212a) (ReplayFast.packedGroup 0 0x7cc904d0de13e6637b87070e021bc47cc931d1b063fcc84a90831dee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x11000000200000000102001000000000102010000000000001101200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000200000000102001000000000102010000000000001101200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x11000000200000000102001000000000102010000000000001101200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 48, 56, 60, 112, 121, 128, 168, 181, 188, 225, 252, 256] 0x11000000200000000102001000000000102010000000000001101200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x121892)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13666527e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1025fd260)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1736df2a0)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xe65c5250)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14fe9828c)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x117e2826c)) (leaf 0x1aa34c62895)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1da394668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xdbdb024a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14267d4f8)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10d613424)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x18ff1862e)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf45e1258)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x160eba296)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13b846)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1822844e821) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd45a1246)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13b66f4dc)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1328b4)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x16224446889) (leaf 0x154878)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12a8a4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1498e2)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11fe38270)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1be27c4d88f) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xe05b9370)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x148e8a512)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x13583a)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1b22644b889) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x168eca29a)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12fe5827a)) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 10 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd0d9a244)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1386694d0)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1318b2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x152874)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x129822)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1546a128e)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12681c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x145e84286)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x110619268)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x63e)) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xf85e925a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x164ec2298)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13c8c8)) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 24 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(finish h)⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 20 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xd7da8248)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x13f677282)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x10ae0e264)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x15687c)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xf05d9256)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4294)) (leaf 0x2023fc7d8f7))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a844)) (leaf 0x1c23646a899)) (.fork (leaf 0x1c22844f89d) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe35bf37c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14c691520)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x114e22442)) (leaf 0x1ae35469853)) (.fork (leaf 0x13e2744d893) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xfedf63ea)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14f86e)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13365f4bc)) (leaf 0x1ea39462865)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 49 5 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xced96242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1376674cc)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1035ff260)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x176ee62a2)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xe75c7250)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1478de)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xdcdb224a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1438d6)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10e615428)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b9)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12d82a)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1626bd296)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x12964b276)) (leaf 0x1fa3746689d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(start h 4 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd5da4346)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1418d2)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x109e0c264)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15587a)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xee5d53a8)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15b6af292)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121e3c272)) (leaf 0x1c23646b859)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xe25bd24e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x113e2043e)) (leaf 0x1a233448851)) (.fork (leaf 0x1722844c889) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12f82e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14e8ec)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13e84c)) (leaf 0x1181e3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(bitC h 48 1 5 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd259d338)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x106605262)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x14224447889) (leaf 0x153876)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea5cd252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x156ea6290)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x11de34270)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1be2fc5089f) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdf5b736c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x144858)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x11161b268)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x111197) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12e8ac)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x165ec4298)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d653278)) (leaf 0x1ce39471863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd9dac248)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x14167b284)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10c611266)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x15787e)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf25dd256)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15eeb6294)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x125643484)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1422744c821) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe45c1380)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14d693524)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1368bc)) (leaf 0x1e635c69893)) (.fork (leaf 0x1762744d88b) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1005f93f0)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1706d929e)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1346614c0)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15229c52889) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xcdd94242)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x136e664ca)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x102dfe260)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x151872)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xe6dc6250)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x150e9a28c)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1422744d895) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xdc5b124a)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142e7e4fa)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10de14426)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x2b5)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf55e3258)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x161ebc296)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x128649276)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1c629451883) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(start h 2 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xd55a3246)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13be704de)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x10960b264)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1816fb2a8)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xed5d3254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x15a6ad292)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1398c2)) (leaf 0x1b235c6a899)) (.fork (leaf 0x17e27c4b81f) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xe0dba372)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14968b514)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x11361f26a)) (leaf 0x1c234466851)) (.fork (leaf 0x1722644a889) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1696cb594)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x130e5a27a)) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x16e2bc548a7) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 36 6 (by decide))⟩,(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd1d9c244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1408d0)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105e04262)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x11018f) (leaf 0x17a6ed2a4)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1488e0)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x138840)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdedb624c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x146685286)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x110e1a268)) (leaf 0x1ba3344684d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf95eb25a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x104a07) (leaf 0x1656c3298)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12c651278)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd8daa248)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x142854)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x133836)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1887092ac)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf15db256)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x15e6b5294)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x124e42274)) (leaf 0x1f23646a899)) (.fork (leaf 0x1822844e899) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xe3dc037e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14ce92522)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x115623444)) (leaf 0x1e635469893)) (.fork (leaf 0x17627c4e89b) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xff5f73ec)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19623445883) (leaf 0x16f6d729e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x133e604be)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ce2bc53827) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 49 6 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x122814)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x137e684ce)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x103e003fe)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x1776e72a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe7dc8250)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15369f28e)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1ea3cc728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xdd5b324a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x145683286)) (leaf 0x1f63dc7a8f3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1348b8)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x2bd)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf75e725a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14c868)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x12a64d276)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2b4528a3) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 23 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(start h 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x124818)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13e675282)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10a60d264)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x184f022aa)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12b826)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14a8e4)) (leaf 0x2023f47d8ed))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x122e3e272)) (leaf 0x1f23646b859)) (.fork (leaf 0x14227c4e891) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe2dbe37a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x114621440)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xfe5f525e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x19226444809) (leaf 0x16c6d129c)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1da394718c5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x123816)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13ae6e4da)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x107607262)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x17def42a6)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xeb5cf252)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x157ea8290)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11ee36270)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xdfdb836e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x148689288)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1422644b889) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xfb5ef25c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14d8ea)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13d84a)) (leaf 0x1e6394718a3)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12589a)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xda19422825) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x10ce12422)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x18bf102ae)) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x12c8a8)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14b866)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x126645274)) (leaf 0x1c23746689d)) (.fork (leaf 0x1c22844e891) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1288a0)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x11762726c)) (leaf 0x1ba354698c5)) (.fork (leaf 0x17627c4d893) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1308b0)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1508f0)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x134e624c2)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1722a453889) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcd593242)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e6627e)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1025fd3f8)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x173ee02a0)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xe65c5388)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x15069928c)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x11862926c)) (leaf 0x1ea35469895)) (.fork (leaf 0x10f19b) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdbdb035e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x142e7e284)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10de14266)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x10e195) (leaf 0x2b3)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf4de2258)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1616bb296)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x13b8c6)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1c22844e821) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 12 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(bitC h 9 1 0 (by decide)),(start h 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be70280)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x108e0a264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x1548f8)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xecdd2254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x159eac292)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x139842)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe0dba24c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14968b288)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1358ba)) (leaf 0x1a233464851)) (.fork (leaf 0x1422644a889) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1696cb29a)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13065927a)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd159b244)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x140850)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x105603262)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1528f4)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1298a2)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x148860)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11c63126e)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12689c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x145e84506)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x110619430)) (leaf 0x19a3144684d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x102a03) (leaf 0x164ec2582)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12be50278)) (leaf 0x1e639c728e3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 51 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xd85a9248)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x101163) (leaf 0x13f6774ec)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ae0e41a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1568fc)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf0dda256)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15deb4566)) (leaf 0x2023fc7d8ef))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a8c4)) (leaf 0x1b235464859)) (.fork (leaf 0x14227c4e821) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xe3dc024e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14ce9228a)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11562326a)) (leaf 0x1e6354698c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xff5f725e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14f8ee)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e2bc53827) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 49 5 (by decide))⟩,(up h 127 [128, 125, 119] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xcf597242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x137e6827e)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1035ff3fc)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x176ee65ca)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe75c738c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdcdb2362)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x144e82286)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x134838)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x2bb)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12d8aa)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1626bd578)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x101153) (leaf 0x129e4c276)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15a2a4528a3) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 8 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(start h 5 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(bitC h 40 0 0 (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13de74282)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x109e0c416)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1558fa)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xeedd63aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14a864)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12263d272)) (leaf 0x1b235c64859)) (.fork (leaf 0x14227c4e899) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe2dbe24e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1458da)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11462126a)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1b22844c889) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12f8ae)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x15226444809) (leaf 0x16bed029c)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x13e8cc)) (leaf 0x1d239471865)) (.fork (leaf 0x16e2bc538a3) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd2d9e33a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13ae6e280)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x106e06262)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1538f6)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1576a7290)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x11e635270)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x17e2844f81f) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xdfdb824c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1448d8)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x13225c4a889) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xfadee25c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x165ec4586)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12de54278)) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2b452825) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x12581a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x141e7c284)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x10ce12266)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x1578fe)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x12c828)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15eeb656a)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x125e44274)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1822844e891) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x128820)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14685c)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x116e2626c)) (leaf 0x1e635c69853)) (.fork (leaf 0x1762744d81b) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x130830)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x150870)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1622a453889) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xce595242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13766727e)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x102dfe3fa)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1518f2)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0xe6dc638a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14785e)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xdc5b1360)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x143856)) (leaf 0x2023c4778ed))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10e615266)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x2b7)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf5de4258)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x161ebc576)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128e4a276)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1c629c51883) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(start h 3 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141852)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10960b414)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x181efc2a8)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x15aeae292)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12163b272)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1be27c4781f) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12789e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x149e8c288)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x113e2026a)) (leaf 0x1e234466891)) (.fork (leaf 0x1b22644a889) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xfcdf225c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14e86c)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13165b27a)) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 36 7 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd1d9c336)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x105e04406)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x17aeee2a4)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe9dcc252)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1388c0)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x17e2844f897) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xdf5b724c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x146685508)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x110e1a432)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10d197) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x12e82c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1656c3584)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12ce52278)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd95ab248)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1428d4)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1338b6)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x188f0a2ac)) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xf1ddc256)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15e6b5568)) (leaf 0x2023fc778bf))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x125643274)) (leaf 0x1b23544c859)) (.fork (leaf 0x1c22844e899) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xe45c124e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14d69328a)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13683c)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1762744d893) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xffdf83ee)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x16fed829e)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13466127c)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ce2dc53827) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x122894)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13866927e)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x131832)) (leaf 0x1121bf)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x1776e75cc)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe7dc838e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x153ea028e)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1ee3cc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdd5b3364)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x145683504)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x10fe18268)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bf)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xf7de825a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14c8e8)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13c848)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124898)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13ee76282)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10a60d418)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12b8a6)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15d6b3294)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x12363f272)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1822844f89d) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xe35bf24e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14c69128a)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x114e2226a)) (leaf 0x1ae35469893)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfedf625e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x16ced229c)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xc21742d855) (leaf 0x13365f27c)) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x123896)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f280)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x132834)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x14224446889) (leaf 0x17e6f52a6)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12a824)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x149862)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f637270)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e26c4b81f) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe05b924c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x148e8a288)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1722644b889) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1686c929a)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12f65727a)) (leaf 0x1e639471863)) (.fork (leaf 0x1171a5) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xdb5af24a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x14267d284)) (leaf 0x1da3345686d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10d613266)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x18c7112ae)) (leaf 0xde1ac33863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf3de0258)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14b8e6)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x126e46274)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14227448821) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f69728c)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x11762744c)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x101dfc260)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x172ede2a0)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1622a452889) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4c3644cf78d9a10fc67a86e1043e0a4413d4cf58d9a11143b5843e99e70b2416584a499d7087c3708217045e1b7c3418cea99e3027c0508c3c99df1a1c33b82ae99db1a3c36d4ceb8a5218542fb4ce98ad615bc61d4ce78da2046c391811699cb08742ef86de99c707e43644ce18db2161c609858a99bf06fc0dd8c3899bb0a5c13d4cdb835a06cc61e4cd996822d42646cc8d135d335e64689ac99ab32344d54cd3991a26a2668cc8d134d318663088c6999f31844624ccd98c2230a665cc611181332663088be98bf317c45c4cc798be22da662cc5f1169330e62f88b29983317c4584c5d98ba227265fcc5d113532f662e88989977317444b4cb998ba225265bcc7f111932d66358836996731ac41a4cb198d620ca657cc6b106132b663b881498e331c44024cab98e2200a639cc730fed319e63987f497771f9c5dd8c670fb132a65dd87d4994f1b0c1ee4ca58d8e0d52651c6c3068132863638312993f1b140bc4c9d83f61b7264dc1670a621b7a64cc6770676126a64bc3e70885325622383d30855324e29386150a9532464e089c3191f14dc36d4c8d9346311c4d24c8b913e0f6c4504c8981d21b32643c6d1028e052436683f109413216365842b0e9610a2641c80d101e318e19e86ce98bb2244622889298bf22b44578c6d98da0fcc1fa86d1019a1b82636c6cd0192032c36883f70dc131a646488cb18cb037c36584130d99318645d8c4d117931be1bd80750da531f643e887b10a21c7c4294c81811a219a63fcc7f10ee219c63a8c7f18f231ac43b8c81104e20dc4248c7f18d631dc43b8c8110f2217c430885110a6211441a8c7d104931d641d871d10793206433881d0e22207a63fcc7f190231ac41c8c79105631d440d8c71101631bc6308c6518d231b462f8c5d169e2d343cd4c5d98ba1ea262fcc5f0f6d31b663687c098d331a43e74c6598ca1f7a630cc610fdd31be63787fc990331ac63c8c7718e231cc426884f107620f441b88271052207440b88050fee32046338c630fae1f643e987c7177a1f12640c7e7011e1f8263fcc6b18f231dc431886510a2214c63d8849106e20a463ec815101a1c344074c7b90a6214441d871910792eee5dd87c318821f125ddcc630f8d31ae4168c4b105d31e663b8c75103131de63b8c7918d6319c63187e90fd61f8c3eb87d90fa61f1c5dd87c498f331cc3fc4c7798e2201a63acc7518e631bc3fd4c7598e22022639c7f118921fca638c7ff18862002637cc6118d61fb2630cc6518c21f72632cc6918ca1f32634cc6d18d21efa636cc6d18de2d345a5879898df31743d34c6d98be1ed2635cc6118ce1f6a630cc6518c21f2a632cc6918ca1ef2634cc6918d62d2c5a4879698d731743d24c6998be1eca633cc6118c61f22630cc6518c21eea632cc6518ce2d245a3879498cf31743d14c6598be1ec2631cc610f72318c6328b4516861e42632cc5d0f3d318e62f87ac98c331846318b47168a1e4a631cc5d0f4131863d78c5f8d8a1eaa62ec6c10f39316e00487490015316600487470015315e00487450015315600487430015314e004873900153146004872f0015313e0028701000d313600286ff000d312e00286fd000d312600286fb000d311e00086f90005311600086f70005310e00086f50005310600086f3000530fe36386c30dd930f636286c10dd530ee36186c70dd130e636086c50dcd30de00586bf001130d600586bd001130ce00586bb001130c600586b9001130be35b800a985b1ad40054c2b8d66002a614c6b10015309e356800a984b1aac0054c238c96002a610c6490015307e323800a983b17440054c1b8a92001a60cc547000d305e2a28006982b150c0034c138a82001a608c53f000d303e29e8006981b14ec0034c0b8a72001a604c51b0005301e28c8002980b145c0014c038a26002a600c409000d2ffe203800697fb10140034bfb8806001a5fcc401000d2fde1ff800697eb0ff40034bf387f6001a5f8c3f9000d2fbe1e3800297db0f140014beb86da001a5f4c36b000d2f9e1b4800697cb0d9c0034be386ca001a5f0c363000d2f7e1b0800697bb0d7c0034bdb86ba001a5ecc35b000d2f5e194800297ab0c9c0034bd3864a001a5e8c323000d2f3e1908006979b0c7c0034bcb863a001a5e4c31b000d2f1e18c8006978b0c5c0034bc385f2000a5e0c2f700052efe17a8002977b0bcc0014bbb85e2000a5dcc00705de00125dbc00705da00125dac00705d600125d9c00705d200125d8c00705ce00125d7c00705ca00125d6c00305c600025d5c00305c200025d4c00305be00025d3c00305ba00025d2c00305b600025d1c00305b200025d0c2d100112e7e0c18004973b06040024b9b82fe00125ccc17d00092e5e0ac8000972b055c0004b9382aa00025c8c15300012e3e06a8004971b034c0024b8b81a200125c4c0cf00092e1e05b8000970b02d40004b83816600025c0c05700092dfe02a800496fb012c0004b7b809200025bcc04700012dde022800096eb010c0024b73808200125b8c03f00092dbe01e800496db009c0004b6b804a00025b4c02300012d9e0028021000d2d96002801f000d2d8e002801d000d2d86002801b000d2d7e0028019000d2d76000801700052d6e000801500052d66000801300052d5e000801100052d56000800f00052d4e000800d0005) (q (ReplayFast.packedGroup 6 0x54428286cc98ef05243694c7f8d9a0fc46f14cb383ba169c36c4cb58dbe085c141824098bb09443704c5f87a2124a630c6d107d212b42514bbb942606e450a4e4d9c9a2eec6308c5f197e22ac62e8cb5196631fc63b8c7918d6223443d888f107631ec640883d107621f443d880d101e01f41c286c8990320544148c81107621ec045881c990320dc41288351096217c6408872996732cc4228cb718fa216a65accb718fa32d442f887518fe223a5ddcc6911a9393646b88e698e731a44694cbf997e31cc63888751c9a32d44304c73911631c44378867111221f4390887a98e3393442e885b18f6393e65888409c9b32c46598846996332c47268e4f18e231cc7258bba9c9f320c4094e4d9c76208a725c7e11bbe1f8a724c99518a2265a723c9cf189e2742722c6dd150e08345444e158d96385436f8ae70c762ba270acae71bca2ba26b1cd63162638145884d638dbe358c5898e151621358e6b186e4995b2cc462c8b329c872ce462d8b3a996b32cc4258cb51c7631e44134cb39966390c6418cac9c8738ec4124c83901a1b3c4078c831a4a1b22634c6cb119231a436984191195324636b89c3138232440bb86e09c83044c3684e3f8d9e19d471ec3d9092538ee40e8d29103d38e643d887d1c6f0efc1dc8c3e9a5b1b441f884fb1a5938d617d838a9c67312c61e4e318a52163a717c301085938b61f384409c571b7c6088c0b0be538a62df85b90de1389e24b86ce9b931b240fd81f31b92341a712cacd04ce2b3a711c6cd087e386c5ea8c3e9c431b7c2fc87830bf5387e2c286d89c3b12443674e1b8d9a378c5f9843e9c33252c4a684bb0d9d385e371828d04f5385615e8e050dbd384e15686e49c231b5c66d8c3d005e34aa707c4270d9538360fc86d49c1700d40d04e0998ca10643694e07838e1b72702c6850d9d380e1d68c3e9c031b74039820903c937fe1c886c89bfb097412f8c3c9bf7017c0318c389bf308b41158c389bef1b5c0d28709035137d62b18569187d37ce36c858b0f0616326f8c5870db137be2fa86de97bf1b6c2ce8bdf0b2537b61dd83bd0de137ae30b86130c22185461f83b5076e1bc26f4cacd0c322b3a6f3c5b30b6e30fa6f2c2850dc5378e21d86cc9bc309d43714ddf80761b5a672cce504e937766728da89bb7252c092894c9bb30f041e186f09baf0cc41c54dd588ba116c3784b898d9a1b5c6c682951ad206840748b9b171230f26e9c68f0d261b8469186d097b31b4c2718bd89ac72c445898d630cf21b626e8c6d309fa11e42694dcf89c6133a6e6c5af0b5630fa5ecc6d3081e0dd42808d569a9b186c31086f09b671b246d98d4d17b22f6c1c44dcb8b2e1b6a6e4c3370db1371e0d186d69b8b240448a4dc38db61a3c2bb85351b8316743ac85969b7f1b4c20784d69b7b1b8c10f828d1b5136ee2c786d89b7319146d54d85842636126dbc6e3043e0a3c6d44db58b3a1d6c2cd4d5b8da214241a5847d1ab536ce3648be717c60e226d8c1290da535d613686ee9abb1b443658d5d1aea129a6d7c3cf079136ae6d586e29b5b1b2c21a8437084d36ae139873b04ed35e6371828d1af136a613986e298ab2bec62a8afc9a6f1ca40944bdf97be34da6d3c6d30282354a6d2cacd159e189c3148c3e9b47052c04d4da1987e14942c74d9f84261b7a6cec70f0129366e333877d0cd5366636e81e50e6e07826a5cd4b0dc5365e5188a4298a72a4c6298a949b132c746c44d95828e02526c9c21f0551364625486d09b1f085c1554d8d8dae0a540d14d8b8af6351a6b0cd61164d36266b08b249b0f184c30886f09a3b10341f68d1c9b0b0aec1584d838c161b826c0c6d5182a30642ab4d7f8d92138c1ba838c9afb1b546058c0d0aad35ee36881091af61b3a6bbc1691aed35ee25684a89af308441394d778a5e1b7a5fbc6cb084e2fdc2124d3b97ca34ea6bacbfd17f2108a69dcd3b187d35766ae86ca9ab7356c3684d7386e20caa6b8c3d5187d35be0f186dc9a771b5469d8c170aad35b623483c89ab31a646ac4d3b97ca34ea6b5c449088535a636682951a1d359e224844d0de135965668261159d358e58882bf162535865908c571645357e1f886049abb2fc45f984229ab71a446acc3f1093d35462bc8d509aaf13443be84d69a8b35143644d558d92138c1ba838a9aa71b4c07e8d2e9aa315dc61d4d4f81e21b326a6c6d109521dec2504d4b8c6e18fc36f821704e935265f38bf9187d351e0f086dc9a8b0e2c3ae8388993f327c647cc8f0dc1350e2e58d4183ca1b7269fc6cb084a1db42114d3d8d121a2c3784d3b982630fa69cc6db0b361e242ca4d37983630fa69ac94b023a2532693c6370c7e349c36f4d338a5619cc2fa4d3182561b4a67eccfd0db134be09386d29a5b1b4423c8691093d34ae36b8d2b0e6a068a695c1a70dad34a602986d106a61b6a693c21104f13496026833f0db1307e3658c1f089a10aa691c6cd018e0a3c6444d218d960c14225842c9a3f1b44349849e9a3b311423883cd0791346e063824c9a33115422d8cfa9a2f1b341f6843a9a2b1b6c29a85929a27166c3c285989a231b6c347856d0b25343e07686cc9a1b139c27686f09a1717842f18c3a9a131a3c3724d07871e1b22682c21f1a070b241544cfb8b4233ea680c6dd03f2078c67fc1c3038a30e267ecce10b1633ee2d28c3e99f3) (ReplayFast.packedGroup 6 0x2ca466c4ccf96562cba639cb29165d3e267c488f69c9b3e2472688f89997332c4704f899f1231cc6678cc7197a32fc4544f89999623927c3cccb11c533665968cd89ac32c7c6b04d63961e358a7c2cb0d1ac539fe5858e7e9f072c2473f4c5595ca3152722cae318a9392e5708e4a99532b7c6544c67950a319a655ca831955314e5408c531c8a2a32629cc5315313e065008c919cd627b265dc9bf1975330e4de8cc2998b26ec6624e47936e3332735ccd11cd6391c4da8c911389391e72389d29cd727744ef4c8d930a323266bc98319ad33564c08cd49c9325f46694cd19efe3344724897b1cd6262a724ce4913313dfe4b28f7d929e3dee49c8f7992463dde4898f7591fe32e64768cc198d2236a664c8811c7531a670a8c6919923304451887f197131a663488cc9c2b21a4656c83f10a932be3e98cae9c871f446574cd999b2390c6568b369c87390c59f4cd999b238546568b349c2b390c59e4c5598aa2be470a8aee98ab31545814e4b9c962bdc70a8aec9c9731545804ca999522bd470a8aea9953315457f4c6798ce39145484c6798a62a72655ccab1c8a2a3a655cc531535320e6418e451515320e6298a96997732ec6418c911399320e72389da997727744f34cc3998632ec64889ca9977391c4ec4cc393ba2792662ccc5198632444e44cc39c8e275a662c9dd13c533366668cc51922271a662ce4713a933364ee89e0991b32346668e6b1325333672489a099af335c6668e6b13213336724899e99ab33546668e6b131d3336724899c99a7334c6668e6b13193336724899a9997332c6668cbd114e3312665cc6911a138ee71d8ccb198632ec4524e3b98d2233a657ccaf1c76320c6558c671952392a7b9c3091cfa1b227b8c2250dc208742ec86de9edf2bc472d8af29edb29f464e8a7a9ed7083c36b4f69988a036406280b89ceb07d473a4f6783ea1b643398e749c5b1b342238e2c9ecb07e46e44e2f8d96112c7174deb80e603e40a180e5026136be6228dae9bdb18443098ded1bd5375e36483771bad3d8e6218d729ec31a3c37086930d2a346c3684d7b81fa35ea64acc950d95321e0a18c869ebf31dc2864c93989e324a7aec6e50cea176c3324d059a0a1b927adc2730dc5316e1498c5b040e0b5a7acc6c9071a1d5467c4f578d9e12643ab84969eab0abc3724d9d9b3a026268ec5e31a39355e6ab86d29ea710fc3664f51888a1b327a7c2af0dc93d3615486e49e970ac43724f49849a1b827a3c4a70da13d1625186d09e8712543674f41894a1b4279fc4a10da13cf662885149e7711043664f3988861b3279bc42d0d953cd60eb86d89e6717dc36f4f318c0e1b82797c60f0dc13cb630486e09e57315c3504f29989e152a793c6050dc13c9630686e09e4707ac36e4f2183d21b7278fc1e70db93c761c586c89e370e243644f19871a1b2278bc4d30da53c5626786d29e27312c1b74f118b1a1b62787c59d0db53c362c486d8994b34a46524f0b988e056a784c58b0db13c1e2af86d49e0b157436a4f0384821b7a780cc4501713bfe0ec86d89dfb076c36c4efb989a102a77cc18f0da93bde62080289deb092436f4ef3848a1b7a778c2430dbd3bbe12386de9ddb093c3704eeb84ae1b82774c2550dc13b9e12986e09dcb03ac3664ee384ea1b8a770c2790dc53b7e13b86e29dbb31141e44edb822a1b4276cc1190da13b5e0cb86d49dab065436a4ed383221b52768c27b0dc53b3e2fc86de9d9b17ec36f4ecb88521b2a764c4230d953b1e21586ca9d8b155c36a4ec3884a1b2a760c5fd0dbd3afe2ac86d498b331643574ebd83421b5a75dc5990db53ae62c986da9d6f199c3724eb58cc61b92759c4d50da53ac624986ce9d5f17cc36f4ead8cd61b92755c6690dc93aa633286e49d4f0aac3724ea5825a1b4a751c12f0da5344e68986da9d43310c1954e9d89ae1b4a74fc4d10da5393e26686d298eb316c16b4e7d805a1b5418586ca997b32f473e888510fa21ec63a8e7d110a31f443d887d110e0ecc433886b10ae393c41d8c6f107931d605386c898e301a436e4e7d9cfa31c44338c751d3e39f474e8e4f10b220fc6578e3b190632ac6338e4b19521f4438287d29d3f39f4364885310ae3a747274c7590a2215c63a8e4e9d3b20ec02e883c9b9b29646e68a5a9d371b4c267877109a53a66367833b0cee0f6c2494e9780e201b461c4e958d92138419d8d069d2707fc6a04e9188be33ea747c6cd01b203146444e8d8d920c1c6bf4e8b91f6113c47e4d339a661b7a744c21b18713a1e62d82d6992f1b342238c969d0b1b3467a8e1b089630fa741c5b10b6a1bc2740c2790dc5392e72587e498e331c44374d639ac62c5a73fcd63162939f663888709907320c4084e3b9c76208273dc6d90a56170c2c34e79887a1b3273bc55b0da939d636c81f903fe1b54295858e9ce7284c0da8a149ce3252c258894c9cdf29642d38a5a9cdb313c61e4e6b931231dc4c34e6992b2256c4a5894d127e1cb449b4e67893e1b42732c6dd03c21c5c0f54e6383261b52730c17304ad397e28084cc9cbb137c2674e5b852e1b5a72cc0c704a9395e36a81970e06064a72accff0565394e3718223051e09ca728c073026132de07786cc9c231b5c1048e109903168c2cf86f098f715b42b88d039a061b92635c6dd03de08140f54c798da20d4468f4c7798ee))) (q (ReplayFast.packedGroup 6 0x5040638cb6a18727fc36b8a1f144243067398a0713d227ca79fcf3f0ee6399a85fc4670d9d416e30c82650dc1417e26f86cea0971b7c3398e4d8a4637ba85dcc8b11ae42ec7264e438dc62a7c7b88aa099171b2c64586ce9edf3dbc3714caf8d9632bc7b98e42a0b3416436c904b20be1b527b6ca7d14f642f47b6905b0da942f684d86c8a177332c7c4501fa03e1b62695cdf51a5542e674588d8a16f04dc8298eb0a16b18bc3168c3ea16721f4053887a9823304479250b18a4237ba857cbd7177a30ea856c5691a55410682086dca0431b241d68303204242ae3a98f18a1530ebc1d886f0a043408436450a78eaa36ea852c6c909d60c1c6a250a38c723792850c6cb0c6e0f6469f4de59bca1b7a84fc15f21392fe67588bf91e85409e36784eb204d42760b98f0aa137426c2e582010da9426e2e386d8982330447935099856a0aca84bc6cd088e0f947a850958ba63ada82ad0551e0d424e1a884aaa12306dc61e508f85920aca846c6cb088e0f4c64a874f1e6d422e13f86eea08f1b4c0a09046a113111c61f50878db61a4c1a88eb8a10b2b1c7d8903521072b5456b8d65157a2b0a71dc8fb01ee23f263ece8b11d63e0265eccbd18fa38ea829d0530d9d42064f98a06a0ff23ec22c88fca0fb2b343178acea0f71b6c67d8dc11a2614cc1a38c3ea0f31b341f38f2517fe3ce26e0cdc10db531763708c5d0e6a3ba283bc6cb07a6116476350758b4a0d1c75d507395622b0a838c6d919361b040b5506f98e6331a5e4c6cd18fe0fc45e4506d924224a2835c6cd0da20f947a38bfd1e7141a61998fce9bcf29646f38a5aa0cf3d045fa8e6697cb36ec5f28df0a0cb03e407d8c389c4f1b3c2568e26a0c728dc51d506191f6114447e505f936235dc4d9505d8d1e0b3c370505b94f63f4453e50599362326c4d95057826a04cc3774edd87963b7263cc69306a231e45fa8f4097932f2479c50558e9e3c12801c6d1095a400a829c3d90d95389e36781371c4e0f4c36550519dba30ea5fdcbfb1c4d413e70486caa09b051c0484e2394a2298a5e5cbb3175e2f2c711504b936240144d950498da6051c823c0dd1a5d41161468ed0a08705d47854d538286354a820c1f51add2f3e7618bcf1d8d40fe3b18e0ea07b2ad481dcac515a940e61048e64a06f32cc61e50359f66392c6b08f8318e63624663500d81fa1b44811875b201940ce2578c3ea06310342088c3aa05f24a449f502d88be3b227f0cfe10dc540ae1998ea0a0531b8c1479014a04f0f4c7585025865e3a82811c6d107ca12b47a34bd19d7e2f447834da18db233f467d83391b41408618183ad1bfd407e67d8c3f0a4a3c42806c0fd201a1b4280ec6d90a561a0c6f85013a0261b8a80dc6c90b820c1c80cc6c9067613ac78e50178dba399410486d6a02b1b8c06e8da8a027037414a8da8a0230a2413f8ed0a01f1b4c09981391d4940361f28d7aa01701cc0a180909c0b1a1c70286d897c73ac45f18e269fe31b7c7f28ff09b931b643418e7a99c7338c0fc83ab1b91402626f8dbea00f01840328c38a00b326c0b286d8a0070fa47a3500189be103c26c4fff8d061b3a7fece4f0ede3c5a7fdc41d083630ea7fccfe10d9a107c7714ff78d9237b47f283011eb136de6db86cc9feb105c20a8c3a9b5f10546d74ff38d920cdc1d58d069fe31b7c7608ecd0a4e0f5c61f4fef9d9a30546f74fed8baa175c61d4feb8db20ce47a18beb1e113fa606e86cb09be382474e4fe785063f827f2c6150c2e30fa6e7c0dd0d9638246e74c6398c61b227f1cc7702823c5a7eac0651fa93f8677187251da13a2610c8e889fbf13dc26e8d569b0b36143724fdd8206040461c4fdb89ee136c78b4fd98452089c61c4fd785760aca702ce05057e1b7a672c5d319ca0a0c36f4fd58056038477b4fd386fa3a827e8c2030b861b627e7c5db0bba30ea7e6c4650d9d326e64d852d0da93f2e369840f09be3aca7e4c2830dc6084470b4fc78ac606d436a4fc585063b827e1caaf1581320e5518a7f19053f0652e8a6c9f7f28e45274fbd9472292a7ddca1714553ee64f78a029c8f27bc5044e499c92391a7bbc95112cd3dfe4a8896c99a33dd449d4ccd924a24ea669c925128132e665c89149923237447a4c6998d223ba7c0c8dd11dd39ae7358f81143139ae7358c91140939ae7358cd3199a33444dc4e6b9cd627c2669cf7d19a63dfc4bf4f7d9ef63df44b44f7b9ef23dec4a94f799eea3de449e4f759eea3ddc4934f7599723dd448b4cb9998232e44814cc198d233044784c69999231a446f4e5d81ba1b4c0718e5d0d95349e69386e29adb106c2eb8c4507da0f446b64d738af20cbc6218473069a35ca7dbc51107bd3ed634f83589ac71aa418a4cad8d4e0d0a70ac2d502f532c6169816c997b32f46584e3b997a21ac71d8e151105332665e8cc9195a21b262acc551ac539167228d629f0b31547c24fb39c8a3e127d8cacb15b53ebe5648ada9f5b2b2c56c4fab95922b627d4caa915753e9e5548ab89f4b29dc6334fa394ae29a27d0ca5514d13e7e52b8a669f3b29545334f9b946229127ccca3314853e5e5078a229f2b28445124f93997627ea646c97319193e464ba8c8c9f1f25244ae4f8d928e25727c5c94912bd32fe48e89309c9b39344864cb190d6332265eccbd1962210a65ec83f10b133665958cd8998f) (q (ReplayFast.packedGroup 6 0x4636365844707aa3b1a8c5c57b0db5462629490a6a30f1b6c67d8c3f0a663c3a8c2c1f31e45331666286c8997716046f74cc5866e0eac6ff4f8ba30236aa7c7cf8f1f16252c4a68943126e1cb449a50f78dbe19d46f74be19e322f8478e4f6d9eda43da633cc6721ed3e9e6338fa699ab33546624fa99f12242a87bd0f71f51416687b8ab698a7314c52e8a709987330c82c8cbb13f9460e66189f8a1f3330c4fb4c5398a643e2655ca751955456e03b915aa303396c371517f8db61a7416786d09fb31b2c27786cea2b32ec48ac4b5b96b63f62825d04b0dbd41e683c86e0a01b42fc8064feb9fd61b3a8bec1bb213d35de2b68d76a247448c3714c9b8a46326a86ac14721a93d76372846d1eb9320e36985011905425684a86e4a1bb43743724c7998f21b426dbc40f1c1236da804d0090da53fe67fc86e29fb73f6c3694fd388d60ccc7e94fdf9fbe1b4a7e2cfc50dc53f9e7f386e2a2f7396c13d4e598dc20b2472c4edb84e23b6a751cea30da5438687086d89dcb3b943664fc99f921b8a632d0bf18ca13146974ca39a4a328a648cc8b192145e6027809699cf339c368517798ee050c79fcf3f0da145d60a186d0a2e71a3c75651718cee3aaa8b7c6931d5545b614486eea2d711b47545169879a3ac26dacdb50db5459e372856d0d1e42528b2c68f0dc138fe367833b09d638fa8b1c2831dc54586110909ca2bf29cc6554c058db633a461d8c051e1d45668ac86dea2bb00dc77b4fd99fb2427275dc6db0ada1a4c75d515b80f230e28accfe507ae3cca8abcc11187d3d8e1988f6299cf050c673515597a62f1c7a8515387c23b726bbc67708ca35da898c6cf22623ac28a8c20903d931be035806f187131c66388c6f0d91453e04b8707013145367b68fa6a29737a4370513da27a1b6c73786d8a293025c384809aa28f297c8a2d0f914de314a6cac0391b29450e3648d070e9637fa844c44b2111450614786e09d2323ec47e907f1d2144fe5ff8c3ea27b29640ef8a5aa27721f4055887aa27319fc62c51379d3e1de478a4e439aca36943704fc19f82390a89ac6d3081e13ec75951278d9a03748934f45814e0ee43644f419e821da47a24e059c0a1b3a899c6e104be030c62e502588c60d3c81251318ee63872774c6d1126a39c449f8954a1971b2c18390caa06b1b244299034a07b43dc81e4d3595aa392a6edcddb1a6a1bba7a4cf49173a3ba2897c6df07aa37ba896c6cd088e0f9479c4d599ab21b4268fc6d1069e11f468f4d7581ce2d4c0158d74a1170a048454e6992b639a449a893e9d473a8c38a8d2e9aeb30e46fd8ef69c4b2b345678e251ae9323e4a590e312993e1e7c38c8e9da71b5473187311da544166859104a2570f6c3654edb84c209bc3708c3d0c4e3b6a894d0f71569449e14a8c88a24b0cdc61f5123852a3f12890c6e1051e3ba288fc2630c321b8288ec0910e26024a88dcd291b9535de349866ca00b40146bb86d4a2331b6477e870b1dfd444e5d38ba322261b4a6b4c4fd1ccd2dd601c8d8ca21f443c36f4f2f8dc23cbc3b58f2c97131b345c486d70d9a00c414a8dc716ea35a288bc02f1b39318e270833b1e3934966928c62a22b42d46248c3ca227137c7fa8f14a22311b433b866ca21f3ccc3b28ec0a21b11e4348866c9937147c64d8cb50da93b6e6248c3e9db31b4476c870f1db52e2601c8b889ffb382477050d58da631dc0a590d51ff942c636f8c3b1f9e42c27e5cfcb0da5442e63b8f46a207440c367510982963222883c5d3220b1a3c3364fcb89f63f2a881c46d1c7d305e04a8b7f01212f4636e81f5038235ba783cf0717a2305c61f50bfa17e03fc3685101a1463b7a701c3ab1c0543fe05180a50ddd43f636582830dbe0f6431d8ec2a00314048004f7b8c763b7a6c7c6e50576363a7c3c1770dad40d68598cc8a10b1b7466f90409edf016c03986c918de3a72853c6d9214e3c32867d0cf1ede4212867c6df1ede2b1c7d890cf2069320e1ba8e9c9f4b3dbc81a4e459ede39127b6cf6d1f49390e7218f6d190532a67b78ca898a73db46294c8b99163e1a724d0591c91331682c8cc4995f322c6578f7b12d9330e82c8cc29f2741647c94ccb9916332a7c4cc8b1f1133466458caf19a13de66458caf1ef139ae6578c8b20b239ac5154c69995e322c6344f7d991632bc7be50fb995e322c7bd89669973322c6578cb89993322c6578cc8997b322c6578cbc9eeb322c6578f75128132fe85d8cbe9f673dbc7d94c559ede31527c2cf6f1f09392e7b78e4a9f53390c7d44fa79c863e9a655cf6d1955319e7b68a7918cd43e67218aa4a1ef390c55350f586ee0de461d50f38b9231626bbcc9b1aee1b62878c2cd0516082c0a78c74a1df035c06d8c389cbf397c369505da0ba1b6a876c0c71db143ae70486caa1d31b6461d90df0a3e37c2873c0e501ce30e2872ce69123e24a26a7c6cb1c5e0c042258d4ea1c712e425b8c3ea1c33c343bf8f08a1bf15cc2ba8c3aa1bb1a4484ac6732129436e02d8096a1b31b2c79b8d4f8eca383a772cee50e4a353a86bc6e3052a03846d44d259a4a1b3a86ac4790da1434e1a48dcaa1a321f41d9887aa0973f3c8258c3aa19f2b5456b8de9157e2b0a866c6cb05f6432e2758ec2998332bc6458cc11b8a32e474588eaa1933b8c39f8edea18f06bc0d886eea0eb41d436d50c58d9a) (ReplayFast.packedGroup 6 0x40ae694902aa4d31b3c341926787b244c2932c0731aa5498e365844b0602383a930c1cf03aa3d2a92fc6271e512f365e68d06a4bb49646cc8cd498bf0cec3418c5ea32f0d3c8cb525b99f60cdc6f95259a1363502912c33b2449495e7a68c3ca20f15b488352558a5637c2907c6df0a52483a929d189224949462918df0a49f11442298c3ea49b148c868524b978e2f4c7a95249989630fa923c6770d9d488e7ac920d242a488c68352458b8243a276bced71e4542661619098a4872f1c78d52418c3e1894378523f947a2932660cbc9187d467643d913b16e230f27c1cf831b113d3e37282b505863d3a7ccc2b505721bba90cce050d063c0a90bd21724323e627d8d219242e3ec2867d219219d47ee8fd919d19813e9690c8fa49f77485c7dd4cafa33a47ec6574f9ba42e3e6a6cbd2171b2d33468ce91fb19a13de68ce91fb1ef131a68ce8c689efb46748fd8f7ca1f746748fd90fa997346748fd8cb8997b467465e4dc5a3f637127bad1fb233a3dd265fd1fb197d42ee8fd90bb123a24ca6b0d2191ac1362690c8d88a47b485c516523ba3f6246a91cd1fb123148de90b8a2ea44b170480e4e9589c23a549128f589e971b947a5872b1d4d48d61ba8e03072948ce1048d46a4632fe467e522f833e3672916cd6f0e363c8a6a4cce11a9148ae10480731a8d300637083e71802360a914c6e107ce185c6c15033895a40ca913c04f012548969069223a1363be2910d12b1d61487e09e80a922f13c0605e8f00a16b3a5c6a34e6ba3f6485c8ce89ff1cd547768ee8c4b216948768689008a437255c4908ccc9eff3dfc7c451b39d561e348d952198db648643708b190d362c6a90ccb1922fe2c6a90bc6dd144e485c51386db0ae228a290bc6d9038228a2734c9451cd12dd65ba86d6a42b341c3a68cf8a4271b7463882091b312fee6008bfa9e9b12c409186d09a93121c74a8f1d179a352270fc6d90a4a47f28fdc90f217e2442872c6d1126e250c8724d8f8dca06f46c74c9d993a47ec36a4c9d8db2399479186c9193a387a8fcc6e523f23d328f7cac314be47ba790c6dd03f23c8276bc19b1dad30462178431182148468948ac4a41f1b7c30a8ec09eef3ddc724520d9ee61b2a905c6df0c2a443a606cc0d18323cba904c94b02422532607cc0f18363cba903c6dd0412016c6a04f218dba082402d8f20a40b428c76f52038dc6085c7f34ca59b8232946e552019c0e351a81ad09b1e4533268ce8cc92069467641d8c711079475e495893f23ad302e6058c151e5d42fe85f919d0da547fe87c8a0aa3fb1b642e08e1ea3f71b647918e650b861b2470fc33b1c3d32b615d82171b1e1cac7a54cdda146337278fc6dd03ea016c78f4ca3994632b41ab51f98e7a384a868c46908d630ea664ccc9197a43444334f258db235046a385c3231636ea6c1cd830f0a3c928fbc0d901c233fa5b9c6dd040a07c46a04b7196e22dcc73151f58da6138474d51f38da611b474d51f19f1225544b54b8d971a30f28f7d14515613ab67568eb499ab1b6419d91ec9f133e2466a4e499f12392266bcf8919ad3e467c48f90991b3e246464e6b9f1239aa8f6c6d90cee37c2756c7771d5945a6367833b22d147ae36981411a5d47a603880331ded2dde5bb8b7b1c81479e0638258a3cb1b242e083071e39478e37286770ada3ada81ec2951b553e664f98a0d21863e545178f99147e3e74528914d14c63eac8af903d1f49430e50690c2a3c339bc524506d92b239a4738906ca21734c469b910aa3bf1b9423c86a50d1a3aaa8eed11f20b630f27b8cf710dc5438e87186cea3b7428c1418e20a3b323ec22f88fca3af255c48f8ccca3ab103c3655115a0b6445289fcbcf227e3b1a851c28721461b527e1c6e11e4e1e2c7984fc1957a092c55f4fb19f122af43708cd312aa25ac66a89f3140e286c5168a3b149a297c8a29059158a3ec46668f771c923ee47dd8fbd1f822acc5618ad71c9631546b0906f1b1239fc6548ad115a637a45568fc2a1232b3456786291db52eee5098a1517764242883c673220d474e5ae8b5719fe1b728e8cf511e72377c72d8ebca39f3cdc8e6c74f1d8d44ae89586cea3972ecc5db901ea3931b3c19984731d61471e26e84e50de1449689286d8a38b313c61f5115a23e44528e1c6df196a0a0c5c5cb8b1de944968928cfca3131b642d09188a3832e945d4840d079e0fac82851bf8da6037c6d35149809e45228dec47108e630ea8ddca131bea28528dcc3d3095a111c77d51b78dae0a6c01c8ebca36b1b8414d8d1aa3671b948c58eb49fe71b340a080dd1a4533163648cc50e963fca8d8c3031e3546be1da83bb1b4946b610480351dee01fc04a4f8992f23f644bb4fa99f523e248d588f29f133e2448451ab91f623f4475872711d13b6e5668edb159d41467e79050a35306f482051a78dbe0f6429591a59d5e1e2c6f751a3a0321b2a8c0d1811b5146860f681fd03e21bba6c9c46108da11bc36886e5059206f46c94d1b8dc20b2468d5045843e41128cfc6df1e661e04766519d88de1b3a8cdc37d06fe30ea8ccc6d70072082475e519786623a828cac0dd026145a6367867709d611c48b44d378da634dc6984f099e1243848c9cc9d0da946168c286dc9aa7354c36951918da21a44232900320663d1a68ac6db0aee34528c7d14514be29847378a491f79)))) (q (q (ReplayFast.packedGroup 6 0x31f491c534b97322e7c0d55149813e45229a4c63b1da14d1e37080c104be317276ec3e31db94d167048da8a6870a5486b933d1b514ba607080d918723a5c97450b5841242d29a0c6df176a2ee41ea913f1d5d4cfe853912f19f54cf606c8c389fab00dc7ea50678da246645ba8f871732158c8698c3f189a33c48a780951a5231dc833533b842e3b4299cc46d09be4cca99bc56d0db54cd6755878f1d514cce78a87611d6544c689886cea663255466b52e590fa21ec056913b25ca3e92997c6c906060eb478c4c638d920de4631532d815a30f2992ccc92649396e72d86e2a3fb1e1c8fe532b943e48da994cf771ce21b3a993c6cf19a239c47bb532599224aba991cbbb189646ea774c9291dd14bee66f92faa64311e475b531f8dca11948f1531d9ee23ada951c93525461b42783ce931e0d33662e08cd49ac3358466c4bf997f21b3a657ce050cee3d2a6c8c6d109f611846c84fa59f4a21f295dc68324fd3dfe7bf92bb195d4c6e7498da0a4ff0ce493f4f0797ca3c1c6dd4cab94be32aa6d3c6d322b6369a98cc05b22a1378e36685011bc54c5e8c18a0aa62b298465552bda57a46ea5fcc33b09c22fe26c8c6d107ca12b46c8531397fa30fa969c33725a5376643e8dd910f54c4619b85a50b214c3e6fa8ec4a61b11848198f56a2630cec2709130998f040c6824c7398e6331a985c6d308c213ec74e53098a663f0a983cf811b8a4aaa6c8cd910eb6408a982cee92531318e36485c105fa318a789c33906923c4a62fc6cf08d2138462f530389c2320a980ccbd1f014bfe50f923aa5fb06f497dc1f32459340e67f8d02a5471b3c48f8e71254548be0cd922ea5f327a47cd518f9f7e463a79fcd291e7d4bde5298a629f37391c91e89ff1f71330e3ab8f109aeb2ed45d79124a32f0ddc8cb51efa3de2b42927c8fb249e23f28e0c3d71df53d4e1878f52a13b070c84e4d498db212146a451ad80ca46b25d6cbad08f647025aacb5716aa35d27c8cf91198532366468cc29f273e447c94ccf991a3e4a6b0cd61199d31ce6b08c72a46f48dc7cd52f5a46e290291dd237147d3ea67d4923a99af25c466b5239920e48e293acce124e93c966cc8f2499ef428c67b52d5a5aa1b72919cc7124653c7e78f86dca5d74bac36e51a9a3521b72963d2c70da54ac695886d2a4ab495436c4ef39de61b2272fce5f0da545d62369174a5234a443655293a5261b628d9d1b30dc9472e5dc91caa08b4114371503da07a1b8a8accbb522b12d6e5ab8b5aa5e7082436e52f19ee21792977cf710bcd39267b88230a5cf4b9c36e52cba5961b4a912d2250db148b691686dca42b48543644d839b061b828a9c40d22a545f610a917c9b5f11d42eb83ef1b5d32866ef8ca0994f44ac65352d1a5a23922976c26904d633c26e4c1f51b913c7e0de8f1ea51f43fc94786eea1b743fc86d4d598da211dc1a784fb1ab14aae49b90e523ae25bc4b58cd72555445e0509116a5d706f40fa8d6e9c6f1b2478d91cb1c6d49069208ace9ad31b441a88d68a5d3014404851398b8a44e287dd0fb1c914b9e0fc9206a5cb09ac1348c3ca54f4a9c56652e38732141c1cb8c811a25489e05592269e7f1b4434c84fb1e7d4b8627d846109b14b7e4aa8f7ea58b4b148eb52dda28a297c5238a4ca59f33ec7f292cf187d3e2628e8f10995f32bc7c452db81fa050c7284c6398c61b2296cc1f519be35ba96bc3471e253d8e1a68f62a50b4a148e552d5820a33fc73252d38b4a3c42669cdc519a54b4648f90fa9bc70c446f152cf8a6614a479452cd8da21a641a885091e7f0fc479f523d943a48f2965c37509fa4ac2964cc771d654b1e1ba8e5ea58b4aec4aa506f9562392c5618c5515a2358483752c390fa02b443d52c19c0a0aec6f84fa590f602bc7d252bf8cee1b9273ccbd3178e39e295ecc4d17754aee73889369c672b345678da504e209bc7195257929625340909256a573052c04851f98dca03f48fc52b7929625346478123024239b295ad05915892f365e68f1ca4471b2419d83af09d2488a959c96f19ad4ac623084e11e2d4abe4829238a55b286c91e52aba1f23e2490b52a98b6e4242953d295159d36266e2892a999b3714666506fa0de32a473fce7f1b114a964fa8a06a54733347bb52a1949a4a7e50d923d147549563399254a2af2f248ab521b9256486a94ecc4f1c71486e49a8ee9127e486a94dca4d228d4a664b58f88a52f3714495893e9f4b02c43774f7d9efa39228abd07922ad40ee7d5912920763e9294ac26f04e230f2949c52b0ce62f928eecacd23ba2b3a948c44707aa3b2a947c13f01294a361a38d12a4fb49f467f528b98763f4e1a68fd29cbf140472f87751d3d4a2673989e8a50f407c942c7571b413eee7dc8fbaa5070bfc7615281861e41ea93fc5a521c149f601a8d9d01023bda8b5c6e50cee45aa93dccf11b3949e66a08d991e1132b637281bd195938f636786831c793d364a58f4d129949de3b48f52a2eb1b4c85f846522ea34ba93ac6cf09d6409c7f58c3ea4e71b4c23c9134a443050c0398d2e982330448444ef386020eb47ac4e85992e1b3461f830f1d093bd677a8ef31c0a4882938c5331b8149be3698073209149b6365844707a63cda935ce031eb1434e36d85a521a5465e23b9196990b1b841f386291b052fce37086cb0c2e0f546c18bf31909) (q (ReplayFast.packedGroup 6 0xdd480d92030da92d6e5ad8cc726794d2e19d8e3c9ae31b7c7f28ecd241e35c29b9c2950dbe4d249a286db0ad615bc36783d926e64d2c36f86cf07b2137c14a934526923b0c7b986831c0e44040fc8e651ade01849a1909d1e154d2e3648c5f26954dce36f86cf07b20a549a493450daa14ac8659372a697433461d4f0b9e161b840cc91a71da92e56664903910a149ae36484e324d5448e36f925d8c6e0f6469951a78dbe18dc8d34c1991d62f64429511d8dca11b433b9334a65b489c996530f8daa2fdc987512f89c644ba9bac6df0c6e0f3c2ee8d329ba71a4c6e9814b0da145be372847922dd44068808e0926ea1b948028295268a4de476f8f710dbe428c3398def07b21b3a880d37522021b9436d856d223a3dc48b586cea23b447460c925d22460a549ba8b950d92440460c911d0e661b949a5846d0d9d448e36e814b0072057410492e9224532c67b48e0e97274cf461c80371a454d2e1ba8dcf04f930668808b9526ea1b9436d856d18323dc48b586ce98334dd436f86e50d92138c2b68c1908da1b3a60cc6e50ce63aa480985dd0bb644be87a8f14a6cb03d461e5311a0264cca880cb95223a4dd437286db0efa44047f38fc91ee21b8434791e30d9d44069ba86e50efa1b2471f86dea65f41fc8ec918698431b6c6e08f2d1e4e30846404b958dba44740fc920698b316fc62c4dd58b3e33ec1828dd4a6b310cc70751718dca11b48b852a1a28a4a8452f511d8daa447436483070b82497436d93750dca401414a86dd26b23dc45ca932f0072052c10492e922023b145ba85690ac636ac98853598dba1b5488e86c90b82138c18393750dca1b6c2b69005052a3da47628bf704124d645ba81d126c94c462e0856d0dbe34cc33983d5262230fa997cf710daa1b2418385c109c61b9436d856d1d1a0dd499783af076244bc10886e10d1e36ac06e8eab0a0e0e641cb907b1a262fdc2d1863d0c661bc2897c6d5060e170436f86730c6e443c8978ec51832380a62cc6a30cde316288ed25d26ea1b9436d856d052a1b7488e86dd24ba4dd437286db0ada401414a8039029640e4903820900b64d2c5c981d120e232c40e5823303922d640288b7d013a33c40418c4d232a4d447b88e4904221b84367868f08da478a9a8c6d50b861b942b690051ed21b3c26f846d0cee330c9998f25060a1a8c35285a30b3e375288ec039029640e4104934b223a2e4c0e8907100a24d42724c6d50b861b942b686df1c9219cc31b8e75252634ac9a94bef859a053462d528389be0f64941928aa3bf1b840638ee6a4bb1b6c9ba86e50da21a4c23c856d0d9e478c7b8925d26ea1b4436d86cf0dca1a4c23c91e31ee20a542b686771b52036476890a320261b7427e8c791ad2477c9bb8eab17de1b7c8cd86c91fce30241048f06a4bb497486e8fe70dbd497636e820926ea1b6c37286d10d2611e42b691e31ee2401436a925d0daa0a5436e820900724d2c6d480d91da2428c86b86db200a016c81c8e93210a2e4c838934302de2de470a914f193e33c47628c4d060a330a92ec6c9203631c492e50ada59202429a8d3510391327e02d8295041200e49a59199193e42b483350dd8dba0824372829521ba19cc3708eb71ee2385c9ad8da903122e4c06c8e971a813aae27183751aad477e36886db26ea1b9423c86931ad213f463c86dd0ada401414a90dd0ce61b848ef8eab1d6e1a8c7b885db17de4d248148da9233603646ab8fdf09c61b241048e651726401c9a18d41188607fc0fc8e7518761b547838cfb19022efc9c2c5671d893c1e36e90051cca2e4c0e890071e0d4e0e36f93490d060f648d25375a6ea1b729c0c46d220d4dd69ba82170dbe1b3c1ec8f71200a1a0c6f782951ef647dc1168b9526b94dfe7918f6b1a254df60a58d229e573c442478dba97ff1b6c5e78ec7230e2ffc5fe845719023cac37853799c1236aa9bad37524064dd436e937b0db61b3c14a86d51ed236ac8fb923326f2406a9bdce0920793da68518ed0a6f31b5436e86cf09be401414a9039240e082478f8e0723ee07fc13e823d26f20f4c66183051c1e2f547625379a3ee381c36784df179e3b0c7b991e919fe4de47b486d09987368467d8cc2a6f31b3c230930d1eae2ee48e5848b1b413da60808f68a6ef118427e8fe8a51733a494553758db6401436f829526921b3c1ec86831d5e37bc3c586e11b6e137c9a08bcf19f61b749ba8c5f0676433471e8ce91b263c329bad37525ce1b229bac6df200a0a549a486cf07b21a0c7578def0f161b846db86d521961b2436f9005052a4d2436783d90d063abc6f7878b0dc21b7481c91f71b794dce36e86c90dbe0a549a486cf07b21a0c7578def0f161b8481c91f71b794dc685f901326654dbe8098eb2a67b038499e536da1463b8282ad0550da94dae636843919114da626f86cea6cf115c6405365a5a637d29b1cadd1c953b9607a8ee4a32f36bc8cb8c3aa6c30c047ac8bd321b1450e7fb8ded066e450a9afce15193d4d7685a86dc9bab3754707535b80720a5436e922d041206240c28d47035609f4038806d17224cf29acc2950dba08248cc8d47172201b49a15039a0721b72892c6df23124d0489253578dbe0f5430b8ecea6ab3dec6f7535399f60c1476253519962072a9a7c6d10592031c720534d87aa3aba876c6d1059243b263ecc91255e) (ReplayFast.packedGroup 6 0x33fc7bd91e91ee6434c36492591d8a063476f4ec58dbe1b542958ec525a64d5c6fa4ce399c6070c0e29342a1a73dcc14a930d0dbe082401c92e703fe020436a8d9d0a561b44762935721a637d66fa8d8ca1a71b6c34c90d299c70a547fb934526a2219c65e820914d640e49168d470d9231c4036807309c6258467186e1157a4c347998add1da24d0c62392f1052a3b4436484e321363fdc9a2820900722e540c38b74a5e34bc46458fa92176235c63e892f1f1e1b24271909b052a3fdc9a286db1cde291c5838de9236a465c36890e51e9649849598e05047628d48928f9124a62aac295907f231a27ac4759306a5e31b7c90186d520360c1c7618bf717da329c7db92f09e6708246a38c7120723ccc67186e120721b2427182091a8e01b4638922d21360a549a286db17e6338c1048d4718e240e4364922d21360a549a286db241e3d8c36484e326c21b846d78ce905f62f845fb8c3f259e3f1c5ba4f638da23d2c11d8ed0a41f1b6c9a890390d9248b484d82091a8e31c467186e1241e1b242718e050b063d2c78e86d105f636bc674520f9bd22af4039896109c6214414a93451cde291c5838867197a322c7d490bb14d62aac9078f63060e0c0417d86d513d635c46749185176a3d945f38daf11ae28d471c894d126e31f48fd8f8d125e333c56e92aa97e746d45f986e10d92138c14a93450db6082401c91010d323f7c9a1920320861b54869852b060e30927efc6e10d92138c14a93450db6440434c8fdf0d061b3a7efd34320864d848698d7097e71b447a592611c0a46246ba92531ae208ec8bd8bf29e671b7c90186d520361b3a7dbcfb70bd1465e27186db0d32465c86982fb17ee4b3c61f8fc716e93fde8518ed0a61b3e1c8cc4b958d921b548f283070b020cdc612d30f1b1946d69b086c89ec71b245f093611ae1338e1048d4700da440484e9342a6a34d44328865b0cae19643be86a50d460a5436d8ce30d92138c1ba8f631de646d410f8217054a1b8436f8c25172a4c3431887651ef63fdc6da8f3301ba38242918eab1fbe4b8c7ac82fb18760f8c82851b599c61b241ba84e326a2194432d86570cb21df48808295268a404c7688da91d3a428c8fb8c7709fa1b448da86c909c60dd47798b951fce41d436a51b58dc246d484e82c9018e3dac9a18b771a8d41d68f28307066e2fdc6da4b958d92138c1ba8ef31ae24c346124ce3a6a21944671821f042e08ac11686e1200e3f5436a91a70d9d338e67186db1cde291c9a88add0ca2196c32b86590efa1a943518a6b22020a549a290131da236a47ef8961214603648fb88d7172a39946658c7d1ed608141038fa9125e41d485d8f8f265e137c367532f9aae31dc27e85010da224dc87288eb25663e047c891b5265e371449591d72532460c61091f71cca3dac83a80d921461b6c7159007208637042cf8bff07b21b3a610c6df155a3f9c13f82810daa27a46ed89f3218628347ca92371f3a453461086d1052a36a406c90d71da242741649343020639549a7823523cd30866109043200e27fc9758a3524762944531915f123e2ff48dd8fb0984341d436d8dc11842168c2cf8dd517e22ffa8f3cd2923ce3e1c6884e2b9faa35bc71586d4a36b1b4437091b5213a3e1c9a18eb9020634a49a74ce3a6a219446388ce3043e085c11686e11faa1b548d386ce99c731c425e84c706fe12fc1be86db26a2194432d86570cb21df435286a3052a3b446d490a301b247dc7ea81e11ade1b547b581ff20ea38ac36f8ce3060a2f3c707845d17aa116c6408e77180a0f343674ce3852a3b4483a90a32202338c83a82951b52036476890a321ae42749a1933f17fa36d299fd33f0db60d448438ebb1f0e168c6ea91b518f14cfe36882c90206396411a8e5499c71b845fe8db49c5739d429585a30b4237541ea913f0bfd4d469a882170dbe087c370822d1ee2440414a86db1c561b2427183751de61b3c62f868307b20cec6148e1d1d62338c0de91f719fe3dec620924d267d338e36484e306ea3bcc10b86df07b233ac80d8f71043e1b8461286db19c63f947ff8c3f23b618d43188bf5096a3a548548c2b1b05338e36d85a5068e338c9bf4fff8dbe3ffc6b84db58db633ec9388c3e98531b2427183751de61b7c67482fb1eb20eac7f28c29221e16042be8d549853160c2bf8d54984b1b2427183751de61b7c36a86370a56170418391e526ae33147468ec524d634ec6b883af076235f42b0867b184a160c3788c291b8138ae9a882170dbe087c370822d0456401c7ea86d50d9e2d6e34191a69fab3f54680537389be1b3a9a8d35124064dcc36483750db60a549a291010dbe4d246d491f70d9e317c1ec90cd26ee4a2c368852316b64e0c370530d99c641d47b58f229e171b241ba84e317ee49aa9b9d35124061b3c26f93511faa07e49b98295268a440436f934907b21a0c7618bcf1ee63c2c36786df0d061b6c9868e2b0b4236d47b58da923ee3992785c6d11b5203648fb8b5b1a023c8c7859006a6a31b549a88cc7207a47dc81c53518d920dd480d86ce9eaf0dd44294bfd8d9e0f4c7638bfd1ead46561e9930c998f1b5466386d50dbe14ac36d82951ed24dcc9a291010d9e137c34183d927061b8484e8da926862f3c9a091f700c233ec73a8d6e998f1b241ba901b0d9d4dce3679373198e381c81c4cc78d92))) (q (q (ReplayFast.packedGroup 6 0x1b4468291f71b514dbe7b884fd08c24dba8a7c6e51c0e40e2905c6df0a52482a6e8d0131ba12e5e6cb8f9ca6f711e488351398c6a44e2929d09b24a54d0e7bd904a96b32d645ae93429e1707e467f9318a2cf312c66d8ed49fab401c7ea5343845a4d0a62cc4e518b131e663c86dca36b0ccc71e535189be0f647634c198dbe0f5430b8e209bef3e1c6fb4e8f82963a3a63ccc791ee230649a886e50efa1b6c34791e30d9d31e660c8c790d92138c9a886e5236a462c3be86a50d460a549a28ff7202636a406c86db22ce1a3c36f8fe70daa0c1c5fb909d1e1600e4104930d1b9634a49bd8b971d2e024463b914f1aae178c2f090f4a29f1b9436d868f23c61b3a9bdc20900723af260ccc790d92138c9a886e5236a462c3be86a50d460a543708c1926f640f41088fc901c2037406c8ff70daa337c18385c10db62fdc761909d1e1600e41049043229e193c5f685ef21c236ec19d851f25dd453e8f186ce98334d4437286df18f21df43648e3f0dc93c2e36486d50b820c1c7558e8d1e160e641cb8d7d9afa34e2699c19d1da9410e7b08693172e410a63ccc791ee24d44372877d1a661b6c34791e30d9d31f66658c7d255e332460c88f29a671b849a886e518f23dc41088d330daa07e49034d338dbe18dc69983d90d9d31e69a886e5236a462c3be8295268a3fdc80990d71b52258406c8cdf0db631e48b386df1fce1b544f4914f26a21b9463c911b052a404c68884df0d9d453e01c820900b6481c986914f02964ba45cb9198a29f235c6658fa92176219c65e8c7d125e3e3c66790b30dca1b6c3be9167155a1a3c7378a35148e2b7453586a50d462c143688935128641b495990f9229e137c367514fa29e214c8fd91d7253227cc8618a0d24763e545288d971f46298c8a6915f2252433c558914514be293451d92a31f3534462f185e123364d146ab930d07520e94688511ba6a21b9436d877d18f21a3c8f186cea29f1b6c183808517ee453c84e911a98f34d4437282951b52235c6658fa92176435c8da80d90db639bc66f8a35148e404c4b08ed11fee4d148c58add14d61df435286a3160a1b8455f8c7910ce00e4104805b240e42cc65e8b7303f207f463e86d513d224bc7c78ccf22c21954327934104fe359490b93510dca1a8c35291b523160a549a28ff71b52435c06c86db18f2082402d920722c2193c9a081f90daa337c80985ef1ece39ec2ee85db0b46375425e93849bab375426f86ce9bab355c6ea8ec718064d9a90bcaad242e016c10480390dc20a545f752178da224d44a1906d256643e490b9299243647ec42984e3010a025463b8d5711ae332c7d490bb197a31f44978f8f199e39bc53586d1126a250c83692b321f2485c94c921b23f6214c1c3830724f2357484e5385a15e3b0a9a0c1f90daa1b7c7b3852b0b46167c9a084dd238e4e14315934ca683168c36f852b2681458690381f900b62dcc14a8da90db63b448b081fd00b6082401c86e1052a09fc98f8bef97de052c94792e904b62e5c8ef531f8dca1b44349931f0d9d4d069a08dd498f331e40fc920698f34d4437282951b52435c8da80d919be3fdc8c586a50d462c1436a8c79210e195432793752506371402d8aad052a3b4413f86e117de0a046b289e90daa2afc6d488d719963ea485d86db148e404c4b0934514d62dcc6ed937326ee1b3a9b9c9371f1a333c9b98d570a0223ac9558853060e3b0c5fb8bed213a37048708c0706764bba941c2951b521b449bb86cea6eb4d443729087052a4d1436a86db1fee1b7c9ba85db25061b3a977d2ef1f6e329a6e2c2950db64d142ee85db25061b3a75cc44b1d954e1636a8e931e4a320467d83052709421e9a886e520260a549a28c790daa36a48da80d90db63fdc3be86a50d46421c9b98d5709fa14044758eb9200e2e5c7b091e30d9d3ae6372918b052a3b4437086d1018e3ae4556827f05022fbc49b8d6513d21b5455f8da911ae332c7d490bb21ae036452386db19be404c4b08ff714d62c145b98ddb1f1a333c9558853060e2fdc84e8dc50c9a438419d86ce9b8b478c36752ab93d21b5473788d719963ea451a901312c22b746648c7d1f0224bc9558dc520fe476436782090cee4c6a75cc6e10dca19cc11b8eb722fe4482843c6e50dbe34cc1ec86ce98f34d4437291b5052a3fdc9a2877d0d4a1a8c25f84bd0daa1b8414a86e523160e8c1cf91991f0e2e5c63c90871d724d0c063814b00a245fc5be8e4098f31b6c3688c790d2642746e051618daa1b9436f8d3307b21b3a8dad3510dca1df48da91611ee21b6c372868f23c61b3a8b0d1b50dc2088c8809161216946d681c86c92466138c14a93451fee46d47f386d523ca0c1c2e0833717ee383c7ac8bd3187e1494987820916e946d636f90390d924d44372877d1c7d3f1e33b8da09e6f471c79b50438da2052c974509d8b4637529a8d351213a08ac11682a5216942769a886510cb6196435286a3041200e48808295268a3fdc7688da901b247dc9ae9039245a351c84e90430d9231c436d84e321363f1c37086c9052a3fdc8da9143184a46148ed83d524a5309636486d5060e14ac5f08c249f8f1b7c7f386d5060e3d645f08bf71c1e2f4c61f8cfb1b0214947948fc716e94d469a8820900720a5436d8ce31ee2087c10b822b045a1b8436f8e9726ba36649008d4123ee) (ReplayFast.packedGroup 6 0x2dbe65b8b6f191133c6678811f21fd3d8631b86ca9a0f138478c8d0706060cd47f2505d8d96138c2078d4ea65b1b2c207918c96ff1b7c1ec86751fdd2dc67e786e4a09b11b48f4c6751d6d394e72991e8a5f74bec36e53218dca1a449904ecd87b219d476651b5a36a1b3a6f2c63b1bc9365637190a31dc53cd67ac8cf91e32349485e8f34a45748ac36e4df79bee372a8b7c5a90b5a1bc27fec4eb24d94d1e36e806725d5440e370910318794bce7ba92989ba329848a2500198f21b5a8b2d1650db543de1ec90f6a2bb13d42818c8097f72f8c5fd8c3e9d1f1b3414a80391d1d43be877915ca0db24a4872894520d9499e36784eb24cd4b166388d46a327170c8c94f759992322c47992af12563dd496286cea1ab1b2c207908c9f8b07d498c4ea188d63a82880c41f1b5148d65d9830324693dfe7bc8f7ea1f724dc87d5241a4822b3295cc051257145ae7b882171d6d47a68f48c38a6cb1b242e08dd69a4f0a3c69351cd8d920cdc7a44f378d96359c2078f37238e473279bc6cb081e359c79b50bd83fe42f2934c6cf066649a271dc8fb11fa1b2c74586cd1c764d92694cd29074a02427e6d0bf23d63f34368513f8da6456c83291ea9c232d7c5b08b631c21480e18290d896b72d6c36f4c7998f2480c37286cf227e3dc48b5856d0db544fe90186e50d9e31e489f9337223944fe90186e50d9e11b489f8c79052a440472e8fc522021b8490186e50d9e44fc63c829520364354367910124061b9463c900109be3742800c6e124061b3c63c86e5220211b48008e5d09be1b447f180391a45435601c90d525e64cdc8b8917f268e3ff402d86dc9f8b3f1436a4ffd8dc2305c04a80a119e2440e6fe81711dd5440637092030dca1b3c23684df227e31e4880829518e2440c364837506761b7401c82091ffa440c36483750dba082463892030d9e44fc63c829522de1b6a7fecf490daa0a0c7fe8d95209a2dc45bf8dfd1c7a3bd27a4c6c90b820c1c78d516f80721b8437286770ada45bc8b886d122fe031c0a58d9d268e3d24996510398e21b8436784df24061b9489f8c79052a440c36880c70db615b48b8905d1ec24d1c7a491211f0e05cc6d1829524061b943678c79227e404c9bc93389b4700e40a58cf1229236746d18dfd1ed634a40288c491a724cf467d936d1ba6103c83b5103a4061b94367867718f2440c8b786daa47f39ac91f4bed8daa17041838bed0a3e30225f6c37709c63fd487a8bed1d8530266048ebea207480c99b86e4a4071b7490191030d9e1184368814b007242b4364913f042e0a5410491a3246647dc81e51a3a0361b54141827d23ee4ba462390d105f6468c687d09b2459480e85686c906ea1b3c80d913f24061b52856d13f207a1b748fb903897172e2c781504da09a42b283bcc9520ee343a881d13f052a440c6d54d958072365496480949d0f081c1638e869b8f371c5cd8ebca20731e48814ea99f0e3af29b5cc7726d5440e36e91f7220640e43645103a3ee48cc6e7513f98f21b7c36784df07b21a0c89f86e5220611b48e48e3f0d923aa47b885db1fea1b7c367913f0dca11b471f86c926e200e463c82951976428c31b8ee10daa1b747908209231646cc82186da99771b7c367913f0dca11b426f91030d060f648e48c7919763f3c80992ef1e293aa6372846d0dbe1a0c1ec8cbb1d5218dc36a4ea98dca11b4754918b1e414bbe5de8ec2997732ec754513f80721b7c367868307b20a5489f8e09082e103c977846108d6434436885230296348c3708fed1ef637ba977d13f1c121b7c367868307b2137c14a8e3d06663fd429192ef1ee24d52977c295268a44fe36f8295227e08ac11692ef1ef6038485a52ef845a08ac7b886df0d9e1a0c1ec8def0a464bbc8688c4121694bbe36f86cf0d063dc41ec821f0dc2137c5f192eea16b1b7467f90b4a27f44fc9884ee5817e3b92988d3710d9e4c4423086d1029600e436f83d9052a1b741048f5d0d9e1184368814b217e1b7c34183d9052a14ac8d38eaf0dc2396436d8d9321da4d3c63d92bb170244527aec6d525ce1b2486690d11eb6311c97453118d9e137c36f8e3d06761b2414a86dd207247dc6d4513f8dbe0a549a453718dbe1b3c34183d909be31e49b891c9227e4c4420b84151fea437c7ae5311a27e1b3c9b88c79266e45ac7b886cf18f24dc426f846d262144fe36784df0dbe1a0c1ec937123920a5489f8e09082e10547bd904aa27f1b3c36f84df26e2440c19c83d918f20a5499c80dd1ef6404c7b88ceb227e38829b8d3710db94bbe5e78d70a6e31b9436f86cf0d060f6426f829526e20cec71e846b25de1b3c26f86df26e20cec71e90bf0d060f6489886d106ea317c37286db052a381c8a78ce91a0a0bec3709019185215f47b89382a5df4bbc7b8821f045608b467586e126de1b3c36f8683234e137c19d8e3d06ea31e489c86db22020a5493586df0d06469c7ea86d4a4d749ac85186311ef6488c74a80dd25c63a7a977c6cf09be1b7c19d8e3d07b20a549a2934925de0a5436f86e50d9e137c19d8e3d217e1a0c1ec91310da234148fb8da8a5df1b849c18523219a4342935c3750dbe1a0c1ec8def1832148c93582fb21a14dc6364937125ce1b529b7ce091fea3dec72653718d9e1b9436f868307b2137c63c82950a5618dc8d38def0dc23dc46db937126de)) (q (ReplayFast.packedGroup 6 0x437e86f91109cdb44ec9618e6d1c71322664486dea51f1a3c36d531f891a1b3a63ac2cd18e9452602c814322913fe67f08ed11ff2396c5e4534d9faa31c46ab4dff8d96422420784df211a30fc1828d211c1e44ac8518f029d8739f47614e4d8dbe1a0c7264e55847209fc02d8209042e1b6c72a86cd0472428c36a8ebd0db2082402d86cb042e2fbc6ff84df0d9d37fe6ff86cd0daa3a4c8028f3d0d9d395636980e501ce395467f82c1058a468409d81331d4937fe22583051c1d3cf686a8cc2a38f1b2c17f83050db23164366927308f213ec35286511d3a37c46dd8bd7213a3dd484b83831ac632828acc6df0cea174c7f88c3f0f024562618cc81096633ea924c4b319012f86364830717c1348e704840f1a45447e5668acf0c5a447c92486ca98671b2481a8e8c9d030a3c7404fb9a3161b92787cf0f0dc548f691e89ff1f714c660fc9318986b1b8c0738dbca2131b3401c829b22113c56369921309c23c5261bcc37186a30cc6188449238e3cf2765c68f20992f765ee8ecaa15742ac6ff4c198dbe18dc60c4d5d9fb2137c752521b98e243b472750e39772438a893c6cd0072449a8b8c6e50ada45c25f7c1c70ada3a9a601c1f9240d46de36b8209236d4e1636688e91d164d026ead06d25652dbe48f906c9c2f379470b4b9d8dba42f46b74e598da21b8410f8e58a40b48143715001888e400467a4c4d989a40da68dc6cb05f6436272cc6cd0dc2396468d8b9d16dd45be8b78a589a731b840b8825d1a713e567ca89ff141539ee48f906ca6131b8434c93091a21485e085810d01213e066648f80a4333c448029218a5ab1b7410492d49ad345fc6b44d85837a3612884c6cd018e4422683c6df0a4e18547604ded9bda341a774c6d312c63ba494c534191e64aba8b0d2b319ae3ba44b04ec19d821b7a951c6dd2456070c85a50cf9cb6413a7d1d18b245546968d286de9c9b1b7c2ea8e4ca187103c3654cc18da614046df5265a4ca1b4a65bc94312b146e61f291b897032e8c36784e121a20cbc1eb8eb0a69f4d3c3715249a3b249229a7cdf9202548567019214a51b33ec9468c3ea1db01cc36e4c938dc214cc6078c0d19252dbe36880c716de43b49a78b81196d48562709214a36f1b5c0b991b69ad331b40878d68a6cf4d9c3654f318dc2396c14a8f310d9a14cc7fd8cc0a3af1b8c1468da89a2330fc819834909553b2636583071d91446e7379062a12713f48494d039a061b92767c2931d9d4b5e19b92d69d9f0b1c63a4f978dae27fc5dd8f9698df08846374ec19d821d9c767516fa2de296a6aac3071aa948269048e6d191d485619a92149feb1b2c7fa92e38c6e0f648654e958a9e1534761529da27641fc94e8e3aa4470a0c14a827c9fab01cc36e53398d96105499c51739a1645ca9b3c3071d854b5e1d585a525ad346668c9366a2c7458c3714f0181763c028ead1d50d9a0a549a286caa4d71b2c26f90a0a09f413c6d4536f8cb619848c586dd245640e410486d30d924b14900806d00e237e49b782951b9e36a29b7c6dd0412462c81c86c9258a48ac32d86610d9a47d43674dfb9bf634da8d9c3d92365399e09a8130a2633d348984e8184223a025eec76f1d914df636680e100664df295eca3b257a4ab27a3cf4717ba399a9c1c6e301ba40f27ebc1bd1fad30a6033807b203540662b686daa29f1b2480d84eb06761d747a4533b8dc60a0c99d4c5f8d960c1c85051319ce2323c3688c49241230f2710c6cd08960c3479d4e0d97662ebc365908924c6383c36483051c194456366830f089633d2743c14505263a1a6c9c56d17a21b62789d03319f63c4c61f4b8997121b5a877c063005643ba924d07f249238ea976d2ed21fd3ba607e86cf123e3ba28d3cdcd189240da7aec6cf0cee0cec7a14cb7996e030461e531198ee13ec69853558c6e43da6f7c22d19fd44ce37082c9042644ca75acc790d9543de87b86dea2e71a3c8b987771d693dee85f8ea2a5df47a436f5043a35e49028d9c6cb1fea3b0a790c4fb1b7d3f8e23684e11fc53b863718cbb98f21b2a9b8c6e3044636a275ec1bd1f892e6e0a5803901e54b269068cf8a3f747ec365517fa2fe1b8434d86da9df33c248028ef8a3471b645d78bb519f615b478650ad86ea0cdc2e083ab060e138c1ca4c09842e087c37086cb16b61b3a62ecfa911ae332a7bacc710701427684e86ca9a9312246a44f7f9efe1b3a5c9cb930d99330e66186d8a24344843694cb999723dd2877cb5721dd2e3e37086d101863b645c78c5ca5e732e49795235976248d25fecbfd0d952fb65f686caa25f44bc3694dd39ba61b32766cecd0dbd3ff67fe86caa6fb4df43664b5996b21b8a772cee50d993aae75586d2a6074c0c36952d3a5a61b6293fd27f0db1336666c86d8a5774aec36c4d75976e35d27a0cf410da1366e6cd86e49a5331dc6944c598c7a3162754cf6b1d5144de89b86d2a27313c489c4fd38ade3f4a81bd03714b145ce8b986e4a5fb4bf436e507796c62d7c71d53338da611b427093329fe31b7c2e986751fe14db61418ed0971b455461f4c4d989a373265bccb716de2e32787d0e71b514cd699a86e499db33b47874d398dc23bac3918ee6a06f296c89e9036996732cc71d51998dae0a548cc53398d960f348654c17841200e460b4da3a04230fa890c14320ca34ba644c15f1de1) (ReplayFast.packedGroup 6 0x1b540d68e569a8b0c046a24e858d9a14042078e8497573f6426f8db0a6db0844146936ca173362485c91faa6cf1b2c31b936697532ea45d5847f225d332666492af247246ac7c051458da601cc0a38d2ea0b7416c8a25299923e1b3c8f892991ce224dc6664e139c0a19d47094fcb88c23f2a5c4d28323e5431e16182c7218d305e10486d70d9a305c5c45145a28a469c52f4ea991ae32f2852c1f5217a42926e0cf6b248d31f665e8c7d10cd477e36c86831e19449e3668147224d3b762718dbe9bc71b3420e8de2a3671b2c31b91b29c6b43d42718e34a6a34d443654e839d0642227cacc1921c9382e36b8e0b187147de36e933d23ee01b46a34dd589d6317a912cf81199946ce17f91b2a4cf1b3c19d868324cd491692286d8997b32f4957923923564c0264dcc9b11e648e49c288d9260147f68fe86d8a64b1b2c46b8e8b264947f6295868323fa489265fccbf1ba932366488c191f1e43946464f31851a3cc291dca2124754bd651092f4a46f288491b5183a3063e52940d183141943e687c8f949b8743e45064cd792ae335a94cc9572531317662e892ca0f3317449750bb98ba42ea7d4cfa9125930667d4892e99233ea485d51fba3f624aa664ccc91921322e6648c8a997b32f46484f7fa146396c7684f618c6e3d826a4c4871a912e2e0c28b8aa2e745cc372521da43a1b4a65cccb91efd444e88986d2a6974d2c3674e819d021b8a5c0cbab17014d569aa86dea09b41343724ead9d5a1b92855d0ab0d91438e5d890e29e4b0c142aa855319853d861ec8fe50a561a0c2ff510799de3682889c37922253d5e7ab8866a3671b2c26f91b2a00323cc7a692aea04b15e48124dd59f1e3752646d2b3191937566ea8c8c993732f46454c0398061b72904c6d1126a39c465b4f4d9e9a41dc8ec92089caf058472b4bdd97ba1b2a881cb6516ce2d8c8bf8699220534e637082111a713a6663c86ca99ab15b436d50fb9ef243ea8e7d1cf0d954ae610492b8a5074a0c36b5243978a490a5c5ccdb030e2e2a941d2830d921b741048c7124660a7c6a090bd24261b6c6c5875f06f20ddc37186cb0db21b3c8b4846d19aa30ec74c8c9aa5071b5c36e928318061b52941d2830dbe1b5c63892eb0db2400436d9107097a131c35286a325d61b6436f852b0ce61b742e982090d963d847928c192139400623686cea51f43645e28cf4a5071b5c3718c7125d61b6465d86cd1a2a4a0c23686cea5071b8c36b928318e24bac36c8cbb0d9a1b6c6c9837d06fe342c3b0928f2002396c14690790db6370c2d085a51cb63a143655079a0f2466c68b83a12501400636586e3042e1b5c94186dd18e24bac36c8cbb0d9a1b6c6c9837d06fe342c3b0928f222a40048cd8c451dba477c83d8dc11ed63aa47328cff16da36a268ac40f0d9540063b086db251e370c67d9001073a0e8468a52838dc61b5c63892830d9a32ec8d486d8a5071b8c9418c711a5a2ebc5da86d70db61b74975936f25ce481c36a90bd19861b3a696d2830dc61b5c36d8c710dba4bac9b792e7240e1b6436a90bd197634b436b86e318e24bac36e9207217a08249b7928317ae3c7c6f84d2d9a5a194c2f08d0b1b763fec5e18bbd17821b2c2d090551d7e31648448c2322ba33d2696cc71251e1b8c69690870dae4b9c97586d91976455c36d86dd240e42f436a820926de4a0c782911118e24a3c37190870dae4b9c10b92eb0db232ec36e86db240e42f436a936f25062e9c365840f18b21b3c26f90df1e56383479e91ed0d4a12fc66e8633090e30dc640511198e24a3c37190870dae1b7497586d91976481c85e92e726de4a0c7fd8c3b17862ef45e08ebf0d96108467a86cf097e4442782cf05174e14d4365840f19461b5c63892eb0db24dbc25f91110d9d328e6518ddf1b3a02147ba83831ac6328469084df0d9d328e20786d90db633d4800844b19f6407c6618ca5070e328a782c21718e24bac36c8cbb0dba481c85e92e70daa4dbc7fd8c3b17862ef45e08ebf1e0a33745e584bf22221b3a5e5cbcb1c36330c3674c37a49630da843c6cb1a3a1b3a8abc6cb25061b8c36d8c7122ae1b5c146821725ce1b547b492eb0dba481c9b78e0d0d9d455e37182170dae31c48ab8cbb16b2435c84286d8a2af1b8c8ab8e5b0dae085c66e9283210e1b6c99d86d5042e103c36b8c710dba4bac81c936f240e1b648e990bd1e1e44141c3905f0cee1b3a82fcdbb0b42417c84491c71c1d44166f8865120be49ca63fc0351b39383685e840f09be42347068cc2a2af103c27d83f108f24a0c36b86db251e31c48ab86e30dae31c465d91a90db1455e8ab8c7f0cb2194c32f8bc1220a2f5c36e92eb240e42f46f84d2d8da234b436d834909f60fc494186e3042e1b5c63886dd25d640e49b792e704121b6414f91d3054e1b5465d8e9326ea4b9c36a86dd04124bac7498bb91766330c36753758d964dd410b86d919760824365840f2112474479c8b991cb63e2c8388ed102de39549af5375881e42249ba8f511e724dec92a8637099612f41c391c71b594dd69ba86cea5071b8c10b86d70db631c480292eb20724dbc97386d9053e1b54295852519761b3436793758db219dc93f8dfea48f1b740fc8d409e3f3c7c92386d89ec31b746a081f91ec21b5287dd32921f5421e36e81c520721b5a8efcedd222a33ea95cc0392571))))) (q (q (q (ReplayFast.packedGroup 6 0x48943664edf955a1b7c36c8a35262e28ec7d08a4d229a4d7c8af8fad2422451c7d78d3594b2296c89e90710b6e34d46394ec5a5fe371292dd25b187d3d1e36986e51a0a48840e281c321cd41ae8358f46a39b3d148e652258d96235c7459224a55303949b8537b9f422ab436f8a4d26be4dec6d68a5914b644f4954537ba2be2ab47cf91471f4e4dea7a8caad0dbe1b6c5238e6f1f3a388c526914d22be451c7a84c55a58643ea725d2c3238e3132841d1291f5e37a455f514b9aca452a78cc6c92482410c2de8f18a6f72ab436f8ab126f6420c7258f8318aa31ca869cfa1146e476c6d68a3b1c464ab45af8c4c9ee7219c65c4ce39f3e451c8a68f50a3b7291c7d08a4d26be36b29b7cc8b26dd478e372869323c5439683c90e498eb081c63a4c259f0631ca8f5c6d301f247aa96cd2d90db932de8af9211194f3e7c8a3914d15623ebc5618ad7194d4d1e46b8cc8a287450c36a92e70dad450e8a193470dae3edc36986cb27062d6a9a3cfb70da64d1c36c5001926e3e548008cb6a57b296489e92bca34308148d051438dae450c6de86e0a2873edc36980dd0dc52dd68af93171c454c3e8d98c729f5b2ab47d64d198d9634643198c80a22f016c88b4e41879a473a955caad0dbe29349af915f255648445588faf228e41c452d8c730b5e34d68d990911a692df68d98d60994f41c46534e9991ae32f295ed2af13e63e84503914d1f5641c463991b31c962b54908915f1c463e3452d8a4d0b5e4af27d6cab1255540ee7ce8e23229a40ea653cca718e53466365909d07a634648e74f51956241647a890831f663eb27dbcfb71d321b5a653ce4b23653ede36e86d903ea481c36b4c079f0631ca955caad0dbe3d448418e4b236631cc62acc5526ef3ebc8948d6515794dce5588f509b8b388c6d6d14d22be3eac9088fb315aa3eb66398e4b1f05314e52f8c52a0b341647d6537ba0b22b1a894d1291f593d468948ac6a6bf294c5324fa194a23e827c6ca5114c932466488f8ca17742ec7c64f8f99223e3a72ad0bb1f1d3ece5828fb29f0b2c147c24f83960a3e0a838cb071f6543be5838f84a3672c1c7c14bfd97fa1b4a958d2b10da53c8679086d29d033a043714d859b0a1b9294eccbd2539328665086d899f333e43674f1f9e3e1b625d1cba32365488691086d297af2f5c3714ba997521b4a6afcd5f0dc146568ca86ce974b2e9436450c9a1921b8a9b6d36d0dc53f2e7e586d296a72d4c8775317a62e1b5a8fdccc923f53e2e83f92f2a6074c0c4294b99889e383a801c6d10d32400a9bacd971f3d4bd65b092aca2df373422a916ea38b4be451d4bfd8d4a141c78b5313a39e2f3c9894be3979e2f8c5fe8c3ea35f3dc46d4502d8d960c148165043a0860edc8d751d98506428c86586d49de3401477850b18dbe18dc20a841721613a061418e809b0f361c76052b18d4a4ac295bd1c7256d41fe83f91d9238948563648375176a4852897d12f25e9471e43e83bf10f5417e5ad86d8a20b3e04692519589be2ec45dc91949da748347694d29929a438c4a54bbb96ce2d945dd4b61975e2ec48dd4b5f96be2d845dd4e3b8db233ec6504ecb8dca174c76551c5a38a38ea96fc6d11ce224d46c4893f25be247c6664e4793d24be472392f4a007400c6948c60a3a70c449454f7d923e3df2750c345065a3a8273dcc191cf6458281dd15f160e40ea70dd2af1c452f2e16182b299430ccc2b790e09ac7467c7f78bfa9eeb147c87a51ab8d96235c83f91aa99471b9434791e29d333a643714d518dca174c6a88eca9e8f3d1c61f4cd399a64a629b3cdbb26cd48f691e8a3aa0071b4434c9002a42b2edc90a4c378c66383a66ec46d0dc9349649b8d24a21f1b7c3418523221d47b679e8e7126612f7e34b8bde9e7b362465450c1a41a43f295cce97257230e266bca3725fd2d765ae92faa1e71384351867121e53f1e36c856d1f8d305e60b86d69a1f1b749198d0e995324dc49f8ca919ad45be8b78dcca62f4c5c8604e0da3e23d3494c4cf9926e33e436852af93e64aba687cd0f1e394a766c4929d23f534966c48d24a1bf36246694bc5893a3cb28b7c45722dd2f1e5e38bc4a55f4a049574cf9923e40bc67c51739aa245ca654c91f199933e694c8f4d23e14d9e9b386caa47327cc8af928124714d9e1ec9366978b2f1467c4e7f9cfe2b74654511197622ed45dc91589c6b43b44b04ba5974a2e9c71a50b991d21b3464d8c6921713c1666a866c97132e243694b9f973e3bc28d7d1af1c860ef4920523ba602140443350c1a5fe430491d4f398c823ce2692c93f2531480e3658637231a42249018c3e9a731b841468d389dff39bc5248a4ca233070436e4efd9dfa446477f86c91a4a426c2708f1c9f8f3f1c36c5335a5064cd28abc4df0d9d421e904892120d9370e4f98dc29b7f480493c4fd59faa31c46df5223842e488a86ac6cb09be4352611c10721cd3afe85e8d40a42b48543645055a17a07cc6f84bbd93ea391a958c4ff25612f0e63b8ea49abf1a446af51418da611b48044eed8dc23bb43a08ee69eb73dc42e98f5b22821b8a6ddce090d953c7e2e092549dbb3b743694bd7851a3b428ddd1bb0daa39cc36b4bbb97761b5a91bd12f246d4dbe664938511b134b674591aba602333264dc8e9193548e65318a51255f48ec897c9ff140d445e10491169caf) (q (ReplayFast.packedGroup 6 0x31ec8834edf946a27fc4f486d513e64abc76f52bd9c864af2876d0ed0dad43a636586c909c21b6470f833b0b82318c33b8f4921d22f4c7204f418da20d242578f409c3f1b642e08fc69e3f1b6419d8f1e9a231a641f884fb1a2132be36c8cfb0b820cec80f8c3f038e32bc70f50479c0a387a876c6cf0daa1b24876833b0b82411c8c884e118c632a466a867708da1b2c183901b1bae4cd43708e090dc6084c14692131ed24ce49224ca98daa43b436791910d92411c2e0833b13d2214464586cb11ae406c8a78cc918e2219c36e8a6b183238241048f8f0db632a436586dd04121b24704901b18e213842e0833b1e92132426086e32706085c6c792c30d9a48048c08d9521aa472c92593391eea30fa654c961199e1b8c56e8c791b1e361490086cd11d228d48fe8a47239643547458fcb1f0238e46c4893721ca32a469292d120c5361616482131b0a33bc63186c909c2170419d8c7b1be2147c8688f4317f23ac49188d49060648d463890f51c6e31141048c7f1a05464636e86d3208e499496186e29c131b2c36f8b5b1baa4b8c3708e092211411e36486d521da1b3c368904719aa19dc23291910d96406c99a86e10db635dc5f68de52089464636886cf208e43b436486d50da61b6c6bb8f71232235dc7b88dd520261b328c8c6df1cf31b4436a86cf0d961b2480d8c7109d60cec7a486d319aa170436e82090dc64e0c6cc922b25861b348e58f0f1b7a34bc72d86e118ee0fc473c9190a08f411c36f86d10d921b5487685c10d9e0cec36e86e31b1e3244270846119761b3468a84fb25c23acc91981c725861b6c8e586cb060e352c70793391eea4222648c93510a2322c36786d11ce232444f48963199e1b4c36f86dd1b1e28d45358aad0d921b542e0833b0db6291c73786cb11ae13ac183914f1992219c60c908724de48ac96192b30d9a23a40e38d4b21f23a2c7c091cb1a7e365c94e83d31f3a4c1471c914d13e64abc9938e2325f2457c51d8a4d228e2b747d65047a1da1b3c36a92c520361b2a962c6dd0d9231c436d91fd04123662876d0ed0db937466f486dea1db1b640de90ed0dc61b640de86c90412374436792c50d921b543678dd51ba14b1636f8d8f08da4b12876d22b0da53a5e144827f1da137466e886e30db206f436786d50d921b3414a8e9721da3a5c37186cd052a374436c81bd0d9e1b54364904716b24b2c06e91f7202636f49028f7104561b846d3915b1a0e48545ce902122b14b2e36486cd208e0a5436992cb2666138490a846d20de3f8c6dd904f1fb62ff436f92051cb23dc414e90f32222341c7f88e0306063cd481050ed841249bc01c903509c2484c36d846d21da397478b91091ba64dac3708ddd261a3c9c796906f240a30bc36f90f31bd93cd679a85bd200a361a5e5c2b717953a5e37186cd052a374436c86cf0daa1b246c786df1d2e1b8c36c8d8f0dbe37440de8d050dc21b3414a86cf0daa1b248238b59182e037480992051ee208ac6d3915b242a2e748108fe51d8214846aa4c178d9a1b8c5ac86c90db2363c36f81bd052a1b3c36a86d309c24d9c6d4822b26b93a5e0a58e8f24de13849b38da904563a5c60b4d558d921b2c7fa832f1aa9411e6388375208d374637186d9037a374436a86cf18be373c36486d108ca0824962d22b258a47d26e7c6d108ca06f436486cd052a49bc27092130db6373c8128b9b226e413c83782a10d961b7c70983d921612e6e3668073028e305a6e8c6cf0db206f436486d124564b2a6eacdd50d95317e37186d91b1e1b7c0de86cf0daa1b2436592e309d6317c366829516b2413c115935ca0c743e44f992af25f2365c83152e3a5c61b2a8a5d14b155540ee5238fa09e3f1b6466a8f1ea57b27a436a92af257a40ea98ace6b14764c52938c6db1c0634ec93850ed8d9a43b40a180dd182d4c567de8a4d26be4c546e852539c0232dc9294ef38d920dd42718ef29d8b2ab436f8e4323763b125ccd17d1725338e5568ce30dbd348e01c86cb051e031c0a591091a462e645cd4d7f8d920c1c916909b1afe0e6c62b903d0dad315e06e8dbb1d55329e10b8f4a9a6b2af43708aad0dbe457c9088faf1a6a329a7d2cfa518ae3762740c6e3267a3a02831caad1f42453455e90629aab3554364512fa25e4bd48694c3384120e6c619506f8dc6373c81e50639476418a6e8d21115aa374483752ad8dc60a5406e8daa9dbf281c55e86e113fe1b5c55686df20763b7c5668acf255a09c49ab51f78dc60a5410b90149f0f1b741048d98a333196432e865b0d961b2436a83070dc21a4436b86d32506138c37186dd052a085c8cc820916b240f482790d71f0e47dc7b48cff17ee383c74e8b91206a3cd46878be117a634ec61f8dcb1b022f126d9cfa91f1d4d5e31493229afb34ec6be4cb7a5561b72831ca4d20c64bdc65b50cf9efe433c70793571b6642226afcd5f1875302e6078c0b18194d5e7bf84311c1d4aae03982091b3144be897911aa4bf2af4556912f1f4240ec8a69062a52b082474b8d98a2373e846d691db2236388a787c1c503863c3a961c0e501ce4a8a8bcc0ab22f13cc651d937a9abf14d46af4c15982a3cc27bac6c909c61b649698f7517c144ee5668acf22764b0c94a4c379ace30dc3784c0d8dc214cc606925ea0c72af43708a59227a39bc83192aaa47f38e491f522591d2) (ReplayFast.packedGroup 6 0x1a943519035148e3fdc7538be12156383c5e9916f1d89442674786cd221245f49be92b8a4131b740398d9898ab1b9434785d30ce615b46cd4d518d961b5436483071a7a354493586ce9aa334f436486d521da18dc36d8d510dc21b3c99cc6e5267215dc7654d518d9a1b7469e86d7236e315e63c86d90dba0a3c94a80d926e1442636686c91d1e44249be8c5719be30ca99cd33917463542637c6d3255234bc6378da89a7b34f43674d5f9a16357a83bc86720ee315269ec6d712c627a44288c8b1a7a4c9460c8f8f199e1b7436986cb1d16235c9048cb3256643e436d86c90daa3754556830709d62b745ed8f7114d63c7c87686e5270623a40398209244232dc7d1814321d6291c36c8a3519b2423419d8e6f0cee453c7a48d970a4a3e7493f886722f2422471c92f31db632c46e252098dae258c4f48851191634f49928c191f1e333c90492b321f243b437286d108ca1b6c3498f41126a1b2436a8dd5155a1b2c745830709d6235c3698add17b63dc45358f1f270623a47c08d89260a27cc9409237196e3e8c36c8a3519b239bc8a792af0a4a219c7cf908919621b8455e8a471c464dec6d68a3b1c863e6c8e3932699631b8c8eb828d21d632c269ec6d70d9a3c7c9c186d297b72f6c36b4cb390a2322c60c891f20d92f6e5ed86dd1e3e1b4c87686e50daa1b2436d8cb30d9613ac9c1922100e6082465b8fa321d6350c36c908d1f8e0cec33b8f4924c60eec1de92790c7a18cc69e8d191d5a30b4615924aa25f47fc51b89f3255e44ba659c6db0da643b437286d108ca478c65b86d8a2373e8442886c9223636b497c8e231eee296452d913d1c9632cc6684bdb8d9a3c7c36993830dad37169578abd1b893c7e36d86d70dbe1b5436491fd196e1b4a897ca07225d43b687686cf1e3e1b5486a8bdb21da1b2436786d50d9a444436b8ea78dc640f414a8dbb0d963da41e990caa2232f6c10b86e2a127118425683e921252f6e36a86df0d921b3c36d91fd0dba06f487683d71e3e2f6c36b86c90d9e1b7c36d86e30daa47f436e822b045a4a525edcbdb2222185c7538e051702467c2ea8ff497b71b5436786c90dbe1b845ed86d6a1db1b7436b8f1f21da363c36a86cf0dc63c4c36d8da3042e1b2427090472332387c0de82bb1fae2f2c84782c71e3a426c91650478dc643b46c78f1f0d9e3c4c36484e10da2411c0de9213213e1b3468a84fb2456355a823c6e31e3e1b648238cbb0d993c764288c8b0d921b543be9199155a31ac78e82171a2a138414a903d0d963fdc7f4830726b13c769b78c191f1e23a468a8abd0dc2291c2708e1f14d62b7435186570cb2196c35289e91e3a406c3654f1d946e3c7419a8c0f1c7248549278c3f1f0e4aac43383031c6a4d349858c692156333c27a89371f2a3cf46929043077a43e44f992af1b2e40ec8a68fab0d96235c61b92d11c324be448f93149e3b1b2478e83070d95303e68a86e10d461a9436484e10a66303c7978ced1f0e4d3427a8d4d183a1b2c18390aa98d71b8436a86c909c2466470f81bd18d6085c3668fe121163144938909b245949c610b86cd052a413c36a86c90d960c1c2708ff71c1e1df48cc903d1fd2387c32b865b0d4a2f8478e90ab065e2f4c84f8c3f24e234ec7af8533194a3ed42874e1f8d921b6470f833b0b822f328ccc6c906ee484c26390e8a13f0aec0de821727062d6494a909f2331363e36b86d50d9e3c4c3718d8f0db24d744288c8b21da3c7c3718f131b1e1b6465d936f18323e3c36a86cf23621b6c6c286e126ce345452386c90b820cec51a8da309c227a425f84cb06ea48cc8aa8a6b12c2219c0e3893721ca333c8e592b31c7243e485c8d97127e3c6c36486d906761b542e091cb1cde323c8f88add1dbd4d7680d86ca9e371b2418192431e362f4c67a53679e3e3c4c3718d8f0db21b3465d86d6a3631b8c7898d8f2362411c36b51b19e3e3c4c3718d8f0db21b3465d86d6a08f1b4436a86cf0db2455480d86caa2ab3c7c37186d91976345427d86cf08c21b2436a85c106761b6c2709233038e472c8aa8f1f0dc61b2491981c71e26085c68a84fb0d9e118436a86db09c20a348238ff724c5455637083f11a2245548d84da38d9e1b546d18f130d921b543678f1f09c21b349b3903d0dad368e6ea86c89e271b5c78986d50dbe1b246ea86cea42b48546d14f139e3e1b5436f86c90d9e1b6c8fe81bd0dc63c4c27086cd1d1e4d9c14a935d045636a2789c6d71e3e1b3c36884610dbe1b8c36484e10daa3c4c5ed86e10db61a641048cf30d9a356427d83f11b321b847b7806d00e236ec7fd8df90a6a46047e14cf38daa1b242709367052a2d646d4822b25292f6e6de8dbb25c53c4e36486cf0daa47f436d50478db20cec2e091cb208e40cc7898cfd17b633cc67750478db233ec2e0833b203e30fc8238bee9e3f1b7436b86d30dc63c7c07280e719fe48aa78fd2650dae1b6c3718f1f042e45143698cb71cf21b6278fc6d7228a1b2436986d50d9e1b7c65b8f1ea28b451436a86cb0d9e1b8c36986dd237e363c36c8c291aa64b0c36b51bf8dba451436986cf0daa1b2436f8dd525c61b348df934f0dad451637191450d961b746c786d9258a324436b51458dbe1b2436a86cf25c637546dd86cd228a1b72962c6cf0daa1b6480d92c50dad4d3e03c8077269d441e36c82130592))) (q (ReplayFast.packedGroup 6 0x1b2c8a7901b24be1b4c36d856d10a2322c46b8cc918323e3c4f48963199e247c83692b321f213ac19d8f49217e3d745f389290cee409c71f87291c1231c443385c1041245e476d907f15ba4ab44748f8119a627cc940923714d64d1451a9275255e471c7a890fb2389497e88986cf0dca1b5436886e324be43c436e82091fa9497e36e86c90daa1b3c37290ed217e1b4488986db23c63dc492f86cd0d263d0433b856d0da61b8c36584eb20360c1c19d85c1255633846f890890a3e32c437083f11a3a433c982834f2062357c5e08f3aa60b1b9487690bf0da2444c36786db23c63dc492f86cd0daa1b24365830709d61b4c3498f41067615b433b85c11baa4aac670908919621b8455e885111ae33246458c19210e258c95989e9229e219c4748f81253a4c1451a92af14d627cc9408f8f1f2643e491b8e8b15ba24d46308e39264e4be45238f30a4bf404c3694f9f955a39bc7cf914d0dc22144364925f1c462b345678d350c52189c91f5113a2261b8a9a2d2ab0db9444e88986d9268a0aec10b86d50d921b2c18386cf236e1b4c27090ed217e484c97186dd037a3a9c74d8f210da204046568209252a343c8be86570cb2196c81a86db02be0cd46078dfe9d4f1b7488986d9037a46dc9a286d325c61b2490982bb042e1b5436583070d9e43b485f86cd052a1b6c75390d716b240f48378fe126f23fa48ec8c772256383c3958103195a2e647ee8c5b02be32246358ba11df9383e36486cf0d9a46dc36990ed217e1b649099113268a1b7481e8fe90daa1b2c18384e1052a4de410b8f691c1e235c42888eb1f0241bc36d81bd14d62b749718aad12c227a46458cc918323e3c6678a370da2421c27e92b310ce43e41048d0f22fa4a746cb9035148e0cd455e93052156427c5e989ff25794b8e36786d50d92375497186cd1b7640f29a2c6df0dba444c36c86c90daa1b3c6ea86cd052a4b8c3658b59268a08ac94a51b7996e1b62889c6dd22261b2436791b70da613844b086db14d64ce455686df0dca28dc36c90ed217e27a436a88511916484c8f986a50d462b7478a89370d96235c992830720122f647458f95191a13d443392b321f2365c8be86e1157a3c645d488e91f0234944f992af2076476c6d68a3b1f364b447258a471c4545f68be8d79170e4a5278ac6d309c2484c79086caa22723ac42888d71f021b5436486cb060e444c8db896113d2322c366934718323e3c66782950d9e1b4c27086db14d64ce455686df0dca28dc36c90ed217e484c78a93790d4a1a8c6ab8add207a31dc5c380e119be2e4c3708abd041200e461992951a1e40d44338219148e0cd4855929d1d4e3da482192271cd2383c83f92b31dca43e448f89ff1cda365c65c912e97271b3481e80e121da2e1c66f8c770d92484c36a8307052a1b3c108917d17263a9c7b492b916f636646b78b9d1ed642947469021242a0e5c6be5113946e46dc4b089e910a2322c36688eb268e30647c78ccf210e4acc87c8d970d921b4c99c86df0d9e1b44889820910ce39c449a84e10db629ac55686e50db243b485f86d52426366495886cb11ae2dec56e903d20de0c1c7c08fe9267a1a8c94e84f322fa4c1452386e1157a27cc9578f19223546de95586d8a6734ce436486d50d9e37543665339a6721b4c95586d8a6731b2436a86cf0db61b2c31b93390dc21b2c37186dd236e315a876c6e30dae43b43728d3d0d9e1b7436a8e8f041235447eac4fb08da1b2427086cb21aa0c1c2078fd51b32351c6a186d9231619dc19d8c6318f24d948708ce11e9249145f483eb171935464288c8b0d9a23ac9a38c191f1e27a436e82090daa43b469e8d510d9e1b2427090f10db248244b08ccf0dbe3a3c8898867146e0a5436d86cb11ae0c1c7c0929d1cd24acc87c8d971f0e484c9bc903d00da01c406c933d1d12337c8be8a471d4e3da481a8abd1c1e42ac5e989ff1b9a47fc7ce8be09e2b4de478a511386ea1b9423684fd1fd240f2747cd3d0d9e43b436a8e8f21d31b2427090f10dca1b2c86a83072036103c9b28c711f0e43a436d50f18d9a31e43654e8f8db628dc4288c8b0dba082436c920912c23a3c9928c8d13d23e5495990f91b2e1b2c74588d70d9243b469e8d510dbe1b3c36a830721e21b845d488e91f023494957903b13e61b9468e8abd15ba2f64433840f126e11b42708aad14d6444c35286a31f0e484c7ea84f51e32476c6d68a3b25f24b447258a471c452ea637286cb081e11b427082951f0e01b40388fd51d1210cc7fb8e0ea2271b948898ba922e543c636486d521da1b9469e8d510d9e1b7410486d924123a3c56e8a3710a2322c4b09325191a27a47ca92b321f2365c3658bd910ce103c745830711ae24dc368846d09c21b7c535828d1aca08448be90f10db64ba44748f811a4a27cc9578d270d4a1a8c5eb8ff7050209fc7079263089a45bc5238e2322be338c5268a3b25f23e949684d279e2a1b22974c6cb0412052c01c92e91a4e348a747c6c90daa43b43728d3d0dba354436786d10db208249048a3710a2322c4b086cd11d64d1c64689e921ca4acc87c8d971d1e24dc36f86cb11ae3e048848abd1d8a1b743729295037635fa762c867253a24fc70689f3255e4a0481d8be18d921b2c1838add052a1b6c51b86d90dba0824372846d09c21b7c5359213252a41bc9bc81bb0432) (q (ReplayFast.packedGroup 6 0x1b2436586e30db2444c36b8e3d0db201cc37191130dae08249008b5d0d9a03f46f986df0506085c9618de09c7b1b4493386df0506085c9618de09be7050c03986cf0d921b2c27586d906761b6c8c58683231237cc1ec8e3d1be235d48448e1d18ca307c3218ec71a9e18d4924925a974b085c8b14df1828601cc36786c90d9613ac36c833b0db61b8c341918907b238f46f88d7521122e94632924d1d8e353c7a385ed2451380e36c86db0d92380c9648dd09a8b1b6c3648d4519f94c3e82c930e9a0b087c682828d1e1d374667d90e0a3f741c48fd8c72a27b3ddc89e50779f4e309690891291849494636c833b18e243d492c92509b2f365c5268e23229a451c6558c07a6e6301a7a6c6cf1e9a41da612cfa11f0a3092603ce3f180e2af46b28dd0a0ef219c48f86cf10a241dc3644c07a0b2301a71fd2b51f5e3ecc6398f831f424d8c8a59072980f3ecc7d08c069ae329349af915f18ce451c82c92b516f9378e36f91811b2a378c7f68d70a2cf48447d0514ba2962ab272acc7b1ca93c3683c8e5498f74d1c83c4b8f9d5241e295bd0df25313e2636c85a11f113d367a68f76a4531b64341922919f9302e369810700d634ba642cc85181630fa83bd0fb20ee4ada825cddb23e12e8e5de923ca4331b6467e8cfb24312d768c98e009cd312d43118efa9f17359455e907299df0e84677505b9c5a1d4464b4cef873a344a6cfc6831b3e33ba83ed2111f5e41c46b091b31f424d8c567907d20b641ca5becfa121de2df289ecbbd247a293296eca6b25ba4ad2819d033187e0f94255530f9f4243bc98751fba3663c8e8399362998b331410491931e453a666458e9918323e3c8fd8f93256643e45cb8d9714b2296c89e92af0b5e3e2a63ac299028a31d29b1cad726c53e1656a8f84a1df2b548774fa195aa4d8a940c9f5250141c656e90709f672b747d94e4595ba3912995d32b1f41365e6cb8fa09f3b4cac7ce51fba3f639a26c4cd891cd13be67b88ee29de338142f88ef09a1f343c3644d1188c234426afcd5f0dc143868708ef8a52b4a5436e50938d32424a955d2ab0db9329e65386e4a5534aa43715001a0021b425abcb5716b92e9e5d38ba2a317462c82592fd2225462e36b91130dc61b84146904b23161b64364933b0d96499c36f52518db21a0c928525ba4b61b628c5d18b0da61b8c82586e10dae4b0c6de524d8d960cec71e85231a3646f28c5c6db23161b5a5d2c6c90db20cec6f88ba52499462e36586d9231631e4371518ba2261b848c58fc90dbd462e36686c920ba1b2c20784e30d9e412c36c86cb0d920cec8c586e122261b8c82290fd2146483464a86d919f61b84825821f0d061b248fe833b0da20b248898b8f18f63c348c48f09200a459c61f518ba17e38f2825c6cf0dc2444c82586df1f921b5a825c6cb20961b94364918b0db211b471f5351a3fa1b6419d84e126a243646f28631241a30c477c518ba2261b848c58fc90dad462e8c591130dc21b6c8258e810dca11b436484e10d96103c36f86d70d960f6433a8f710d92385c8668fcf065e124a8c5d1130dc2462c7e486d6a317444c36d904b0dba07cc91686e508da1b24365918b0dbe41343498e3f1f4625844288c8b22261b8436d904b1d021b740f9922d037606fc9928c190dca11b436484e11dba219c46b86cb081e4cf44748f81253a39a49598e8b1a4a1b7c6ea89eb13e64a047c78f9121f248dc82e8aab146e4abc81d8e1123b940ee81d91130dc21b6c8258e810d96103c5238a6b15ba2afc36b8dad189a388a99ed1130dc64cf486490c11ca53a0636e86e303e648b40df81bb0dca462c366828f1d024cf49b886df1ca64bec7ad8b691ba641327d1d1130dc23e8c7e486d69f471b947d186d90d92412c365846d1c7e1b7a7d1ccb70dad3b7636483750a023b74365504b8dae1b84889904b26da1b7a825d04b0da21b9436986db0dc2444c36486e326da0a3436581431f46449c367867507b213ac6e68e3f22d20cec8e490bf2692387463782211b76439c717805119ce438c9294dcd8da632dc36c4c4d8d921b2c27583d91c5e37548898c4d1b9a06cc8c6926d1bca3b4a7f9c6d30dc60a3495486cd1fe6404c06e8037044244fa8a9d1bd22a5412e370911320964db436f504b8d92412c93386caa097412c36e51e98dca11948f4504b8db2444c0f98e010da5336636486cb09d619dc2b685c1211a368466c92629df33be478651278d9a031c89352b7a56e3dda66cd1130d92154466c4e838892113474153498d960f648279349219a412a889c6d710a2322c46b8cc918323e3c36486d522261b3c365901b18e2453c43384eb060e0cec2e090ed13d2497c77486e315ba1b745358c792426082436d8a4724661b344748a3523fa480473781c3054e3a2c86a8f81155a472c71b929d1c7239a47c9916121f2365c7ce914d1f5a31fc7ee4ee98dba1b6c4f4925f10a2235c66490ed1dd227cc6458c190da603f4843916125023e3c4b18ccf21f248dc36786d11ce2444c36486cb09d642fc9a586df126a247c36a901b18e2453c43382090dc62b7495686cd11d248947458f7725f2391c5358d4725860a9c5238dbd1f3d3eb67c08cc90da224d496f8e7113e64abc711915f1f5a451c5268a3b1efa3e6a92fc6d522261b3c92f90e90dc5497e36e91130dca1b2487686d50d9e) (ReplayFast.packedGroup 6 0x1b741048eb9196e1b2c3728d63266e019c36f906918061b5a834c6d51d2649745d3906924a9358e36b8cb70db1499681f8fc69d731b4436e8eb90dca499436e86d11d721b8c03386e501fa403c36b80e701ca33fc6538d050dc21b2c6b1905f1d721b9436e806725d5329e37286e31d0e03f40338ca7042e426415c8e9723421bba74bce970dc5358e75c86e50dba1b8c07380e519fe1b5c98c86d4a3f74c3c7d7914b23f52e965d286e29d731b6c4b186d10dba1b8c03388d71996478c47486cd0d963a2c9a08eb90dae358c5bf86d9240a44845ad8dab052634dc09a8b730512376c8f881331c4a35e455e93370cee28d47ec8e6f24fe405c556926512c6235c6659341191a4394959918314d6291c5cb89ff16ea41da80bc6cb0ba6405c85051218dae300c36a4b7fa5561b5a902c6dd0dc61b5c03386d11ac634dc48f8fd914d6258c8f188e911ae332c36686cb1d164d0487292b31d72323449b86e1157e0a346de8d7923ae481436f8aab1ee208841ec8b7f22424a648c18e7d0db228d49a1925d192a2f3c4f58de7191e4abc9ba8a471c7d39f636e86e3051a48140338d371fb2478c36686cb1af21b7c1ec8d3f1cfa475c7b890f7200a4aa40fa8d9925b2310477b93551a65405e1828f609ac71b4436e86e300ce1b2c07380e50dae2dcc96c86d91ac6405c5ad909101fa3a1c6048cff2132403c8458d6f1da207f48b65091a3c61b3436e86e300ce43ac07280e70dae4b6436c8d63202e19dc36d8d9324fe424436585d30c6e3f12848caad0d962d6c68e8e6f146a291c5b98a6b12c623a446b8ccb1d164d0487292b31d723234601920713d207f47e8891f21f22e5c8a6909113fe47fc63a86cb0d9a284c50a91bb0aca39a263ad2ff1c4631d436c867719f247c47c08d2910a63f1c19d84eb060e35cc9228373075a0e5263ad15f21024a84603509192c6478c47486d10dba1b8c46b8ccb0d9a1b2c745934121ca4acc64690f9172e453449b886722924c047069091199a4abc711915f180e41dc8a38abd149a31d4146821117463b447bb827f1bb539a682d86431cd1405e36b8c030da9358e36e86e300ce039407386d725b21b6433b86db1cde364c51a8a4716e6478c36690eb14d6258c47486d111ae332c3658e8b268243949598eb9191a1b8463a828d1ac649fc80b8c03240e050c4f481fd21f22e5c4ff911f0cee1b2c36e806723c61b3431b8dc91cea40fc19985a119f6480c9488d5d188e419288fc6df223e08448af8ed11c4609fc8259316a02f1b7467f90169ac71b5c60186d49f8b40fc7b052919f9e4a4266fccdf1f894d5636f86750dba019c36591e30d9a34dc6d48fd91ee24d546b18521237943ee48f90faa23f447c37053438dc60a3495483d90cee478c36690eb081a4d0c82784730666088485b8dfaa68743ac20893429f9f176c7e7511f957e447a984c6cd081e1b8423084fb1b664c225aac03516a934b636588d71a593f96366840f0a0244546b68fe52112443c8e98cf4a6131b3437083f126114a3e3668c3f21124a3a882d08110a644127a9c6cd08963d4a706c9370da223a436588d7252e4c047064eb9926e247c817503f8d960c14225903f1d7144f698092b69d733ae4365511f8dbe2ab46b2907697871b448f186cd2046389c5e1500da622403271fd14d1c46457c83b8e3f223e451c666913ca6132f249844f7b92c63dea710c6cd089638841869276a0672ee45da8bb10a1240ca948c6372522454a7e7c6371f9e4a4681882ff2521454e8a98c3a9d730c1475c4f7ba52e47c2686d1e30d9a435402c814301fa354c6ae8dbb211939a6366844707a60f9c734908d20b619046864db1a22a30fa6b5c6cd09f235aa806d00d1b61442e2568e27221544867c0885300b2448469b8035010e3bda643d1e30d9a1b4425783491e82321c7bd5297993623a436686cb11ae3a2c9809296a3c71b5c37186dd23c61b447db80dd00ce05046988fd90d96450c3728fcd20821b6433b82952706404c99b92050dbe3dc487b8b7f20a646d475b852317c640c47f99164a0ef453461251e3a0821b648a186e508ca1b6c8f18f7120261b5a7c6cf8d20ed3bfe97b8eff26bd410637180dd22861b947db90410dc20a3c36e80671f9a431433a8bd10da234dc8f586cb1fb2414c8428dab202a48147b88fef1d9a2fec5a986cb1ac640b25a9c6d516a61b5a5e8c6db17a21b5a862c6df27061b5a816d02d2189410637180dd22861b947db86dd00ce3f3482091190db61a3c36b86e301ba1b9414a9383235e4bba5e8c6dd00ce450c5e8938320261b7c7b891e98dca1a4c8f44d638dbe0f648508637060a358a8e0c3e70c2e111c8e05077995641da71ec6d7196e38f26d9c617237138f688986e30dae39cc36d86d91c7a1b942b686cf0cee39bc364833b146a2144645891f1b663ea48c586dd14d6380403990bd20aa3c248ba86cb11ae33846ba8e9101ba36ec2758cc90d9a23a466c8a4720da42247c089eb1f26493486f86df155a47b487c8b97229a27fc8ff92ff1c46457c9b68c07157a451c6128a4d159a2b3c6d2929f0c52471c8408d451ee545d637286db0dc6462c8898ce522ea328a71ec6c90db21b8c8898e3d01ba412436886d724461b7c93386caa09338f40a386e301ba1b6407e86d70d9631e48248c0b00de37e48094e3d8dba)))) (q (q (ReplayFast.packedGroup 6 0x3dec4b191ab09d64cc48c192af1eee214c5cb8e23174639ac7d38a4d1f7a32ac629930ea1bf36f45d290df1b2a2af436a89e9266243546868f9321f2258c6b1900d126a2e5c9578fd9123e388c76491ab1f4e214c7bb8e6b17463efc7de8cab18a647ea8cac6e30dae465407380e5254649e423286d70dba4b3410491e923c61b348dc86db209e1b8c03390eb01ce039466f86d90cee328c7138601225a38b463b84fb1bbe3a9490b9002a32b49e423291e9209e1b6c34c91e30d9a0fc436e8067232a4aac36b51958db219dc8ca910aa59b478c36691e924f2413c6d986df0db60fc436e86e30dae019c28492cd212640cc1a886e51af6085c743900f1d2e3d3c65381c50386439c8068b7320ad47a636b86dd041247a437286db00ce3af436c920124f2413c34c91e30d9a1b2c5aa92c31b722e9436a8e931b562dbc23084fb081e3d045e4928696df1b6c36e86d723d21b9475e86d91cde28d45238b5525862e944f491e30d96235c665938511d241e45b78f0d1f2649e473886cd209e36ac96688671a0a4cc487c8b97260224d46de8abd1d161a644b18d63190e247c95791bb199a388c7bb8ba3149a32ac63391fb18a63ef44ff8fba9b571b6c8f486e516aa1b8c36e86d7042e4b0c6d582931d2e019c07e92db1e9e2dcc82b52c38dae47a437292c30dc54546033915103fa1b9410b8209028603f47438f4f23f2044486d4b558d961b7437186d71d7a1b6493c904f0d32478c36683f100ce1b7c5ad83d90daa4c645aa8f0b1bde039408291d7230236545d593091f8639346a98d2f0a66321c9348c7720624a3a8f4c6d70dba082436d86e300ce49e48f186cd209e0fc43658d1d23d23f947108db91942085c75e8ba50daa35ac20784111aa6357c6ad8d1f18ee4c4475191ad25a9328637186d70db647a436e8e211b560a4c8f186cb11ae332c9c288e920f22dbc7f28abd1e1a1b34745820900ce364c93c8465209e1a6452383f1194219dc7378ca3212a45ac2f08ef919ca2ab414086d513d23e4c5358b73196e380451a8d6b081e40c44b1834f256645dc87c8d31172e247c0998089229a38944298c251f02386c8af4ca18dae4aac36c4e1ba56e386a710c6db23d23f9436b86dd04121b8c0338d9324f21194827869921d6039c0728cdf0db219dc8b58d6b0daa300c36b4d6b8db219dc8f186cd209e1b2c68e927907e21b7437180671d263f1c81f863d0c663dfc6b58e211792357c2858c81194147a636586dd00ce1b5c6c99279209e1b7c2e991e91d7a1b645ad8c030da9413e37186d70dc2413c52386db23c61b3499b90610dba1b8c36b86e1051a4aa455f927900ce23a42328d930d2640cc43390b319362e3c98e8fc91b5608446b286cb11ae1b544f490eb01ce3da48dc83d32602432c86a8cdf04c2362442989631ac61b6451a92b31d324abc737867721f62e8c5268eb71a1a2f0c61182a31cc13ade75b8f8d0bd62ab298ed2790d261b7403386d71b26119437086df0cea4c7436f86d70dba478c366933704121b8c0338d930dc20a3495480e70d96337c36c8c030daa3a4c92e901d06663f3a98ecdbd263a475a827c6e5258636f287dc963216643ea819c69308ca0d4481953378dc61b5c37093370db61b8c36b86e11fca413c9618dbca09f1b6c36e86e300ce1b5c6c982090dc20a34954927923c61b3436f867523d23dc47fb91d7209e039c66f8eb9207e4c6a75cc6d718061b5299bc6e5258636f27f2c6d70dba0824371828d2552019c8f186cd1f9236ac10886d521d6039c7b4903f19be3a4c7e3530fa6e64c3a8fdd2b523f5437e48f90de9a0b23a446b930119961b343658e8b2682247c86f4d6391d2235c980896319961b343658e8b2682247c95b5279a4f21b446b180fd0dba1b8c03386cb1a0a1b5c7438fe50db24cdc36a8b5b042e3d3c74b81431d7207140e190e71ca22dcc82b4eb9a0721b5a99bc6dd1ac6019c99b86dd03f23f9436c86d11ac61b8c36b8e871d721b2c26f91e30d9a103c93c80fd00ce1b7c5ad83d90d0637048a4814326322d540e281c31e1637e48738deb1b2a3c3c73381331d86469414490051daa06b49178cdb218e33c405e8ed89b831b7436d81f90d96019c8f18bb91b823f4a5dcc6df0d96137c366840f176a2ee27e9c6db1fa61b342078501222a1b7c34183d919f635bc70381c5038641ec68990e7068e30fc675920b0c06378a7f2c6dd1ac6019c9754bb997724cb482d8fe51ee23dfa682d1e30d9a3ae4365840f1ac61b7437180670dae341497386d69a0b1b5486a8d050db2302436d82091d263f1c81f92c31b29341636e806725d549e63688d630dc21b8c10f80fd1d721b7403391e30d9a1b2c20784df24f21b5c1468d05186a411478792a92146325468086d5207e1b6c5ce8fc69a031b740338d00a66f1b8c5d280e701ca340293ccd630dba019c9754d639ac61b7436b8eb90dca11b4368806723c61b34365840f041249e499b911d180632dc70084c309961b547e890d50db6328c6da8fc7089633d46ef830d201640ac68552798dae1b7410480671b321b626dac6e50cee1b342078501222a11b47e9868f1946342c1888cf5088e33ec83d8db51ed60ce493c4d638dc61b5c370828d0dba1b9475c806723c61b34365840f196e08246b18fc904221b6c36a8f6921aa3a4c9324d638dae) (q (ReplayFast.packedGroup 6 0x457c7e0865123463264802912b196a0a7c32d8f091dad3f06889933b14d63f048a38a471499320e369840f0d921b6419d84eb22e21b6c64192d70902380a6ead1710d964aac36c8ecb0d9a38f43698c850dba082487e9045157a214464588d7199230644748f811d1636247c7896125663e4436d8baf23162ed45db8d111a4a460c49b86c91c72169419d8e6f146a29ac2758de907b2375434189eb1b7e4abc63893751c06219c9688ba31dfe457c64c8c6725b9326636d86d90b4a1b2419d91710cb6197464c90e117ce4b22701cbb7175e2ed436c86dd1c06071c66250fd881e1b6436484eb0db61b8c8c5911321460a0c87e86df05f60f646b68ce91c9a49447508c3a990b4aac36c8ecb0d9a1b2c71e86d3081e1b2419d86dd09d6462c64286d1261613ec638820924b2490c36492ab0db2444c37191710dba3b2c366918b0db632141048e3d0da61b2c20784eb0da24c2c6389259240213ec34c83f11b22356419d8c951a2233ec36f8f891e22305499d4c85a5561b6476586cd0d9638f4369840f0d920cec36e84eb231608246428c71097e496492186c925561b647658e3d0da632141ba886722e21b7488986e3148e28d41048c7124b248048c59283097e1b348399045157a214464588d7199230644748f810d963a2c6c48f8f12c24acc7c8840f06761b6c7378a6b1ce6369464a86df042e45ec64b8c3f195e33ec67e8c4f13d63c4470290f9200a2e5c8e1919d25e641f2921c44b248633d2642d2ab0db228d47658e3d22e21b343699073208a2af44288c8b11ae332460c88e91f021b2c7458d891f1e25849598f91081e1b2419d86db1cde29ac275918b23ca4c2c4f589371a4a43e49579375190a1b6c95586d91cde3b2c71e896110a2322c46b8cc9183223a47c086cb0d9a3a2c6c492b31f1e3e44364833b09d647944f590f9146a1b4c207930b1a4a4abc9ba86dd041245c48399045157a29ac8c58ef317b2369473f92ab0db23b2c36686cb1c7a1b4c20791710dc61b6c8c5905b1772085c8bd4e7f993a2ab48a68a471cfd32164338c850896471c180905d24c62f1c5e692d11eb22ab46138cf50b762e8c1dd914d0a06490477f8a4723dd321636d92ab0db239bc7658e3d12c2214464588d7199230644748f810d961b347458d8925663e3c7c886c9067613ac8f289eb21f228d4369840f2616349495793750dba08248b886e320e6411455e8a6b2316369464a86df155a085c8a6917b1f563ff434786510cb2196c32e91410d4632146088ef5200a429c67d915d07ce0f4c30e8c011df547be7d591ee9ffb29ac8388c7323663e84908915f148e388a64ad2ab0db23b2c3668e3d0da641cc365840f0d920cec27586db231635b43418c9d192a111c8e08ffd184e18c468d920d19d243849a8915d0c86325a64ec6d90d061b748b886db0d9230fc67d91890a52071c64e50738d96103c36c86c909d61b6c371918b2226428c14190fd192a498c36f82fb187e35b43418ce923114b7696e8fab20e53b2e7708e3d0da54aae88992fd22e345c471e86d2a2e3462c36d911322e24aac36f8ecb0dba44640f9922ca55745c495591711fce1b7410491710dca11b436484e122261b8c36d918b0d9a2d5c8c292952232086c76591d519062ab442888e918f64dbc36686dd041229ac4b091712226058c37182830dca11b436484e1148e462c7398c8b16ae484c8c29295043647548b186cb11ae4c2c5c28e8b20023e043688937191a4c0c78192b32306247c0e981cd199a28dc52c8f4d172e4a048a692ff1c46457c6039147149a27fc9524fe7a2261b8c7f38b5704364a528b8c6e508da1b242708a4723161b6c34791130dc61b648b88c5519464d8c35286a30dbe2ab47b885e30bc229ac7708fc910ce475487a86cd1c7a2af49858e3d12c221449b788e921ca4acc6458c8d126e1b3436d86d91cde28d4372918b0d921b2c46b8cd926063a2c4f59183255e2e5c711914d22be301c90891471f5e29347d98ba318e64b447c1887d20863e829b1d18b0db61b9434786e30d921b642b6867726c613842368d9b1ee23b848ea86cd1c7a320a9b1ce3d0da53916365830524d547be8af92111f4229348f78e44a6071b2c46b8ccb270a1b34369840f1d1623a44b08e0d1a4a219c9818f809f173e847c593629d9f053c7675107851a085c8838d719ed240fa83ec9ff20b14c5e4ff93169a5b23a469686cca5ef1b5460186d6a0b34abc8408e23253e457c52690589cff388c73f5059a28e416291ed23d25ee457c633907d229635c282ccc67256a41648394e7fa2be3eac9089073a0e241ca722ce451cfe31ca6b0d0051e5541ce7d091b318e53f069b9937720e231cc8d98fa126c62b347e09072a0fb388c8af921120fa3ebc5269071253e35845af8b61236647747d0507da0fa4844566908316f94a969528ba325124a7a8f1d1e30d9a47a48308a470db6413c36e86e30dae49e4738806711d21b2c46b844707a636cc66586df155a4e1483c8f0d259a219c85993011b12465437282171d7a1b6451a8e6f21be1b6c36e86e30dae1b2c96691950dca3af436c8e6f146a478c36691e924f2413c6d986df042e3a5c47488d719964e1483c906110ce4c046c490b31e1a2ab45da8bb11b4a291c73890eb01ce039467f8f0b22a21b544f489351b22247c8468f93252e) (ReplayFast.packedGroup 6 0x4c8c8d392a0973f1b7c12e8b9ea2cf2af48b350ef9f56459e8b39070a607478c7db93029f073e0c8778f84a0e33e0c8388fb29bff37fc97b4f619ec24bda792cf2525ed330e66192f69b43368497b5011a0221b8a6c5d2011b161b926cfcd9f257d416e82d86cc9c7738ec97b4fc79f8e4bda90ed1e32439391672292f6a2474bdc89186e49d7b3af4889503fa07e4bda706cfb71c1949ae93592f6a617478c985527fa4fe4bda95dd2bb25ed40268f19008a1ab435497b4ba7974e4bda5adcb5b25ed381e7038fb89ad335a47754c7380b645c43674f839f0631ca68cc1c71f71478e8f1917098bb247c62e52f7a5ee45c27c1cf831a3246ca98cd3190dad48ee91d86e498b3316437250599a324162838cd1920e143be68c90ee9f8f3f1c3724cad9a3232b263ecc7d0dc9406680c86e49e9f34647a74f4b9a323d2a7aacd191ea9347668e86e4a21b17843724eab8ba61b9294dd29b0db548ee369923b1d55344e36d83471a25346668c86e2a537291c737929a9a3334647db86ce9a33346491986d29a3348cc36d8d190da21b3427d8479221a1b7c10b92e1227a4a0c37091430ca2196c36e86cb081e1b5c1468fc91fee1b543679023207e3b9c6d090bd240d450e3658d190da24b848a186cea5071b3468c86d109f64a0c36591410d9d443636586dd2226443436c81bd20721b5a886d10d24661b4a886d10d0dc248cc10f918b0d9a103c68c86d109f611e43398cd5175a1b5c70b91350cb2176c727921b24e64bac97386dd0db61b541048e93252649547189089215e4c7c5ee5135a21a1b8410f86d71c2e1b3468c86d108f248cc89a918b081e19cc66a913d1e0a1a9436e86db1e4212f499692e7240e1b5484e8f669e43346436886cd09f648cc8a086cea21b1b342078d190da213ec23c867319aa0fc42e9910d25061a9435186dd222648cc79084dd0dae1b6c7418f67240d34663658d191b26358466a86dd222636dc37085d324661b4c36b8c790db61b34347840f25ce481c36a90bd19264a4c9b492029a33346436b4d618db21b5c68cc6dd1d7a444a62ccc7d11d21b344b086d3197a4adc43385011d55364e36d86df042e4b846db86e124661b4c94186cf1f6e4bdc23686cd0dba016c36b90391a2a3af41048d93053e1b64749867724fe1b2c86a84df201231646d08d210a0613d45d98d191ac237fa6dbcdb70db9393e369847909f6393a6dbd1130dae36dc65d86ca9b6f3af436c4cbba4661b4c36b8c790d9a32ec36f8db70ce6335488986db1d7a300c90386d5217a38c494986d524661b4c8ab920299771b5c91986d322263af436c8cbb0d9a430c36d90391806481c15386d5217a1b3c86a91069c631b642d08e309d071b342d08e831e72320271ec6cf23c638f260dcc1b18263aba955ce8b0d99344e36d859f0b9a344a919d2e123c61b3a7e5d0ad10a53b9e36e81bd207135a66b48ee69f6f3edc8b8513d8d261b6a65eccbd0d9a23a4745913ca26b1b4c35184e522693aae7c0930110a63aac4335143a3c6450c7e586cca5c345c43674fb7a3c63edc36951138d9e45c636b91711c7a1b4a8b8d1710dba1b24371911325c248cc0e192ab23fa1b7c10b8d0f1a2a4bf436c8e3d258e0824638920124b23504141833b09c21b6c3658fcb0da23ad45da8baf189635d496992191c0a40145c59163170a42d401a8b6b1b3a47347314eb5a3fa2ab453591712556343c37186df148e4bf451a86db0db239bc42886dd22263ad49b78c8b1c7a25843658fcb191a3a2c4748c7b11ae3e046c48f3d1a4a460c5cb914d126e1b443648d15258e08249708c711a8207dc900925910ce462c2708b89239627ac99d51cb8dc61b7c10b86c90db20cec27086db222643540c591cb203e37fc931855125814cee37186dd22263f2455e933b051208247678a6b10a24abc711915f1f8248445d1937725a23ff49728acca5c31b8c8b891fd0dbe444c7e48abd25fa1b6475a8e3d12c221449b788e92556343c36484e11a2a4b8487292b31916323449b92c710ce462c5c48a47155a0cec36d8e6f146a29ac36588d71c1a4794745918313d62e5c957914d1c46457c9088fc126ee2e8c7fe913b25a147f636d86c925fa47f44f588510db245c436e8ee111d2395471e8961199e322c9b784e11a1e4aac8c58d6d24a23a6c2308f95256643e482e8bb7176a38e449b93811cde28d453586cb11ae103c7458f811cbe349443392af04124b449ba90fd177a411455e8a472479494691981c70412494282ec6c909c2343c97e86d922e21b7471e92ab0d06462c6b6833b0db61b2c82e840f227233a41048e9f23123274281908926a2470297ed17125fa444a687c6cd22e2444c77092fd0db133a636e86db0d92071c67482fb1a1d4aae36486cb09d645c488986e30db6462c36e92ab0db20cec76586cd1c7a1b4c6428bb5175e312c5db85a51a221b4410490fd1baa1b7c10b8ba5199231c491983751a82480492c8dbf03864b4c90c8e05200a2e145c590b5006a2dac6ce8e631e8a3d22664d11322e21b8c6ea86df26762ab436592ab0db23b2c3668e3d0da6321436e820921fa214464588d7199230644748f811d1636247c7896125663e4436d8baf23162ed45db8d111a4a460c49b86c91c72169419d8e6f146a29ac27591e513d64abc9ba914d1906219c9688ba31dfe))) (q (q (ReplayFast.packedGroup 6 0x495c6de8abd1dc648e4365829511d248cc369837510a631ec72a936f06fe1b342808a6b18e2396c36d86d91cde28d452389611d16103c5ad828313d2235c6678f811b124acc8c19347255e388c8af905b033627fc509929ea0b71b6436d905b1ea633ec97b8d8b1d7e330c677851f1a2e487293ec867222e49f4104903925ce481c64d8b8f0d9e247c4f481fd20da32fc9599183268e319a92bd2331b520a544b0891f24ae247c6ca8da9052a23a4366923312c21b4c1ba885326de1b2c46b8e8b1f95495e43386cb11ae32f27e5cf81256d36566d482950d9a4a348898d9510ce445c64d927d1f964a34935923312c21b4c367891f24ae47c4817893709f6118480486ca9f97247c6d482951b2a219c5c78c9b0412444c02d928d222e1b3414982891b7a3b8c36d92390db239bc51a8a4724d648cc4b086d320da32fc9599183172e1b3c7e58a6b2072481c5b989e903fa319a93ec2092226016c9468101207249f49034c67a55e388c8af8c671bd23d3c84590ff243e367461e80351e0233fa6cac6cf1b520a5436692330da614046ca86db2472444c68a86cb207e402469fc4690d96137c86a92f70db2016c1048ebf1b16368466184830a3e34fc17f928aa4733af436b528da51a1b347db86cea51b4a343674fc98dc21b7c5568fc9229a27a491c8d64a51b1b5c36d86d1251a1a64370821f24661b4c146910122fe480451a8c4f1cde38f44748a4709f624d44b091131ce211846c88a6b21763d047328d1918e62d949238ebf13d2333c36588d7207e3a2c8048ccb1f0236849c28d9f0d0639ec96f8aad21f24abc9a38f569e83082436b528da402313c36b92330da61b3c946821f051a440436d8f6904121b4423084fb0d9640246388d9125ee362c75f8f40a51b48cc36786d30db6364436892f72402313c71e86d709f6444c37083f10412399402d8d191d7e4a343658f41228e428c368846125ee3dfc7fc928520d53d063688461207e3d049434b65851a087c7b452019d7a1b5a627c6d71d7a1b6271ecfb70d9d49ae36d86d724d61b7c10b8e3d0d9a313c91986d31a2a480470282bb0d9e1b2c86a8b650a023cfc6d88d3896cb48cc4b0926b0dbe480448f8c5d05761b6471e88e90da62d948898e571d5241b49598cbf0d9e1b3486a88d70d9628d47028a47042e34545b192a7155a29ac5b3903710ce016c6019039041232f44f48d191d7e460c95793471b42388c8a6903f22be3da4894828d22cd3cfe367911324fe346481c4d9d9b3a3cfc04c4d398dc234e4146817104ba1b442308d68a40349ac36f82171c7a1b3491986d31a2a444c62786cb2402306481c82091a3207140e191030d96480460c926b0dbe38f436692330da634546278d391e1a13ec84b8cf5089634443674f0da46638f436686d31e1a43543674f0da4d62ab45359113148e2d8c5b390371d7a28d491989611c7a1b2c46b8ccb270a3c3460189e9199e439495990f9172e45349008c1917764dcc93586df1a723af451a9113180627a436592011cae38f446b8ccb270a1b347458a4724661b4c68a88e914d6313c5b3896126464c0466593850d9a3a2c47489610da6140467a908913fe42b4882530190ce4c0469289ff21014dce9b9915f1c464bfc4ff91fea6e749ac9b951038da213ec88192330da61b3436884fb189e33d4844844b1769440e370828d02e209748818eed18da474484485a5069237dc7058b83173d480675e86d898331b2c6ef8c191c7a1b3491986d30a02377c68a9113189e016c10483a72402371c72d828d0dc2416c88a4c1993fe38f447486cb11ae332c9c28f0d18321b347459113148e2d8c5b2926b0dbe4a9c5568a6b16ce40dc5dd923312c2219c60182091d7a4c044f48dc7146a3624667828d25663e5c55e91ff172e4bfc8a68e231f56457c9088fa11f0549ae93586ce976b2ed4368526ba4d606f491993191c7a346436a86cd189e1b4c95d92038d96103c36584df240549ae36b903922254a3620786caa6334c643675115a22a4a3298cce3d0d9a48cc36993191a3206f49355319a632444a935c6cb24d643547924e3d9f6e1b3a72bc6d50506395a63cc6e318f223a47458e3d11ae31f478689612476332c60c8d8925663e4420792e121661b3c48f8cdd257e137c86a92ab0dba29ac60190392306016c10489e91c0e481c5b98ebf1b32370c7f581fd146a4c5c75591bb26ea2ab48a68ccd237627a43718a6b18f238f420792ab1a3a137c95f88e912c23a2c9859321221a43d48cd885310ce3de49948ba31dfe457c9b9918f13fe3eea666c6d1126e333436d8a471a1239bc7e3916b1b2e40fc8088ba31fee3ddc1498dda9d571b2c7558e451ec14a6e94d9373955a1b7c9b993771f1641c29bad37523c24caa955d2ab18b13f2e97386d6a68f4abc9ba4f9d8db6291c7ce4ea991ae332c3658ea9268e4d044338fcb20fd2ed65da8d110d9d37a655e86e10dbe2aac6f490eea43b3edc36691e30da614048cd921ca2471b6495f91e30da6337436584df1f6e1b3420792f70dbe448c5d3852b203218dc1ec8b710666477c24d8c1b17d64c4a8a3c21f042e2d6c370529fa1024a7c52691471eda4ad482c8faf22963c8c8384f9d9f3a4cac7378cd69eaf388c8a6915f1acb2ab436f86e1157e3594877523b8d96235c207923a9f033e047ab9300a647) (ReplayFast.packedGroup 5 0x481a6d0cda10d061b7c899927b19823e0495b9183172e3f2275ecebd175e38147db86cd25ee36f4370828d043e1b6c91c8dbb225635c46d04baf9f6e1b3491990d50da544ae88986d92326481a6dec6db24661b4c8898dbd0d9a44ac68c81bd0db22ebc70286cf21aa330c919896111ae332c6de88e90d9a1b2c745934120f238c436f8baf123e41b495986d30d9e4354702912b037a346436d927f237632fc10b86d91cde28d45358a47247236ec94691131766312481f8b651ed23dfc55e901105263a14433805b25ce082465e8b7313d2370c8c18f991f3a487c4ff92a720b1330e6d09193240d2ebe89581bd0db234643658dbd0d9a1b6c91c8dbb251a48cc36991130d9e4bdc86a84df175e330c89581bd0db2444c8c99206998736846618e330eae1a0433e85250a3e445c80f85011a2644542e78d67239e33d41e691d29c6738c436f8baf1c6636f436692330da61b3c86a92f7042e2ab436d912b037a1b647378a351a3223a446b8ccb0d963a2c9a090791a9a29ac5238961222636846618757200a1494778901f243232d46888c4b214627a48008c8d1bfa4acc55e90f9172e45347d590711f4248448af8e23255e38349818d3f10cd2ebe91986d30d961b3c26f92f71c621b7c10b912b037a1b6468c8d4d1b7a1b3436d92391b76444c5d78bb3207e112c6908dff214618cc31e8f691efe4014777901105263a1402d9207041242f40fe8f2b25da45746ce8ddf19ed38c689581bd0db234646de86cd2226481c97386d51c621a0c3674e318db214ac85e86db24661b4c7188be524061b3a895d039222535366a6923312c2247c62e88d7199636f447486cd0d963a2c9a0906d256632fc91c8dbb22561b3c97b86d309be473c224844d1a4243548d492bb155a1b6c9468cad0db239bc51a8b8514d6291c93591131a32070c80391870eae1a0433e8cfb176e44c46888937205e47c48c18b97229a082492389e9255e388c8af8d2d176e3cdc3664d2d90ce34b47bb8ba3253533ee36c86db19f630fc80f85330a4a3afc74a8e291e523dac5ef4d4da072444a8c3c6d90db633ec97b927f1b4230fc3bf85bf0b723afc74a85331ed63ca48c386971a994aee9468cad0db2085c36d92330da608fc3418f4b1a324aec36590d51c8a2e9c7b08e3b1fd946a6889805b0d9e444c8d486d916b61b2a93dc20924f53cde2808f369b7b3edc3675239a4721b846de86d6a47348e436c8ee3042e1b3c5ad86ca9e6f1b2c36d91151a26173c79b4ee38dae1b6c91c86d91cde28d4523928d24d648cc4b086d322263b8c6de8da9052a0a2414986cd1b2a31c45358b7324ae49f43678da91b2a)) (q (ReplayFast.packedGroup 3 0x16c36790c31f0e448a861c6dd22e2430c370805b1f0e1b643678fb722261b32861c6dd22e21b3c7db86cd0dc6016c14690c31f0e3fdc90386d9207e464c86a8fc70db531e68b886dd00b63e1a889d1130d9545c68b886cea227444c63c5123a226448a7e3d1131f8d328e8898ca299bb3374889c6dd0dc61b5c889928d1a3240e2946c6cf251a36f437082c9043e291c36d92391b7649ac91989610da6444c7db86cd11d229ac75e8f4b1eaa06f40e281c316ca247c62e90bf02021b6451a8c39200e1b2c46b90d5207e39bc5b68e8b09be332c9c28cbf20da4acc6d0928d1b7a1b8410f8ebd1e9606f436c91132326) (ReplayFast.packedGroup 1 0x6d70d9e478c36986cf0dba45c466e805b1f0e448a66ec6db0d9e337437190c304221b847b88ca318f21b62861c6dd22e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004004000000000000000000004000000004004000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004004000000000000000000004000000004004000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004004000000000000000000004000000004004000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 74, 86, 122, 206, 218, 234] 0x40004004000000000000000000004000000004004000010100080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
